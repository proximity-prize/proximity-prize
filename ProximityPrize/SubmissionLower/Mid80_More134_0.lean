-- Adapted finite validity checks from RKursatV PR #811 (2e8a9191).
import ProximityPrize.SubmissionLower.BankMore134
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

section Prof_p_31_31_31_0_0_r134
def p_31_31_31_0_0_r134 : Profile := ⟨HS134000, ML134000, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_31_31_31_0_0_r134_seedTab (i : ℕ) : Mass := ML134001.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_r134_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0_r134.cutWeight 0) i k = p_31_31_31_0_0_r134_seedTab i k := running_eq_table_fast 25 (p_31_31_31_0_0_r134.cutWeight 0) p_31_31_31_0_0_r134_seedTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_r134_seedLimit_eq : p_31_31_31_0_0_r134.seedLimit = 1382517729 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0_r134.cutWeight 0) p_31_31_31_0_0_r134.history p_31_31_31_0_0_r134_seedTab p_31_31_31_0_0_r134_seedRun]; decide +kernel
private def p_31_31_31_0_0_r134_pointTab (i : ℕ) : Mass := ML134002.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_r134_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0_r134.cutWeight 2) i k = p_31_31_31_0_0_r134_pointTab i k := running_eq_table_fast 25 (p_31_31_31_0_0_r134.cutWeight 2) p_31_31_31_0_0_r134_pointTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_r134_pointLimit_eq : p_31_31_31_0_0_r134.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0_r134.cutWeight 2) (fun _ => p_31_31_31_0_0_r134.initialMass) p_31_31_31_0_0_r134_pointTab p_31_31_31_0_0_r134_pointRun]; decide +kernel
theorem p_31_31_31_0_0_r134_valid : p_31_31_31_0_0_r134.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_31_0_0_r134 W134000 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_31_0_0_r134_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_31_0_0_r134
section Prof_p_17_17_16_0_0_r134
def p_17_17_16_0_0_r134 : Profile := ⟨HS134001, ML134003, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_17_17_16_0_0_r134_seedTab (i : ℕ) : Mass := ML134004.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_r134_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_16_0_0_r134.cutWeight 0) i k = p_17_17_16_0_0_r134_seedTab i k := running_eq_table_fast 25 (p_17_17_16_0_0_r134.cutWeight 0) p_17_17_16_0_0_r134_seedTab (by decide) (by decide +kernel)
theorem p_17_17_16_0_0_r134_seedLimit_eq : p_17_17_16_0_0_r134.seedLimit = 2277441937 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_17_16_0_0_r134.cutWeight 0) p_17_17_16_0_0_r134.history p_17_17_16_0_0_r134_seedTab p_17_17_16_0_0_r134_seedRun]; decide +kernel
private def p_17_17_16_0_0_r134_pointTab (i : ℕ) : Mass := ML134005.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_r134_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_16_0_0_r134.cutWeight 2) i k = p_17_17_16_0_0_r134_pointTab i k := running_eq_table_fast 25 (p_17_17_16_0_0_r134.cutWeight 2) p_17_17_16_0_0_r134_pointTab (by decide) (by decide +kernel)
theorem p_17_17_16_0_0_r134_pointLimit_eq : p_17_17_16_0_0_r134.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_17_16_0_0_r134.cutWeight 2) (fun _ => p_17_17_16_0_0_r134.initialMass) p_17_17_16_0_0_r134_pointTab p_17_17_16_0_0_r134_pointRun]; decide +kernel
theorem p_17_17_16_0_0_r134_valid : p_17_17_16_0_0_r134.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_17_16_0_0_r134 W134001 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_16_0_0_r134_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_17_16_0_0_r134
section Prof_p_25_25_25_0_0_r134
def p_25_25_25_0_0_r134 : Profile := ⟨HS134002, ML134006, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_25_25_25_0_0_r134_seedTab (i : ℕ) : Mass := ML134007.getD i (fun _ => 0)
private theorem p_25_25_25_0_0_r134_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_25_0_0_r134.cutWeight 0) i k = p_25_25_25_0_0_r134_seedTab i k := running_eq_table_fast 25 (p_25_25_25_0_0_r134.cutWeight 0) p_25_25_25_0_0_r134_seedTab (by decide) (by decide +kernel)
theorem p_25_25_25_0_0_r134_seedLimit_eq : p_25_25_25_0_0_r134.seedLimit = (45173277193 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_25_0_0_r134.cutWeight 0) p_25_25_25_0_0_r134.history p_25_25_25_0_0_r134_seedTab p_25_25_25_0_0_r134_seedRun]; decide +kernel
private def p_25_25_25_0_0_r134_pointTab (i : ℕ) : Mass := ML134008.getD i (fun _ => 0)
private theorem p_25_25_25_0_0_r134_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_25_0_0_r134.cutWeight 2) i k = p_25_25_25_0_0_r134_pointTab i k := running_eq_table_fast 25 (p_25_25_25_0_0_r134.cutWeight 2) p_25_25_25_0_0_r134_pointTab (by decide) (by decide +kernel)
theorem p_25_25_25_0_0_r134_pointLimit_eq : p_25_25_25_0_0_r134.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_25_0_0_r134.cutWeight 2) (fun _ => p_25_25_25_0_0_r134.initialMass) p_25_25_25_0_0_r134_pointTab p_25_25_25_0_0_r134_pointRun]; decide +kernel
theorem p_25_25_25_0_0_r134_valid : p_25_25_25_0_0_r134.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_25_0_0_r134 W134002 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_25_0_0_r134_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_25_0_0_r134
section Prof_pk2_29_29_29_0_r134
def pk2_29_29_29_0_r134 : Profile := ⟨HS134003, ML134009, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_29_29_0_r134_seedTab (i : ℕ) : Mass := ML134010.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_r134_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0_r134.cutWeight 0) i k = pk2_29_29_29_0_r134_seedTab i k := running_eq_table_fast 25 (pk2_29_29_29_0_r134.cutWeight 0) pk2_29_29_29_0_r134_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_r134_seedLimit_eq : pk2_29_29_29_0_r134.seedLimit = 5201117655 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0_r134.cutWeight 0) pk2_29_29_29_0_r134.history pk2_29_29_29_0_r134_seedTab pk2_29_29_29_0_r134_seedRun]; decide +kernel
private def pk2_29_29_29_0_r134_pointTab (i : ℕ) : Mass := ML134011.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_r134_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0_r134.cutWeight 2) i k = pk2_29_29_29_0_r134_pointTab i k := running_eq_table_fast 25 (pk2_29_29_29_0_r134.cutWeight 2) pk2_29_29_29_0_r134_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_r134_pointLimit_eq : pk2_29_29_29_0_r134.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0_r134.cutWeight 2) (fun _ => pk2_29_29_29_0_r134.initialMass) pk2_29_29_29_0_r134_pointTab pk2_29_29_29_0_r134_pointRun]; decide +kernel
theorem pk2_29_29_29_0_r134_valid : pk2_29_29_29_0_r134.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_29_0_r134 W134003 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_29_0_r134_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_29_0_r134
section Prof_pk1_8_8_8_0_r134
def pk1_8_8_8_0_r134 : Profile := ⟨HS134004, ML134012, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk1_8_8_8_0_r134_seedTab (i : ℕ) : Mass := ML134013.getD i (fun _ => 0)
private theorem pk1_8_8_8_0_r134_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_8_8_8_0_r134.cutWeight 0) i k = pk1_8_8_8_0_r134_seedTab i k := running_eq_table_fast 25 (pk1_8_8_8_0_r134.cutWeight 0) pk1_8_8_8_0_r134_seedTab (by decide) (by decide +kernel)
theorem pk1_8_8_8_0_r134_seedLimit_eq : pk1_8_8_8_0_r134.seedLimit = (49464527590 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_8_8_8_0_r134.cutWeight 0) pk1_8_8_8_0_r134.history pk1_8_8_8_0_r134_seedTab pk1_8_8_8_0_r134_seedRun]; decide +kernel
private def pk1_8_8_8_0_r134_pointTab (i : ℕ) : Mass := ML134014.getD i (fun _ => 0)
private theorem pk1_8_8_8_0_r134_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_8_8_8_0_r134.cutWeight 2) i k = pk1_8_8_8_0_r134_pointTab i k := running_eq_table_fast 25 (pk1_8_8_8_0_r134.cutWeight 2) pk1_8_8_8_0_r134_pointTab (by decide) (by decide +kernel)
theorem pk1_8_8_8_0_r134_pointLimit_eq : pk1_8_8_8_0_r134.pointLimit = 1578461231304 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_8_8_8_0_r134.cutWeight 2) (fun _ => pk1_8_8_8_0_r134.initialMass) pk1_8_8_8_0_r134_pointTab pk1_8_8_8_0_r134_pointRun]; decide +kernel
theorem pk1_8_8_8_0_r134_valid : pk1_8_8_8_0_r134.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_8_8_8_0_r134 W134004 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_8_8_8_0_r134_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_8_8_8_0_r134
section Prof_pk1_16_16_16_0_r134
def pk1_16_16_16_0_r134 : Profile := ⟨HS134005, ML134015, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_16_16_16_0_r134_seedTab (i : ℕ) : Mass := ML134004.getD i (fun _ => 0)
private theorem pk1_16_16_16_0_r134_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_16_16_16_0_r134.cutWeight 0) i k = pk1_16_16_16_0_r134_seedTab i k := running_eq_table_fast 25 (pk1_16_16_16_0_r134.cutWeight 0) pk1_16_16_16_0_r134_seedTab (by decide) (by decide +kernel)
theorem pk1_16_16_16_0_r134_seedLimit_eq : pk1_16_16_16_0_r134.seedLimit = 2378631657 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_16_16_16_0_r134.cutWeight 0) pk1_16_16_16_0_r134.history pk1_16_16_16_0_r134_seedTab pk1_16_16_16_0_r134_seedRun]; decide +kernel
private def pk1_16_16_16_0_r134_pointTab (i : ℕ) : Mass := ML134005.getD i (fun _ => 0)
private theorem pk1_16_16_16_0_r134_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_16_16_16_0_r134.cutWeight 2) i k = pk1_16_16_16_0_r134_pointTab i k := running_eq_table_fast 25 (pk1_16_16_16_0_r134.cutWeight 2) pk1_16_16_16_0_r134_pointTab (by decide) (by decide +kernel)
theorem pk1_16_16_16_0_r134_pointLimit_eq : pk1_16_16_16_0_r134.pointLimit = 1222815911304 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_16_16_16_0_r134.cutWeight 2) (fun _ => pk1_16_16_16_0_r134.initialMass) pk1_16_16_16_0_r134_pointTab pk1_16_16_16_0_r134_pointRun]; decide +kernel
theorem pk1_16_16_16_0_r134_valid : pk1_16_16_16_0_r134.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_16_16_16_0_r134 W134001 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_16_16_16_0_r134_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_16_16_16_0_r134
section Prof_pk2_21_17_16_0_r134
def pk2_21_17_16_0_r134 : Profile := ⟨HS134006, ML134016, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_21_17_16_0_r134_seedTab (i : ℕ) : Mass := ML134017.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_r134_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0_r134.cutWeight 0) i k = pk2_21_17_16_0_r134_seedTab i k := running_eq_table_fast 25 (pk2_21_17_16_0_r134.cutWeight 0) pk2_21_17_16_0_r134_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_r134_seedLimit_eq : pk2_21_17_16_0_r134.seedLimit = 6911564705 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0_r134.cutWeight 0) pk2_21_17_16_0_r134.history pk2_21_17_16_0_r134_seedTab pk2_21_17_16_0_r134_seedRun]; decide +kernel
private def pk2_21_17_16_0_r134_pointTab (i : ℕ) : Mass := ML134018.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_r134_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0_r134.cutWeight 2) i k = pk2_21_17_16_0_r134_pointTab i k := running_eq_table_fast 25 (pk2_21_17_16_0_r134.cutWeight 2) pk2_21_17_16_0_r134_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_r134_pointLimit_eq : pk2_21_17_16_0_r134.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0_r134.cutWeight 2) (fun _ => pk2_21_17_16_0_r134.initialMass) pk2_21_17_16_0_r134_pointTab pk2_21_17_16_0_r134_pointRun]; decide +kernel
theorem pk2_21_17_16_0_r134_valid : pk2_21_17_16_0_r134.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_16_0_r134 W134005 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_16_0_r134_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_16_0_r134
section Prof_pk1_24_24_24_0_r134
def pk1_24_24_24_0_r134 : Profile := ⟨HS134007, ML134019, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_24_24_24_0_r134_seedTab (i : ℕ) : Mass := ML134007.getD i (fun _ => 0)
private theorem pk1_24_24_24_0_r134_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_24_24_24_0_r134.cutWeight 0) i k = pk1_24_24_24_0_r134_seedTab i k := running_eq_table_fast 25 (pk1_24_24_24_0_r134.cutWeight 0) pk1_24_24_24_0_r134_seedTab (by decide) (by decide +kernel)
theorem pk1_24_24_24_0_r134_seedLimit_eq : pk1_24_24_24_0_r134.seedLimit = (47843533033 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_24_24_24_0_r134.cutWeight 0) pk1_24_24_24_0_r134.history pk1_24_24_24_0_r134_seedTab pk1_24_24_24_0_r134_seedRun]; decide +kernel
private def pk1_24_24_24_0_r134_pointTab (i : ℕ) : Mass := ML134008.getD i (fun _ => 0)
private theorem pk1_24_24_24_0_r134_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_24_24_24_0_r134.cutWeight 2) i k = pk1_24_24_24_0_r134_pointTab i k := running_eq_table_fast 25 (pk1_24_24_24_0_r134.cutWeight 2) pk1_24_24_24_0_r134_pointTab (by decide) (by decide +kernel)
theorem pk1_24_24_24_0_r134_pointLimit_eq : pk1_24_24_24_0_r134.pointLimit = 1222815911304 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_24_24_24_0_r134.cutWeight 2) (fun _ => pk1_24_24_24_0_r134.initialMass) pk1_24_24_24_0_r134_pointTab pk1_24_24_24_0_r134_pointRun]; decide +kernel
theorem pk1_24_24_24_0_r134_valid : pk1_24_24_24_0_r134.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_24_24_24_0_r134 W134002 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_24_24_24_0_r134_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_24_24_24_0_r134
section Prof_p_25_25_24_0_0_r134
def p_25_25_24_0_0_r134 : Profile := ⟨HS134008, ML134020, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_25_25_24_0_0_r134_seedTab (i : ℕ) : Mass := ML134007.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_r134_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0_r134.cutWeight 0) i k = p_25_25_24_0_0_r134_seedTab i k := running_eq_table_fast 25 (p_25_25_24_0_0_r134.cutWeight 0) p_25_25_24_0_0_r134_seedTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_r134_seedLimit_eq : p_25_25_24_0_0_r134.seedLimit = (45718548913 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0_r134.cutWeight 0) p_25_25_24_0_0_r134.history p_25_25_24_0_0_r134_seedTab p_25_25_24_0_0_r134_seedRun]; decide +kernel
private def p_25_25_24_0_0_r134_pointTab (i : ℕ) : Mass := ML134008.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_r134_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0_r134.cutWeight 2) i k = p_25_25_24_0_0_r134_pointTab i k := running_eq_table_fast 25 (p_25_25_24_0_0_r134.cutWeight 2) p_25_25_24_0_0_r134_pointTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_r134_pointLimit_eq : p_25_25_24_0_0_r134.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0_r134.cutWeight 2) (fun _ => p_25_25_24_0_0_r134.initialMass) p_25_25_24_0_0_r134_pointTab p_25_25_24_0_0_r134_pointRun]; decide +kernel
theorem p_25_25_24_0_0_r134_valid : p_25_25_24_0_0_r134.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_24_0_0_r134 W134002 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_24_0_0_r134_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_24_0_0_r134
section Prof_p_9_8_8_0_0_r134
def p_9_8_8_0_0_r134 : Profile := ⟨HS134009, ML134021, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def p_9_8_8_0_0_r134_seedTab (i : ℕ) : Mass := ML134013.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_r134_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0_r134.cutWeight 0) i k = p_9_8_8_0_0_r134_seedTab i k := running_eq_table_fast 25 (p_9_8_8_0_0_r134.cutWeight 0) p_9_8_8_0_0_r134_seedTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_r134_seedLimit_eq : p_9_8_8_0_0_r134.seedLimit = (47786372230 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0_r134.cutWeight 0) p_9_8_8_0_0_r134.history p_9_8_8_0_0_r134_seedTab p_9_8_8_0_0_r134_seedRun]; decide +kernel
private def p_9_8_8_0_0_r134_pointTab (i : ℕ) : Mass := ML134014.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_r134_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0_r134.cutWeight 2) i k = p_9_8_8_0_0_r134_pointTab i k := running_eq_table_fast 25 (p_9_8_8_0_0_r134.cutWeight 2) p_9_8_8_0_0_r134_pointTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_r134_pointLimit_eq : p_9_8_8_0_0_r134.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0_r134.cutWeight 2) (fun _ => p_9_8_8_0_0_r134.initialMass) p_9_8_8_0_0_r134_pointTab p_9_8_8_0_0_r134_pointRun]; decide +kernel
theorem p_9_8_8_0_0_r134_valid : p_9_8_8_0_0_r134.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_8_8_0_0_r134 W134004 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_8_8_0_0_r134_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_8_8_0_0_r134
section Prof_pk2_5_5_5_0_r134
def pk2_5_5_5_0_r134 : Profile := ⟨HS134010, ML134022, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk2_5_5_5_0_r134_seedTab (i : ℕ) : Mass := ML134023.getD i (fun _ => 0)
private theorem pk2_5_5_5_0_r134_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_5_0_r134.cutWeight 0) i k = pk2_5_5_5_0_r134_seedTab i k := running_eq_table_fast 25 (pk2_5_5_5_0_r134.cutWeight 0) pk2_5_5_5_0_r134_seedTab (by decide) (by decide +kernel)
theorem pk2_5_5_5_0_r134_seedLimit_eq : pk2_5_5_5_0_r134.seedLimit = 5401566888 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_5_0_r134.cutWeight 0) pk2_5_5_5_0_r134.history pk2_5_5_5_0_r134_seedTab pk2_5_5_5_0_r134_seedRun]; decide +kernel
private def pk2_5_5_5_0_r134_pointTab (i : ℕ) : Mass := ML134024.getD i (fun _ => 0)
private theorem pk2_5_5_5_0_r134_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_5_0_r134.cutWeight 2) i k = pk2_5_5_5_0_r134_pointTab i k := running_eq_table_fast 25 (pk2_5_5_5_0_r134.cutWeight 2) pk2_5_5_5_0_r134_pointTab (by decide) (by decide +kernel)
theorem pk2_5_5_5_0_r134_pointLimit_eq : pk2_5_5_5_0_r134.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_5_0_r134.cutWeight 2) (fun _ => pk2_5_5_5_0_r134.initialMass) pk2_5_5_5_0_r134_pointTab pk2_5_5_5_0_r134_pointRun]; decide +kernel
theorem pk2_5_5_5_0_r134_valid : pk2_5_5_5_0_r134.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_5_5_0_r134 W134006 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_5_5_0_r134_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_5_5_0_r134
section Prof_p_9_9_8_0_0_r134
def p_9_9_8_0_0_r134 : Profile := ⟨HS134011, ML134025, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def p_9_9_8_0_0_r134_seedTab (i : ℕ) : Mass := ML134013.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_r134_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0_r134.cutWeight 0) i k = p_9_9_8_0_0_r134_seedTab i k := running_eq_table_fast 25 (p_9_9_8_0_0_r134.cutWeight 0) p_9_9_8_0_0_r134_seedTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_r134_seedLimit_eq : p_9_9_8_0_0_r134.seedLimit = (47339543470 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0_r134.cutWeight 0) p_9_9_8_0_0_r134.history p_9_9_8_0_0_r134_seedTab p_9_9_8_0_0_r134_seedRun]; decide +kernel
private def p_9_9_8_0_0_r134_pointTab (i : ℕ) : Mass := ML134014.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_r134_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0_r134.cutWeight 2) i k = p_9_9_8_0_0_r134_pointTab i k := running_eq_table_fast 25 (p_9_9_8_0_0_r134.cutWeight 2) p_9_9_8_0_0_r134_pointTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_r134_pointLimit_eq : p_9_9_8_0_0_r134.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0_r134.cutWeight 2) (fun _ => p_9_9_8_0_0_r134.initialMass) p_9_9_8_0_0_r134_pointTab p_9_9_8_0_0_r134_pointRun]; decide +kernel
theorem p_9_9_8_0_0_r134_valid : p_9_9_8_0_0_r134.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_9_8_0_0_r134 W134004 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_9_8_0_0_r134_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_9_8_0_0_r134
section Prof_pk2_8_8_8_0_r134
def pk2_8_8_8_0_r134 : Profile := ⟨HS134012, ML134026, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk2_8_8_8_0_r134_seedTab (i : ℕ) : Mass := ML134027.getD i (fun _ => 0)
private theorem pk2_8_8_8_0_r134_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_8_8_8_0_r134.cutWeight 0) i k = pk2_8_8_8_0_r134_seedTab i k := running_eq_table_fast 25 (pk2_8_8_8_0_r134.cutWeight 0) pk2_8_8_8_0_r134_seedTab (by decide) (by decide +kernel)
theorem pk2_8_8_8_0_r134_seedLimit_eq : pk2_8_8_8_0_r134.seedLimit = (3715618761676 / 441 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_8_8_8_0_r134.cutWeight 0) pk2_8_8_8_0_r134.history pk2_8_8_8_0_r134_seedTab pk2_8_8_8_0_r134_seedRun]; decide +kernel
private def pk2_8_8_8_0_r134_pointTab (i : ℕ) : Mass := ML134028.getD i (fun _ => 0)
private theorem pk2_8_8_8_0_r134_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_8_8_8_0_r134.cutWeight 2) i k = pk2_8_8_8_0_r134_pointTab i k := running_eq_table_fast 25 (pk2_8_8_8_0_r134.cutWeight 2) pk2_8_8_8_0_r134_pointTab (by decide) (by decide +kernel)
theorem pk2_8_8_8_0_r134_pointLimit_eq : pk2_8_8_8_0_r134.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_8_8_8_0_r134.cutWeight 2) (fun _ => pk2_8_8_8_0_r134.initialMass) pk2_8_8_8_0_r134_pointTab pk2_8_8_8_0_r134_pointRun]; decide +kernel
theorem pk2_8_8_8_0_r134_valid : pk2_8_8_8_0_r134.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_8_8_8_0_r134 W134007 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_8_8_8_0_r134_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_8_8_8_0_r134
section Prof_p_31_31_30_0_0_r134
def p_31_31_30_0_0_r134 : Profile := ⟨HS134013, ML134029, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_31_31_30_0_0_r134_seedTab (i : ℕ) : Mass := ML134001.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_r134_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0_r134.cutWeight 0) i k = p_31_31_30_0_0_r134_seedTab i k := running_eq_table_fast 25 (p_31_31_30_0_0_r134.cutWeight 0) p_31_31_30_0_0_r134_seedTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_r134_seedLimit_eq : p_31_31_30_0_0_r134.seedLimit = 1408483049 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0_r134.cutWeight 0) p_31_31_30_0_0_r134.history p_31_31_30_0_0_r134_seedTab p_31_31_30_0_0_r134_seedRun]; decide +kernel
private def p_31_31_30_0_0_r134_pointTab (i : ℕ) : Mass := ML134002.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_r134_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0_r134.cutWeight 2) i k = p_31_31_30_0_0_r134_pointTab i k := running_eq_table_fast 25 (p_31_31_30_0_0_r134.cutWeight 2) p_31_31_30_0_0_r134_pointTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_r134_pointLimit_eq : p_31_31_30_0_0_r134.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0_r134.cutWeight 2) (fun _ => p_31_31_30_0_0_r134.initialMass) p_31_31_30_0_0_r134_pointTab p_31_31_30_0_0_r134_pointRun]; decide +kernel
theorem p_31_31_30_0_0_r134_valid : p_31_31_30_0_0_r134.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_30_0_0_r134 W134000 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_30_0_0_r134_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_30_0_0_r134
section Prof_pk5_0_0_0_0_r134
def pk5_0_0_0_0_r134 : Profile := ⟨HS134014, ML134030, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk5_0_0_0_0_r134_seedTab (i : ℕ) : Mass := ML134031.getD i (fun _ => 0)
private theorem pk5_0_0_0_0_r134_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_0_0_0_0_r134.cutWeight 0) i k = pk5_0_0_0_0_r134_seedTab i k := running_eq_table_fast 25 (pk5_0_0_0_0_r134.cutWeight 0) pk5_0_0_0_0_r134_seedTab (by decide) (by decide +kernel)
theorem pk5_0_0_0_0_r134_seedLimit_eq : pk5_0_0_0_0_r134.seedLimit = 2952829768 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk5_0_0_0_0_r134.cutWeight 0) pk5_0_0_0_0_r134.history pk5_0_0_0_0_r134_seedTab pk5_0_0_0_0_r134_seedRun]; decide +kernel
private def pk5_0_0_0_0_r134_pointTab (i : ℕ) : Mass := ML134032.getD i (fun _ => 0)
private theorem pk5_0_0_0_0_r134_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_0_0_0_0_r134.cutWeight 2) i k = pk5_0_0_0_0_r134_pointTab i k := running_eq_table_fast 25 (pk5_0_0_0_0_r134.cutWeight 2) pk5_0_0_0_0_r134_pointTab (by decide) (by decide +kernel)
theorem pk5_0_0_0_0_r134_pointLimit_eq : pk5_0_0_0_0_r134.pointLimit = 1578461231304 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk5_0_0_0_0_r134.cutWeight 2) (fun _ => pk5_0_0_0_0_r134.initialMass) pk5_0_0_0_0_r134_pointTab pk5_0_0_0_0_r134_pointRun]; decide +kernel
theorem pk5_0_0_0_0_r134_valid : pk5_0_0_0_0_r134.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk5_0_0_0_0_r134 W134008 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk5_0_0_0_0_r134_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk5_0_0_0_0_r134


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

private def quote90 (z x y q t a b c d f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,a,b,c,d,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![2094334825860,131217734240,15954821628,562667710]
private def vx3:Vec:=![1294739629453,116673294481,19536075448,714398459]
private def vx4:Vec:=![0,0,0,686330892]
private def vx5:Vec:=![2044025258485,144073299311,19536084092,714398328]
private def vx6:Vec:=![2981228529211,165167114814,21658692954,641556946]
private def vx7:Vec:=![935473581459,110172410125,694643326,393372705]
private def vx8:Vec:=![905734823697,35303203147,6384967720,86626502]
private def vx9:Vec:=![2094334906201,131217791723,15954822158,562668776]
private def vx10:Vec:=![2200798952905,130226917016,16169010719,534984794]
private def vx11:Vec:=![2200798893420,130226917016,16169010507,534984794]
private def vx12:Vec:=![2200798952904,130226917016,16169010991,534984794]
private def vx13:Vec:=![2094334837761,131217734240,15954821628,562667710]
private def vx14:Vec:=![1294739629452,116673356402,19536075348,714398328]
private def vx15:Vec:=![20700024612651,0,0,0]
private def vx16:Vec:=![2094334906201,131217784373,15954821628,562667710]
private def vx17:Vec:=![741256601049,35623802419,5176567373,120503656]
private def vx18:Vec:=![945677330624,109439184760,769608959,386030275]
private def rt0:Nat×Nat:=(170456489,1530393)
private def rt1:Nat×Nat:=(202924386,1261313)
private def rt2:Nat×Nat:=(146945252,1799051)
private def rt3:Nat×Nat:=(250671290,991514)
private def rt4:Nat×Nat:=(129133709,2067441)
private def rt5:Nat×Nat:=(86442744,3161050)
private def rt6:Nat×Nat:=(105315254,2570844)
private def rt7:Nat×Nat:=(115173309,2335649)
private def rt8:Nat×Nat:=(90837000,3005528)
private def rt9:Nat×Nat:=(327800896,720331)
private def rt10:Nat×Nat:=(103936890,2603729)
private def rt11:Nat×Nat:=(132073982,2023136)
private def rt12:Nat×Nat:=(105218296,2573157)
private def rt13:Nat×Nat:=(98429530,2763478)
private def rt14:Nat×Nat:=(80009040,3426238)
private def rt15:Nat×Nat:=(108294469,2499766)
private def rt16:Nat×Nat:=(96440453,2821174)
private def rt17:Nat×Nat:=(94597081,2875215)
private def rt18:Nat×Nat:=(91309471,2989154)
private def rt19:Nat×Nat:=(78706189,3488078)
private def rt20:Nat×Nat:=(95834784,2838743)
private def rt21:Nat×Nat:=(221610617,1155724)
private def rt22:Nat×Nat:=(226948905,1125560)
private def rt23:Nat×Nat:=(66983923,4122169)
private def rt24:Nat×Nat:=(105776182,2559847)
private def rt25:Nat×Nat:=(94698056,2871715)
private def rt26:Nat×Nat:=(52610033,5281656)
private def rt27:Nat×Nat:=(109916333,2461071)
private def rt28:Nat×Nat:=(139046737,1918068)
private def rt29:Nat×Nat:=(121917924,2206071)
private def rt30:Nat×Nat:=(49697842,5601166)
private def rt31:Nat×Nat:=(63399054,4363082)
private def rt32:Nat×Nat:=(110518243,2446710)
private def rt33:Nat×Nat:=(86967603,3139630)
private def rt34:Nat×Nat:=(122764142,2189813)
private def rt35:Nat×Nat:=(50105167,5552780)
private def rt36:Nat×Nat:=(101309885,2679929)
private def rt37:Nat×Nat:=(138307928,1929201)
private def rt38:Nat×Nat:=(100502031,2703362)
private def rt39:Nat×Nat:=(94449321,2880336)
private def rt40:Nat×Nat:=(142223293,1870203)
private def rt41:Nat×Nat:=(109594618,2468746)
private def rt42:Nat×Nat:=(111047341,2434087)
private def rt43:Nat×Nat:=(143752787,1847156)
private def rt44:Nat×Nat:=(113548435,2374416)
private def rt45:Nat×Nat:=(114894878,2342292)
private def rt46:Nat×Nat:=(122925039,2186722)
private def rt47:Nat×Nat:=(109489099,2471264)
private def rt48:Nat×Nat:=(109247295,2477033)
private def rt49:Nat×Nat:=(108497488,2494922)
private def rt50:Nat×Nat:=(123321918,2179097)
private def rt51:Nat×Nat:=(126527678,2117508)
private def rt52:Nat×Nat:=(55343022,5013976)
private def rt53:Nat×Nat:=(82272379,3331242)
private def rt54:Nat×Nat:=(141129160,1886690)
private def rt55:Nat×Nat:=(129095631,2068172)
private def rt56:Nat×Nat:=(120881684,2225979)
private def rt57:Nat×Nat:=(124858230,2149582)
private def rt58:Nat×Nat:=(71870486,3833229)
private def rt59:Nat×Nat:=(121116990,2221459)
private def rt60:Nat×Nat:=(53031188,5240407)
private def rt61:Nat×Nat:=(72291641,3810224)
private def rt62:Nat×Nat:=(92092748,2962008)
private def rt63:Nat×Nat:=(94010764,2895535)
private def rt64:Nat×Nat:=(96585748,2816960)
private def rt65:Nat×Nat:=(117630198,2288447)
private def rt66:Nat×Nat:=(147564445,1791976)
private def rt67:Nat×Nat:=(65287711,4230037)
private def rt68:Nat×Nat:=(137899882,1935349)
private def rt69:Nat×Nat:=(161159753,1636625)
private def rt70:Nat×Nat:=(73344316,3752724)
private def rt71:Nat×Nat:=(66755472,4136398)
private def rt72:Nat×Nat:=(111522883,2422742)
private def rt73:Nat×Nat:=(112858442,2390878)
private def rt74:Nat×Nat:=(109182386,2478581)
private def rt75:Nat×Nat:=(99547584,2731048)
private def rt76:Nat×Nat:=(140393160,1897780)
private def rt77:Nat×Nat:=(140393231,1897779)
private def rt78:Nat×Nat:=(125928266,2129024)
private def rt79:Nat×Nat:=(109028623,2482250)
private def rt80:Nat×Nat:=(97273095,2797022)
private def rt81:Nat×Nat:=(64221906,4305117)
private def rt82:Nat×Nat:=(56692851,4894820)
private def rt83:Nat×Nat:=(63778351,4336363)
private def rt84:Nat×Nat:=(65821821,4194548)
private def rt85:Nat×Nat:=(112971090,2388190)
private def rt86:Nat×Nat:=(60967165,4541261)
private def rt87:Nat×Nat:=(113949487,2364847)
private def rt88:Nat×Nat:=(106148204,2550971)
private def rt89:Nat×Nat:=(123906230,2167872)
private def rt90:Nat×Nat:=(109698136,2466277)
private def rt91:Nat×Nat:=(137276971,1944736)
private def rt92:Nat×Nat:=(207420898,1235905)
private def rt93:Nat×Nat:=(224450428,1139678)
private def rt94:Nat×Nat:=(67906497,4064709)
private def rt95:Nat×Nat:=(90806630,3006581)
private def rt96:Nat×Nat:=(99965821,2718916)
private def rt97:Nat×Nat:=(74603474,3683946)
private def rt98:Nat×Nat:=(102098911,2657043)
private def rt99:Nat×Nat:=(118687504,2268134)
private def rt100:Nat×Nat:=(131762774,2027825)
private def rt101:Nat×Nat:=(96950451,2806381)
private def rt102:Nat×Nat:=(98713777,2755233)
private def rt103:Nat×Nat:=(101362913,2678391)
private def rt104:Nat×Nat:=(189180556,1375216)
private def rt105:Nat×Nat:=(155510456,1701178)
private def rt106:Nat×Nat:=(151033523,1752335)
private def rt107:Nat×Nat:=(99787078,2724101)
private def rt108:Nat×Nat:=(214570312,1195506)
private def rt109:Nat×Nat:=(224057979,1141895)
private def rt110:Nat×Nat:=(200429853,1281987)
private def rt111:Nat×Nat:=(224919194,1137029)
private def rt112:Nat×Nat:=(240336892,1049909)
private def rt113:Nat×Nat:=(225756899,1132295)
private def rt114:Nat×Nat:=(107007885,2530461)
private def rt115:Nat×Nat:=(90460901,3018563)
private def rt116:Nat×Nat:=(120593006,2231525)
private def rt117:Nat×Nat:=(122520114,2194502)
private def rt118:Nat×Nat:=(125979137,2128047)
private def rt119:Nat×Nat:=(99960914,2719058)
private def rt120:Nat×Nat:=(105635182,2563211)
private def rt121:Nat×Nat:=(124895634,2148863)
private def rt122:Nat×Nat:=(163323276,1611903)
private def rt123:Nat×Nat:=(65183721,4237363)
private def rt124:Nat×Nat:=(129198387,2066466)
private def rt125:Nat×Nat:=(106892500,2533214)
private def rt126:Nat×Nat:=(123638860,2173008)
private def rt127:Nat×Nat:=(126744509,2113342)
private def rt128:Nat×Nat:=(123263299,2180224)
private def rt129:Nat×Nat:=(126487575,2118279)
private def rt130:Nat×Nat:=(123441739,2176795)
private def rt131:Nat×Nat:=(126609652,2115933)
private def rt132:Nat×Nat:=(123291541,2179681)
private def rt133:Nat×Nat:=(126506896,2117907)
private def rt134:Nat×Nat:=(102823468,2636026)
private def rt135:Nat×Nat:=(136235007,1960436)
private def rt136:Nat×Nat:=(142284602,1869279)
private def rt137:Nat×Nat:=(142077437,1872401)
private def rt138:Nat×Nat:=(130012378,2054201)
private def rt139:Nat×Nat:=(142077508,1872400)
private def rt140:Nat×Nat:=(152857624,1731492)
private def rt141:Nat×Nat:=(146346476,1808074)
private def rt142:Nat×Nat:=(144924431,1829501)
private def rt143:Nat×Nat:=(143954815,1844112)
private def rt144:Nat×Nat:=(139989369,1903864)
private def rt145:Nat×Nat:=(112694890,2394780)
private def rt146:Nat×Nat:=(114188708,2359140)
private def rt147:Nat×Nat:=(119873519,2245348)
private def rt148:Nat×Nat:=(148688891,1779127)
private def rt149:Nat×Nat:=(116194196,2316036)
private def rt150:Nat×Nat:=(119244334,2257436)
private def rt151:Nat×Nat:=(226473251,1128248)
private def rt152:Nat×Nat:=(79074942,3470575)
private def rt153:Nat×Nat:=(78667139,3489931)
private def rt154:Nat×Nat:=(105698003,2561712)
private def rt155:Nat×Nat:=(67544118,4087279)
private def rt156:Nat×Nat:=(75297604,3649867)
private def rt157:Nat×Nat:=(137093702,1947497)
private def rt158:Nat×Nat:=(152895165,1731063)
private def rt159:Nat×Nat:=(134239718,1990502)
private def rt160:Nat×Nat:=(135122309,1977203)
private def rt161:Nat×Nat:=(108019503,2506326)
private def rt162:Nat×Nat:=(136834875,1951397)
private def rt163:Nat×Nat:=(135883716,1965730)
private def rt164:Nat×Nat:=(107390318,2521337)
private def rt165:Nat×Nat:=(80404011,3407490)
private def rt166:Nat×Nat:=(122270872,2199290)
private def rt167:Nat×Nat:=(125808622,2131323)
private def rt168:Nat×Nat:=(94992052,2863188)
private def rt169:Nat×Nat:=(110143735,2455645)
private def rt170:Nat×Nat:=(111651473,2419674)
private def rt171:Nat×Nat:=(130654359,2044527)
private def rt172:Nat×Nat:=(92647763,2942772)
private def rt173:Nat×Nat:=(70215956,3923603)
private def rt174:Nat×Nat:=(94259699,2886907)
private def rt175:Nat×Nat:=(70970726,3882376)
private def rt176:Nat×Nat:=(116407294,2311942)
private def rt177:Nat×Nat:=(198928610,1294428)
private def rt178:Nat×Nat:=(119980697,2243289)
private def rt179:Nat×Nat:=(91788699,2972545)
private def rt180:Nat×Nat:=(133232044,2005686)
private def rt181:Nat×Nat:=(113539139,2374637)
private def rt182:Nat×Nat:=(73291054,3755633)
private def rt183:Nat×Nat:=(136230064,1960511)
private def rt184:Nat×Nat:=(127446965,2099847)
private def rt185:Nat×Nat:=(136230135,1960510)
private def rt186:Nat×Nat:=(142981483,1858778)
private def rt187:Nat×Nat:=(152391071,1736823)
private def rt188:Nat×Nat:=(142981554,1858777)
private def rt189:Nat×Nat:=(140267079,1899680)
private def rt190:Nat×Nat:=(140267150,1899679)
private def rt191:Nat×Nat:=(116124476,2317375)
private def rt192:Nat×Nat:=(117884263,2283566)
private def rt193:Nat×Nat:=(125033677,2146211)
private def rt194:Nat×Nat:=(135462569,1972076)
private def rt195:Nat×Nat:=(134476393,1986936)
private def rt196:Nat×Nat:=(135224474,1975663)
private def rt197:Nat×Nat:=(138077738,1932669)
private def rt198:Nat×Nat:=(136059522,1963081)
private def rt199:Nat×Nat:=(79052565,3471637)
private def rt200:Nat×Nat:=(70703865,3896952)
private def rt201:Nat×Nat:=(85607594,3195132)
private def rt202:Nat×Nat:=(98954016,2748265)
private def rt203:Nat×Nat:=(95842052,2838532)
private def rt204:Nat×Nat:=(93613808,2909292)
private def rt205:Nat×Nat:=(93907403,2899117)
private def rt206:Nat×Nat:=(92712781,2940519)
private def rt207:Nat×Nat:=(93580979,2910430)
private def rt208:Nat×Nat:=(99073154,2744809)
private def rt209:Nat×Nat:=(95885213,2837280)
private def rt210:Nat×Nat:=(133356951,2003804)
private def rt211:Nat×Nat:=(108305539,2499501)
private def rt212:Nat×Nat:=(94073536,2893359)
private def rt213:Nat×Nat:=(94073953,2893345)
private def rt214:Nat×Nat:=(109155522,2479222)
private def rt215:Nat×Nat:=(99537851,2731330)
private def rt216:Nat×Nat:=(119154725,2259158)
private def rt217:Nat×Nat:=(141393582,1882705)
private def rt218:Nat×Nat:=(129687110,2059102)
private def rt219:Nat×Nat:=(141393652,1882704)
private def rt220:Nat×Nat:=(70274059,3920430)
private def rt221:Nat×Nat:=(75700394,3630748)
private def rt222:Nat×Nat:=(74188402,3706618)
private def rt223:Nat×Nat:=(140778215,1891978)
private def rt224:Nat×Nat:=(92746993,2939333)
private def rt225:Nat×Nat:=(80152873,3419411)
private def rt226:Nat×Nat:=(94390203,2882385)
private def rt227:Nat×Nat:=(80529953,3402351)
private def rt228:Nat×Nat:=(100247948,2710732)
private def rt229:Nat×Nat:=(81874174,3347493)
private def rt230:Nat×Nat:=(130629444,2044903)
private def rt231:Nat×Nat:=(88846045,3074529)
private def rt232:Nat×Nat:=(92383772,2951922)
private def rt233:Nat×Nat:=(80069522,3423367)
private def rt234:Nat×Nat:=(96881141,2808392)
private def rt235:Nat×Nat:=(81101567,3379023)
private def rt236:Nat×Nat:=(96622818,2815885)
private def rt237:Nat×Nat:=(81042288,3381442)
private def rt238:Nat×Nat:=(96627344,2815753)
private def rt239:Nat×Nat:=(81043326,3381400)
private def rt240:Nat×Nat:=(70394272,3913863)
private def rt241:Nat×Nat:=(92225368,2957411)
private def rt242:Nat×Nat:=(103836563,2606639)
private def rt243:Nat×Nat:=(103098748,2628041)
private def rt244:Nat×Nat:=(112745657,2393568)
private def rt245:Nat×Nat:=(107628802,2515647)
private def rt246:Nat×Nat:=(125901110,2129546)
private def rt247:Nat×Nat:=(65390488,4222797)
private def rt248:Nat×Nat:=(60958789,4541924)
private def rt249:Nat×Nat:=(77180179,3560510)
private def rt250:Nat×Nat:=(64809099,4263753)
private def rt251:Nat×Nat:=(82027807,3341223)
private def rt252:Nat×Nat:=(61116984,4529409)
private def rt253:Nat×Nat:=(118679244,2268293)
private def rt254:Nat×Nat:=(125722508,2132977)
private def rt255:Nat×Nat:=(164337136,1600318)
private def rt256:Nat×Nat:=(137592614,1939979)
private def rt257:Nat×Nat:=(149683767,1767759)
private def rt258:Nat×Nat:=(136006023,1963887)
private def rt259:Nat×Nat:=(176974492,1476375)
private def rt260:Nat×Nat:=(135256216,1975185)
private def rt261:Nat×Nat:=(113396066,2378051)
private def rt262:Nat×Nat:=(118873633,2264558)
private def rt263:Nat×Nat:=(147243893,1795639)
private def rt264:Nat×Nat:=(108164801,2502859)
private def rt265:Nat×Nat:=(115548875,2328434)
private def rt266:Nat×Nat:=(112042349,2410348)
private def rt267:Nat×Nat:=(57940582,4784677)
private def rt268:Nat×Nat:=(197334033,1307644)
private def rt269:Nat×Nat:=(80748127,3393447)
private def rt270:Nat×Nat:=(69796105,3947020)
private def rt271:Nat×Nat:=(88476569,3087334)
private def rt272:Nat×Nat:=(79430641,3453692)
private def rt273:Nat×Nat:=(60942699,4543196)
private def rt274:Nat×Nat:=(150664958,1756547)
private def rt275:Nat×Nat:=(115441330,2330500)
private def rt276:Nat×Nat:=(93629165,2908760)
private def rt277:Nat×Nat:=(108190930,2502236)
private def rt278:Nat×Nat:=(115963591,2320466)
private def rt279:Nat×Nat:=(121621941,2211757)
private def rt280:Nat×Nat:=(117707380,2286964)
private def rt281:Nat×Nat:=(130889623,2040982)
private def rt282:Nat×Nat:=(110732831,2441591)
private def rt283:Nat×Nat:=(119138683,2259466)
private def rt284:Nat×Nat:=(119126209,2259706)
private def rt285:Nat×Nat:=(107406112,2520960)
private def rt286:Nat×Nat:=(69829602,3944934)
private def rt287:Nat×Nat:=(78533825,3496259)
private def rt288:Nat×Nat:=(64794860,4264756)
private def rt289:Nat×Nat:=(67876423,4066582)
private def rt290:Nat×Nat:=(69136070,3988129)
private def rt291:Nat×Nat:=(64477994,4287077)
private def rt292:Nat×Nat:=(62802665,4405095)
private def rt293:Nat×Nat:=(94167109,2890116)
private def rt294:Nat×Nat:=(79697742,3441014)
private def rt295:Nat×Nat:=(121370086,2216596)
private def rt296:Nat×Nat:=(135990678,1964118)
private def rt297:Nat×Nat:=(138844982,1921108)
private def rt298:Nat×Nat:=(139432723,1912252)
private def rt299:Nat×Nat:=(119993582,2243042)
private def rt300:Nat×Nat:=(143293598,1854075)
private def rt301:Nat×Nat:=(117751151,2286123)
private def rt302:Nat×Nat:=(183693243,1420692)
private def rt303:Nat×Nat:=(87024628,3137654)
private def rt304:Nat×Nat:=(96916156,2807376)
private def rt305:Nat×Nat:=(137805230,1936776)
private def rt306:Nat×Nat:=(117909767,2283076)
private def rt307:Nat×Nat:=(80135000,3420259)
private def rt308:Nat×Nat:=(71781013,3838116)
private def rt309:Nat×Nat:=(124297289,2160358)
private def rt310:Nat×Nat:=(127194963,2104688)
private def rt311:Nat×Nat:=(277114210,898542)
private def rt312:Nat×Nat:=(92277217,2955615)
private def rt313:Nat×Nat:=(94654907,2873211)
private def rt314:Nat×Nat:=(96706131,2813468)
private def rt315:Nat×Nat:=(99365923,2736317)
private def rt316:Nat×Nat:=(103013218,2630522)
private def rt317:Nat×Nat:=(91875110,2969550)
private def rt318:Nat×Nat:=(93865763,2900560)
private def rt319:Nat×Nat:=(103701363,2610561)
private def rt320:Nat×Nat:=(147937961,1787708)
private def rt321:Nat×Nat:=(97509967,2790152)
private def rt322:Nat×Nat:=(117919880,2282882)
private def rt323:Nat×Nat:=(108227686,2501359)
private def rt324:Nat×Nat:=(90912590,3002909)
private def rt325:Nat×Nat:=(48790017,5709005)
private def rt326:Nat×Nat:=(138420710,1927501)
private def rt327:Nat×Nat:=(128397357,2081588)
private def rt328:Nat×Nat:=(138420781,1927500)
private def rt329:Nat×Nat:=(129754097,2058093)
private def rt330:Nat×Nat:=(114677703,2347473)
private def rt331:Nat×Nat:=(116051043,2318786)
private def rt332:Nat×Nat:=(167462783,1564601)
private def rt333:Nat×Nat:=(94575525,2875962)
private def rt334:Nat×Nat:=(103025891,2630154)
private def rt335:Nat×Nat:=(134596970,1985119)
private def rt336:Nat×Nat:=(149937778,1764856)
private def rt337:Nat×Nat:=(118114283,2279147)
private def rt338:Nat×Nat:=(127941149,2090352)
private def rt339:Nat×Nat:=(71826050,3835656)
private def rt340:Nat×Nat:=(141902779,1875033)
private def rt341:Nat×Nat:=(129908020,2055773)
private def rt342:Nat×Nat:=(117785023,2285473)
private def rt343:Nat×Nat:=(141902850,1875032)
private def rt344:Nat×Nat:=(97309072,2795979)
private def rt345:Nat×Nat:=(99324394,2737522)
private def rt346:Nat×Nat:=(107011060,2530385)
private def rt347:Nat×Nat:=(101574007,2672268)
private def rt348:Nat×Nat:=(124676132,2153080)
private def rt349:Nat×Nat:=(127454142,2099709)
private def rt350:Nat×Nat:=(104680118,2585997)
private def rt351:Nat×Nat:=(124479011,2156867)
private def rt352:Nat×Nat:=(127319285,2102300)
private def rt353:Nat×Nat:=(70019966,3934309)
private def rt354:Nat×Nat:=(85189703,3212186)
private def rt355:Nat×Nat:=(100386976,2706700)
private def rt356:Nat×Nat:=(100840874,2693534)
private def rt357:Nat×Nat:=(144696741,1832932)
private def rt358:Nat×Nat:=(102334692,2650203)
private def rt359:Nat×Nat:=(146614757,1804031)
private def rt360:Nat×Nat:=(190911922,1360867)
private def rt361:Nat×Nat:=(104340180,2594108)
private def rt362:Nat×Nat:=(149189742,1773404)
private def rt363:Nat×Nat:=(153106024,1728653)
private def rt364:Nat×Nat:=(125601828,2135296)
private def rt365:Nat×Nat:=(69758277,3949376)
private def rt366:Nat×Nat:=(114394154,2354238)
private def rt367:Nat×Nat:=(79677264,3441986)
private def rt368:Nat×Nat:=(91084913,2996936)
private def rt369:Nat×Nat:=(104217066,2597045)
private def rt370:Nat×Nat:=(128275932,2083920)
private def rt371:Nat×Nat:=(90300814,3024111)
private def rt372:Nat×Nat:=(98747010,2754269)
private def rt373:Nat×Nat:=(102223672,2653424)
private def rt374:Nat×Nat:=(89367250,3056466)
private def rt375:Nat×Nat:=(84794297,3228323)
private def rt376:Nat×Nat:=(98487424,2761799)
private def rt377:Nat×Nat:=(97430170,2792466)
private def rt378:Nat×Nat:=(99750274,2725168)
private def rt379:Nat×Nat:=(102007045,2659707)
private def rt380:Nat×Nat:=(147383748,1794040)
private def rt381:Nat×Nat:=(145634064,1818808)
private def rt382:Nat×Nat:=(145503393,1820777)
private def rt383:Nat×Nat:=(130626597,2044945)
private def rt384:Nat×Nat:=(113596294,2373274)
private def rt385:Nat×Nat:=(121600226,2212175)
private def rt386:Nat×Nat:=(64657282,4274447)
private def rt387:Nat×Nat:=(110997158,2435284)
private def rt388:Nat×Nat:=(106029211,2553810)
private def rt389:Nat×Nat:=(103327192,2621414)
private def rt390:Nat×Nat:=(124065515,2164811)
private def rt391:Nat×Nat:=(77543771,3543252)
private def rt392:Nat×Nat:=(41046386,6810686)
private def rt393:Nat×Nat:=(107381001,2521559)
private def rt394:Nat×Nat:=(67310530,4101827)
private def rt395:Nat×Nat:=(149098742,1774444)
private def rt396:Nat×Nat:=(190542087,1363932)
private def rt397:Nat×Nat:=(130601097,2045330)
private def rt398:Nat×Nat:=(57685897,4807159)
private def rt399:Nat×Nat:=(131830560,2026804)
private def rt400:Nat×Nat:=(113392563,2378134)
private def rt401:Nat×Nat:=(122720995,2190642)
private def rt402:Nat×Nat:=(120593060,2231524)
private def rt403:Nat×Nat:=(113614634,2372836)
private def rt404:Nat×Nat:=(130403923,2048301)
private def rt405:Nat×Nat:=(121392939,2216157)
private def rt406:Nat×Nat:=(111153895,2431545)
private def rt407:Nat×Nat:=(103473099,2617182)
private def rt408:Nat×Nat:=(110456042,2448194)
private def rt409:Nat×Nat:=(239602556,1054059)
private def rt410:Nat×Nat:=(97932610,2777892)
private def rt411:Nat×Nat:=(97323629,2795557)
private def rt412:Nat×Nat:=(133695581,1998701)
private def rt413:Nat×Nat:=(72802861,3782300)
private def rt414:Nat×Nat:=(119386861,2254698)
private def rt415:Nat×Nat:=(130765920,2042846)
private def rt416:Nat×Nat:=(130028105,2053964)
private def rt417:Nat×Nat:=(173874610,1502065)
private def rt418:Nat×Nat:=(134558159,1985704)
private def rt419:Nat×Nat:=(152830468,1731802)
private def rt420:Nat×Nat:=(50134267,5549324)
private def rt421:Nat×Nat:=(121522085,2213676)
private def rt422:Nat×Nat:=(125296350,2141164)
private def rt423:Nat×Nat:=(64475597,4287246)
private def rt424:Nat×Nat:=(96431690,2821429)
private def rt425:Nat×Nat:=(73393759,3750023)
private def rt426:Nat×Nat:=(122174007,2201151)
private def rt427:Nat×Nat:=(125742353,2132596)
private def rt428:Nat×Nat:=(98737012,2754559)
private def rt429:Nat×Nat:=(122355563,2197663)
private def rt430:Nat×Nat:=(125866562,2130209)
private def rt431:Nat×Nat:=(79900667,3431382)
private def rt432:Nat×Nat:=(122327486,2198203)
private def rt433:Nat×Nat:=(125847353,2130579)
private def rt434:Nat×Nat:=(82559105,3319541)
private def rt435:Nat×Nat:=(99279742,2738817)
private def rt436:Nat×Nat:=(122298642,2198757)
private def rt437:Nat×Nat:=(125827619,2130958)
private def rt438:Nat×Nat:=(122563553,2193667)
private def rt439:Nat×Nat:=(126008855,2127476)
private def rt440:Nat×Nat:=(84349284,3246484)
private def rt441:Nat×Nat:=(122434463,2196147)
private def rt442:Nat×Nat:=(125920540,2129172)
private def rt443:Nat×Nat:=(151042049,1752238)
private def rt444:Nat×Nat:=(141887982,1875256)
private def rt445:Nat×Nat:=(128282290,2083798)
private def rt446:Nat×Nat:=(94591962,2875392)
private def rt447:Nat×Nat:=(201318939,1274618)
private def rt448:Nat×Nat:=(141751735,1877309)
private def rt449:Nat×Nat:=(191381451,1356976)
private def rt450:Nat×Nat:=(149841638,1765955)
private def rt451:Nat×Nat:=(124186482,2162487)
private def rt452:Nat×Nat:=(127119156,2106145)
private def rt453:Nat×Nat:=(124254021,2161190)
private def rt454:Nat×Nat:=(127165362,2105257)
private def rt455:Nat×Nat:=(129650065,2059660)
private def rt456:Nat×Nat:=(123386159,2177863)
private def rt457:Nat×Nat:=(121936064,2205723)
private def rt458:Nat×Nat:=(125579568,2135723)
private def rt459:Nat×Nat:=(97895601,2778966)
private def rt460:Nat×Nat:=(149957806,1764627)
private def rt461:Nat×Nat:=(151569741,1746208)
private def rt462:Nat×Nat:=(170849182,1527138)
private def rt463:Nat×Nat:=(66493886,4152690)
private def rt464:Nat×Nat:=(81663623,3356086)
private def rt465:Nat×Nat:=(70385291,3914354)
private def rt466:Nat×Nat:=(103346696,2620849)
private def rt467:Nat×Nat:=(115422373,2330864)
private def rt468:Nat×Nat:=(239387379,1055275)
private def rt469:Nat×Nat:=(99336895,2737159)
private def rt470:Nat×Nat:=(147242611,1795653)
private def rt471:Nat×Nat:=(100710235,2697323)
private def rt472:Nat×Nat:=(149005937,1775504)
private def rt473:Nat×Nat:=(102773475,2637476)
private def rt474:Nat×Nat:=(151655073,1745233)
private def rt475:Nat×Nat:=(288314867,859161)
private def rt476:Nat×Nat:=(236302449,1072707)
private def rt477:Nat×Nat:=(197334121,1307643)
private def rt478:Nat×Nat:=(124864030,2149470)
private def rt479:Nat×Nat:=(127582690,2097239)
private def rt480:Nat×Nat:=(179961124,1451623)
private def rt481:Nat×Nat:=(102301190,2651175)
private def rt482:Nat×Nat:=(124156106,2163071)
private def rt483:Nat×Nat:=(127098375,2106544)
private def rt484:Nat×Nat:=(106833488,2534622)
private def rt485:Nat×Nat:=(144556844,1835040)
private def rt486:Nat×Nat:=(129374426,2063814)
private def rt487:Nat×Nat:=(144556915,1835039)
private def rt488:Nat×Nat:=(142195197,1870626)
private def rt489:Nat×Nat:=(129469069,2062387)
private def rt490:Nat×Nat:=(142195267,1870625)
private def rt491:Nat×Nat:=(140791882,1891772)
private def rt492:Nat×Nat:=(140791953,1891771)
private def rt493:Nat×Nat:=(143404774,1852400)
private def rt494:Nat×Nat:=(129829238,2056960)
private def rt495:Nat×Nat:=(145929272,1814360)
private def rt496:Nat×Nat:=(131654877,2029451)
private def rt497:Nat×Nat:=(145929343,1814359)
private def rt498:Nat×Nat:=(141705321,1878008)
private def rt499:Nat×Nat:=(129596130,2060473)
private def rt500:Nat×Nat:=(141705392,1878007)
private def rt501:Nat×Nat:=(141629304,1879153)
private def rt502:Nat×Nat:=(129789376,2057561)
private def rt503:Nat×Nat:=(141629375,1879152)
private def rt504:Nat×Nat:=(241309927,1044411)
private def rt505:Nat×Nat:=(139139785,1916666)
private def rt506:Nat×Nat:=(139838535,1906137)
private def rt507:Nat×Nat:=(242477030,1037816)
private def rt508:Nat×Nat:=(139675015,1908601)
private def rt509:Nat×Nat:=(146423205,1806917)
private def rt510:Nat×Nat:=(131918993,2025471)
private def rt511:Nat×Nat:=(146423276,1806916)

namespace p_31_31_31_0_0_r134_v
private def lg : Ledger := ⟨vx1,![247967995399,46540120715,176260917,450245449],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![163780746368,25744240805,2484131640,257139819],
vx0,
![843379892915,15069885863,13321415137,0],
![8473157500,126760721978,0,0],
vx0,
![0,0,0,1477821904],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,250624346941,956874325,1954542884],
![7342357999136,303847475220,123338081781,0],
![0,0,40233442186,0],
![31660244695230,605287491957,0,0],
![20700024612651,111624752318,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![946714933841,91052341250,14264042060,656998924]
  | some i => match i.val with
    | 1 => ![339162332106,51041099754,8669966989,546762984]
    | 3 => ![693581342801,59423138920,14009949229,259446018]
    | 4 => ![554279421712,53828834459,11911107575,328445965]
    | 5 => ![1021234710200,91976459540,15386820511,621387349]
    | 7 => ![1082221329200,91976459540,15573434395,592243919]
    | 9 => ![1072789710200,92909538726,16316039661,596751119]
    | 10 => ![1063100678981,91976459540,15386820511,601380389]
    | 12 => ![1500770842200,102335313125,22898718461,399262286]
    | 13 => ![1152087192200,92055192713,16578822169,558856209]
    | 15 => ![1469964612371,101427075401,22167133771,406947919]
    | 16 => ![2365434117200,132878190263,36197903179,252883986]
    | 17 => ![1108724527200,92067809884,16080562461,579578374]
    | 18 => ![1144967692200,94417351288,17426191936,562258519]
    | 23 => ![1628031168200,109973977656,24552166936,344746994]
    | 24 => ![1392986133131,101491233240,21240906980,443733244]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,(142681042,1863305),rt2,(134033703,1993606),(121181161,2220226),(89355776,3056863),(141629448,1879151),(69940439,3938653),rt0,rt1,(127070966,2107070),rt0,rt0,rt2,rt1,rt1,(162182690,1624936),rt0,(218157244,1175238),(58004129,4779067),(30554447,9195399),(163776082,1606729),(101157122,2684361),rt56,rt57] [rt30,rt30,rt30,rt30,rt30,rt30,rt420,rt420,(134949293,1979810),(135666506,1969003),rt114,rt35,rt35,rt35,rt114,rt35,rt35,rt35,rt114,rt35,rt35,rt293,rt293,rt56,rt57],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,(228809788,1115045),rt1,(214942524,1193403),(194331602,1332526),(143294990,1854054),(208379226,1230490),(102903292,2633710),rt2,rt1,rt2,rt1,rt0,rt9,rt2,rt1,rt0,rt0,rt0,(70568793,3904330),(37310944,7505932),(170265130,1532580),(105165116,2574426),(121936785,2205709),(125580061,2135714)] [rt294,rt294,rt294,rt294,rt294,rt294,(73762507,3729881),(73762507,3729881),(164949193,1593324),(165666406,1585128),(130670511,2044284),rt248,rt248,rt248,(130670511,2044284),rt248,rt248,rt248,(130670511,2044284),rt248,(61184910,4524036),(97898148,2778892),(97898148,2778892),(121936785,2205709),(125580061,2135714)],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(241747318,1041940),rt0,(237007164,1068724),rt2,(165580346,1586112),(122094569,2202677),rt0,(89947480,3036356),rt4,rt1,(143777876,1846778),rt1,rt0,rt3,rt1,rt1,rt0,rt0,rt1,(65630342,4206473),(34655351,8091655),(167714656,1561723),(103589803,2613797),rt421,rt422] [rt94,rt94,rt94,rt94,rt94,rt94,rt423,rt423,rt2,rt2,rt295,rt82,rt82,rt82,rt295,rt82,rt82,rt82,rt295,rt82,(56830097,4882705),rt424,rt424,rt421,rt422],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt7,rt4,rt10,rt10,rt10,(155422367,1702185),rt2,(110314467,2451572),rt25,rt2,rt2,rt2,rt7,rt1,rt10,rt10,rt2,rt4,rt7,rt425,(38830035,7206490),(171724090,1519888),(106066249,2552927),rt426,rt427] [rt5,rt5,rt5,rt5,rt5,rt5,rt152,rt152,rt4,rt0,rt296,rt31,rt31,rt31,rt296,rt31,rt31,rt31,rt296,rt31,(63676015,4343572),rt428,rt428,rt426,rt427],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt0,rt4,rt2,(111466405,2424089),rt1,rt2,(161747288,1629911),rt9,rt2,rt0,rt1,rt2,rt1,rt0,rt0,(73832850,3726039),(39992658,6993945),(172840691,1510634),(106755924,2536472),rt429,rt430] [rt5,rt5,rt5,rt5,rt5,rt5,rt431,rt431,(176286343,1482078),rt2,rt297,rt83,rt83,rt83,rt297,rt83,rt83,rt83,rt297,rt83,(65582559,4209449),(99379030,2735937),(99379030,2735937),rt429,rt430],
quote90 11937 92908749121 5770295223 130827992 2041911 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt1,(164808419,1594932),rt0,(116050388,2318799),rt4,rt2,rt2,rt2,rt0,rt1,rt3,rt4,(211326189,1213838),rt0,(284261773,873412),(75580157,3636455),(39812858,7026253),(172668008,1512065),(106649265,2539017),rt432,rt433] [rt95,rt95,rt95,rt95,rt95,rt95,rt434,rt434,rt2,rt0,rt298,rt67,rt67,rt67,rt298,rt67,rt67,rt67,rt298,rt67,rt67,rt435,rt435,rt432,rt433],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt4,rt0,rt0,rt0,rt1,rt4,rt0,(110314467,2451572),rt0,rt4,(160785361,1640903),rt7,rt0,rt2,rt0,rt1,rt0,rt0,rt0,rt425,(39628151,7059443),(172490612,1513535),(106539696,2541631),rt436,rt437] [rt5,rt5,rt5,rt5,rt5,rt5,rt152,rt152,(175237951,1490766),rt0,rt10,rt31,rt31,rt31,rt4,rt31,rt31,rt31,rt25,rt31,(64984816,4251374),(99177744,2741775),(99177744,2741775),rt436,rt437],
quote90 11937 102334451424 5262119975 183020815 1426265 0 0 0 0 0 0 [rt4,rt0,rt0,rt0,rt0,rt0,rt2,rt2,rt2,rt0,(199506484,1289639),rt4,rt3,rt1,rt0,rt1,rt1,rt3,rt0,(91068813,2997494),(47971718,5806210),(180503908,1447124),(111489148,2423546),(123601580,2173725),(126719005,2113832)] [rt299,rt299,rt299,rt299,rt299,rt299,(111133090,2432041),(111133090,2432041),rt1,rt0,rt2,rt153,rt153,rt153,(168006708,1558386),rt153,rt153,rt153,(168006708,1558386),rt153,rt153,(103785186,2608130),(103785186,2608130),(123601580,2173725),(126719005,2113832)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt2,rt2,rt2,rt7,rt10,rt4,rt7,rt7,rt7,rt2,rt10,rt4,rt4,rt7,rt2,rt10,rt0,rt0,rt0,(76198468,3607107),(41324554,6764370),rt0,(107546012,2517622),rt438,rt439] [rt33,rt33,rt33,rt33,rt33,rt33,rt440,rt440,rt4,rt25,rt300,rt84,rt84,rt84,rt300,rt84,rt84,rt84,rt300,rt84,(67766688,4073417),(100114523,2714603),(100114523,2714603),rt438,rt439],
quote90 11937 101426203008 5240134163 179263962 1457400 0 0 0 0 0 0 [rt4,rt10,rt4,rt4,rt1,rt0,rt3,rt2,rt4,rt2,rt2,rt0,rt7,rt0,rt7,rt0,rt4,rt10,rt7,(89347437,3057152),(47384441,5881521),(179939878,1451799),(111140772,2431858),(123509871,2175486),(126656263,2115038)] [rt301,rt301,rt301,rt301,rt301,rt301,(109076327,2481112),(109076327,2481112),rt0,rt1,rt2,rt249,rt249,rt249,(165949945,1581888),rt249,rt249,rt249,(165949945,1581888),rt249,(77704085,3535643),(103460883,2617537),(103460883,2617537),(123509871,2175486),(126656263,2115038)],
quote90 11937 132877403406 1124761527 202924386 1261313 0 0 0 0 0 0 [rt3,rt0,rt1,rt9,rt1,rt0,rt3,rt2,rt4,rt0,rt4,rt3,rt2,rt1,rt2,rt0,rt0,rt1,rt0,(122361012,2197558),(64455309,4288675),(196335012,1315923),(121267310,2218571),(126175672,2124271),(128480030,2079999)] [rt302,rt302,rt302,rt302,rt302,rt302,(168861976,1548613),(168861976,1548613),rt4,rt0,rt1,rt154,rt154,rt154,(225735594,1132416),rt154,rt154,rt154,(225735594,1132416),rt154,rt154,(112650677,2395834),(112887671,2390180),(126175672,2124271),(128480030,2079999)],
quote90 11937 92067022540 6140082252 135210282 1975877 0 0 0 0 0 0 [rt2,rt2,rt1,rt4,rt10,rt2,rt1,(114596825,2349403),rt7,rt4,rt7,rt0,rt2,rt1,rt0,rt10,rt0,rt4,rt2,(75026093,3662754),(40497904,6903158),rt0,(107055639,2529322),rt441,rt442] [rt303,rt303,rt303,rt303,rt303,rt303,(82144596,3336457),(82144596,3336457),rt2,rt2,(141088911,1887296),rt250,rt250,rt250,(141088911,1887296),rt250,rt250,rt250,(141088911,1887296),rt250,(66411094,4157846),(99658035,2727844),(99658035,2727844),rt441,rt442],
quote90 11937 94416564307 6039012860 139630180 1909277 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt4,rt4,(248878997,1001641),(122903179,2187142),rt0,rt3,rt0,rt1,rt2,rt0,rt3,rt0,rt0,rt1,rt1,(78192280,3512471),(41188829,6786969),(173989513,1501113),(107465499,2519543),(122542358,2194074),(125994355,2127754)] [rt304,rt304,rt304,rt304,rt304,rt304,(87378035,3125406),(87378035,3125406),rt4,rt0,(144251653,1839639),rt155,rt155,rt155,(144251653,1839639),rt155,rt155,rt155,(144251653,1839639),rt155,rt155,(100039574,2716777),(100039574,2716777),(122542358,2194074),(125994355,2127754)],
quote90 11937 109973186384 3010018274 198540364 1297646 0 0 0 0 0 0 [rt0,rt4,rt9,rt0,rt9,rt1,rt1,(166890680,1571139),rt4,rt7,rt4,rt3,rt1,rt3,rt1,rt0,rt1,rt0,rt1,(94959280,2864138),(50397757,5520836),rt0,(112928289,2389211),(123980433,2166446),(126978191,2108853)] [rt305,rt305,rt305,rt305,rt305,rt305,(119629572,2250035),(119629572,2250035),rt0,rt0,(176503190,1480281),rt251,rt251,rt251,(176503190,1480281),rt251,rt251,rt251,(176503190,1480281),rt251,(82645516,3316015),(105024019,2577792),(105124881,2575386),(123980433,2166446),(126978191,2108853)],
quote90 11937 101490447128 2412375452 169876341 1537022 0 0 0 0 0 0 [rt3,rt1,rt3,rt3,rt3,rt0,rt3,(146450804,1806502),rt0,rt3,rt0,rt3,rt1,rt0,rt0,rt2,rt2,rt2,rt1,(87168080,3132682),(45916954,6072242),(178530480,1463479),(110270250,2452627),(123280707,2179889),(126499484,2118050)] [rt306,rt306,rt306,rt306,rt306,rt306,rt10,rt10,rt0,rt2,(160810508,1640616),rt156,rt156,rt156,(160810508,1640616),rt156,rt156,rt156,(160810508,1640616),rt156,rt156,(102650515,2641042),(102650515,2641042),(123280707,2179889),(126499484,2118050)],
quote90 11937 91051473359 4001717124 115453036 2330275 0 0 0 0 0 0 [rt0,rt0,rt3,rt0,(195397792,1323690),(144081171,1842208),rt0,(103383736,2619774),rt2,rt0,(154997843,1707036),rt0,rt0,rt3,rt1,rt1,(197826204,1303565),rt0,rt1,(70751927,3894327),(37409422,7485491),(170359710,1531499),(105223533,2573032),(121952163,2205413),(125590581,2135512)] [rt307,rt307,rt307,rt307,rt307,rt307,(74106896,3711070),(74106896,3711070),(165386451,1588327),(166103664,1580132),(131015401,2039087),rt252,rt252,rt252,(131015401,2039087),rt252,rt252,rt252,(131015401,2039087),rt252,(61346401,4511260),(97952529,2777314),(97952529,2777314),(121952163,2205413),(125590581,2135512)]]
private theorem success : checkAll p_31_31_31_0_0_r134 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13710736007032938,32181731717970264,27537727677773780,39766398702909696,22370399719436176,36091085858010432,34298082388074620,41776443840847472⟩,⟨13710734734294754,28783550531118512,23113089070398524,34722052680164012,19509616684564780,31986644376235988,28047107100068356,37060282604681280⟩,⟨9892419174290138,21941337015966476,19794610872287588,27123222911564196,17499337411337988,25139451152651396,23217596763559292,29577600095061536⟩,⟨9892417371323306,20694166524124372,19794609069320756,26364645476461712,17271477819180332,24348630558917036,23217594960592460,28919282157781312⟩,⟨7365999167871577,19206094421136656,18894405437381520,24964489496801228,15599452498521466,23015512810704652,22240359067057216,27477073915770072⟩,⟨7349058487573895,19206093790676260,16588723553019140,23812809851207952,14663832171396320,22582623726884264,20420875580858936,26269766608263796⟩,⟨1949765716225980,16999514761945694,16588722843027356,22468416399624976,12770532507643232,20792836423071808,20126093945648704,24972612166003680⟩,⟨1949758893095724,15406702632720236,14758846379046928,21784796871784812,11868795118561538,20258613765404272,18814640397044744,24228021999738420⟩,⟨23071517160,13184096501566310,11505439909925438,17700898753405788,9689993490510482,18664336669065704,16932655942323504,23017052745818804⟩,⟨13583475376,11698557612955608,11505430421883654,16863658586347304,9689984002468698,17653133583440234,16932646454281720,22331477420763464⟩,⟨12879744896,11698556909225128,11505429718153174,16863657882616824,9689983298738218,17653132879709754,16932645750551240,22331476717032984⟩,⟨8805073720,10250161668999256,11505425643481998,16200254130440624,9689979224067042,16667215047394482,16932641675880064,21663045951273592⟩,⟨4223626394,10250157087551930,9587851588966626,15208567472086404,8972199056027617,16191873178658620,15270884086032004,20413970632975296⟩,⟨3984173348,5269662044933695,4551168330681356,10110130590930490,5383320883614081,10363009636951970,9951930862097316,13833946667498698⟩,⟨3831436642,4138140222708572,3034113395775314,7172249787047242,3368124191394358,7546428124915760,6402233755733030,10580537689254430⟩]
private theorem credit : claim92 p_31_31_31_0_0_r134 mn introIndices startCap (flat92 42972489949313808) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_31_0_0_r134 lg 42972489949313808 ≤ 77121897383643647 := by decide +kernel
theorem cert : Cert p_31_31_31_0_0_r134 vx1 77121897383643647 := approve _ lg mn tickets _ success 42972489949313808 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_31_31_0_0_r134 77121897383643647 ≤ 80719212168909348 := by decide +kernel
end p_31_31_31_0_0_r134_v
namespace p_17_17_16_0_0_r134_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![5620399220854,24763526605,34443135357,0],
![0,62105467036,0,0],
![0,0,8197540236,0],
![0,111450090440,0,416858460],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,3397122085,808057732,2742138881],
![2930579928460,488345865142,117601541087,0],
![0,42630111126,12380320529,0],
![29874016932078,670963529501,0,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2384750697037,129161051621,17520480789,491900628]
  | some i => match i.val with
    | 1 => ![339162344146,51041092931,8669967171,546762873]
    | 3 => ![803637028801,56906154909,12135253074,289812753]
    | 4 => ![1486498368800,51596681600,19235937716,385046874]
    | 5 => ![2094334906201,131217784373,15954821594,562667710]
    | 7 => vx16
    | 9 => ![2235692552401,131172623993,22896174898,526100280]
    | 10 => vx16
    | 12 => ![2293299143869,147475900457,17454598477,511432368]
    | 13 => ![2094334906201,131217784373,16578821825,562667710]
    | 15 => ![2454535946857,155136735281,20667996725,479804202]
    | 16 => ![3350924657260,164555639177,24618835951,366254705]
    | 17 => vx16
    | 18 => ![2342996314621,133877830313,17829210721,500798114]
    | 23 => ![2434963278253,148512401081,17889386008,483196688]
    | 24 => ![2384750697037,147632948417,17520481010,491899948]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt443,rt4,rt444,rt445,rt446,(196869679,1311492),(97219566,2798575),rt1,rt3,rt3,rt1,rt0,rt1,rt3,rt1,rt0,rt0,rt0,(137388786,1943051),(148710727,1778877),(196480095,1314721),(121356921,2216849),rt56,rt57] [rt26,rt26,rt26,rt26,rt26,rt26,(69688260,3953737),(69688260,3953737),rt3,rt1,(250764109,991187),rt253,rt253,rt253,rt3,rt253,rt253,rt253,rt3,rt253,(119515396,2252229),rt85,rt85,rt56,rt57],
quote90 11937 56905371145 8129429104 237946078 1063419 183867417 1419249 155580104 1700382 107391566 2521307 [rt2,(206933760,1238658),rt1,(194392316,1332023),(175751962,1486506),(129594851,2060492),rt1,(118610220,2269619),rt0,rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt1,rt2,rt1,(145542400,1820190),(157565281,1677698),(204984151,1249674),(126609494,2115936),(122264419,2199414),(125804207,2131407)] [rt308,rt308,rt308,rt308,rt308,rt308,(85021384,3219055),(85021384,3219055),rt3,rt3,rt1,rt254,rt254,rt254,rt3,rt254,rt254,rt254,rt1,rt254,(126631598,2115512),(115185330,2335418),(117860707,2284019),(122264419,2199414),(125804207,2131407)],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt3,rt1,rt0,rt0,rt0,rt447,rt0,(162441607,1621977),rt2,rt1,rt1,rt0,rt3,rt0,rt0,rt2,rt0,rt3,rt3,(162249893,1624168),(170583078,1529344),(217486650,1179027),(134331725,1989116),rt309,rt310] [rt96,rt96,rt96,rt96,rt96,rt96,(106972699,2531300),(106972699,2531300),rt3,rt3,rt1,rt157,rt157,rt157,rt1,rt157,rt157,rt157,(287646456,861511),rt157,rt157,(119722509,2248250),(125049328,2145910),rt309,rt310],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt7,rt2,rt4,rt4,rt2,rt2,rt0,rt68,rt10,rt1,rt4,rt0,rt2,rt0,rt10,rt7,rt2,rt2,rt25,rt158,rt255,(211487948,1212924),rt383,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt2,rt0,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt2,rt11,rt11,rt384,rt385,rt50,rt51],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt2,rt69,rt0,rt68,rt2,rt2,rt1,rt3,rt0,rt1,rt2,rt1,rt3,rt1,rt1,rt158,rt255,(211487948,1212924),rt383,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt1,rt3,rt3,rt11,rt11,rt11,rt311,rt11,rt11,rt11,rt311,rt11,rt11,rt384,rt385,rt50,rt51],
quote90 11937 131171807461 4374960348 194035310 1334982 0 0 0 0 0 0 [rt0,rt3,rt0,rt0,rt0,rt0,rt2,(180747742,1445104),rt0,rt3,rt3,rt1,rt0,rt9,rt3,rt2,rt1,rt2,rt3,(169227761,1544433),(167031921,1569525),(214076062,1198299),(132225159,2020858),(123742738,2171013),(126815575,2111977)] [rt312,rt312,rt312,rt312,rt312,rt312,(100984545,2689366),(100984545,2689366),rt3,rt1,(281658302,882565),rt159,rt159,rt159,(281658302,882565),rt159,rt159,rt159,(281658302,882565),rt159,rt159,(113582575,2373601),(123088327,2183585),(123742738,2171013),(126815575,2111977)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt4,rt0,rt0,rt0,rt0,rt69,rt2,rt68,rt1,rt2,rt0,rt4,rt0,rt0,rt1,rt4,rt1,rt0,rt0,rt158,rt255,rt4,rt383,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt3,rt3,rt3,rt11,rt11,rt11,rt3,rt11,rt11,rt11,rt0,rt11,rt11,rt384,rt385,rt50,rt51],
quote90 11937 147475067668 3546604101 147920254 1787910 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt4,(176309012,1481890),rt2,(147157763,1796623),rt4,rt4,rt0,rt0,rt3,rt0,rt1,rt4,rt2,rt9,rt1,(156424051,1690739),(168130111,1556976),rt1,(132876611,2011042),(123914232,2167718),(126932900,2109723)] [rt313,rt313,rt313,rt313,rt313,rt313,(102836373,2635651),(102836373,2635651),rt1,rt1,(283510130,876054),rt160,rt160,rt160,(283510130,876054),rt160,rt160,rt160,(283510130,876054),rt160,rt160,(118140411,2278645),(123694764,2171934),(123914232,2167718),(126932900,2109723)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt2,rt4,rt10,rt0,rt2,rt2,rt10,rt448,rt4,rt0,rt0,rt4,rt4,rt7,rt2,rt2,rt4,rt0,rt0,(154363401,1714285),rt255,rt0,rt383,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt0,rt4,rt1,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt0,rt11,rt11,rt384,rt385,rt50,rt51],
quote90 11937 155135903199 3170355105 175152444 1491475 0 0 0 0 0 0 [rt7,rt7,rt7,rt25,rt0,rt0,rt2,(166993556,1569963),rt2,rt4,rt0,rt0,rt4,rt0,rt4,rt2,rt2,rt4,rt4,(163984989,1604341),rt0,(218082863,1175658),(134699980,1983567),(124394232,2158496),(127261285,2103414)] [rt36,rt36,rt36,rt36,rt36,rt36,rt161,rt161,rt0,rt2,rt2,rt256,rt256,rt256,rt4,rt256,rt256,rt256,rt0,rt256,rt4,(120193701,2239197),(125392136,2139324),(124394232,2158496),(127261285,2103414)],
quote90 0 164554818690 0 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt0,rt2,rt3,rt1,rt2,rt449,rt0,rt0,rt1,rt2,rt1,rt2,rt0,rt0,rt4,rt1,rt2,(173281081,1506984),(188292255,1382578),(234494826,1082921),(144836911,1830820),(127062770,2107228),(129086924,2068340)] [rt37,rt37,rt37,rt37,rt37,rt37,rt162,rt162,rt9,rt3,rt1,rt257,rt257,rt257,rt3,rt257,rt257,rt257,(317508632,756518),rt257,(151326160,1748991),(122718199,2190696),(130628947,2044910),(127062770,2107228),(129086924,2068340)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt7,rt69,rt2,rt68,rt7,rt2,rt2,rt2,rt4,rt4,rt2,rt10,rt4,rt0,rt2,rt158,rt4,rt1,rt383,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt1,rt4,rt1,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt3,rt11,rt11,rt384,rt385,rt50,rt51],
quote90 11937 133876990744 4728933287 151094935 1751633 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt0,(180092976,1450530),rt0,(149470185,1770199),rt9,rt3,rt9,rt2,rt0,rt1,rt3,rt3,rt1,rt2,rt4,(157305492,1680667),(169077515,1546150),(216040684,1187198),(133438617,2002573),(124062180,2164875),(127034116,2107778)] [rt314,rt314,rt314,rt314,rt314,rt314,(104433938,2591871),(104433938,2591871),rt1,rt1,rt3,rt163,rt163,rt163,(285107695,870437),rt163,rt163,rt163,(285107695,870437),rt163,rt163,(114404903,2353982),(124217935,2161883),(124062180,2164875),(127034116,2107778)],
quote90 11937 148511614159 885899201 151604895 1745806 0 0 0 0 0 0 [rt1,rt3,rt0,rt0,(245060038,1023221),rt0,rt2,rt450,rt0,rt0,rt0,rt2,rt1,rt0,rt0,rt2,rt0,rt1,rt0,(157447081,1679049),(170830739,1527291),(217724508,1177683),(134478639,1986902),(124335964,2159615),(127221422,2104180)] [rt38,rt38,rt38,rt38,rt38,rt38,rt164,rt164,rt3,rt9,rt3,rt258,rt258,rt258,rt3,rt258,rt258,rt258,(288064075,860043),rt258,(137292741,1944498),(118418231,2273307),(125186091,2143283),(124335964,2159615),(127221422,2104180)],
quote90 0 147632133413 0 148478580 1781530 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,(240006543,1051776),rt259,rt3,rt66,rt0,rt1,rt1,rt2,rt2,rt0,rt1,rt2,rt1,rt0,rt0,(156579069,1688967),(169873507,1537055),(216805167,1182878),(133910804,1995458),rt451,rt452] [rt13,rt13,rt13,rt13,rt13,rt13,rt24,rt24,rt3,rt9,(286449939,865718),rt260,rt260,rt260,(286449939,865718),rt260,rt260,rt260,(286449939,865718),rt260,(136523436,1956090),(118182509,2277836),(124657493,2153438),rt451,rt452],
quote90 11937 129160224163 2989995591 148478580 1781530 0 0 0 0 0 0 [rt2,rt3,rt0,rt4,rt1,rt259,rt0,rt66,rt0,rt2,rt3,rt2,rt3,rt1,rt0,rt0,rt1,rt3,rt3,(156579069,1688967),(169873507,1537055),(216805167,1182878),(133910804,1995458),rt451,rt452] [rt13,rt13,rt13,rt13,rt13,rt13,rt24,rt24,rt3,rt1,rt3,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt3,rt11,(136523436,1956090),rt85,(124657493,2153438),rt451,rt452]]
private theorem success : checkAll p_17_17_16_0_0_r134 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28148566010991696,46619561721929032,41975557681732544,54204228706868472,36808229723394936,50528915861969192,48735912392033384,56214273844806240⟩,⟨28148564772085352,43221380568909112,37550919108189128,49159882717954616,33947446722355380,46424474414026584,42484937137858960,51498112642471888⟩,⟨14459940145386180,31592259477737108,34232440917379572,41561052956656160,28889965958367400,38522773471622968,37655426808651280,44015430140153520⟩,⟨14459934268928732,29818908266878420,34232435040922124,40802471448063064,27023599183621672,37525687519232048,37655420932193832,43357108129382688⟩,⟨11525771714720848,27713307365996220,32434928704561392,38866607192185328,24272435323189260,35340351959592624,36254808200676504,41721750319948720⟩,⟨11040409292178794,27226686519937984,28253093650475672,36635943570829896,22823947166109332,34473638690566332,33221371296494884,40012566603017848⟩,⟨8872691997698097,24214435922231944,28253087469594768,35075900297147648,21917514994926084,31683240230216056,32839189912074044,38466202895223856⟩,⟨8872691763987905,24214435688521752,25830537801897496,33718217016572992,20830446178113560,31060839637507188,31003693437735108,37293322719069800⟩,⟨3211546891204730,21941730594466524,23407981334808300,32163225656126012,15939018206808582,29364052137687040,28322117145124104,35508537039846504⟩,⟨3211546678855018,19831287147946472,23407981122458588,31176719041374308,15939017994458870,27851372045801720,28322116932774392,34698799374570324⟩,⟨3211546448385142,19831286917476596,23407980891988712,31176718810904432,15939017763988994,27851371815331844,28322116702304516,34698799144100448⟩,⟨2129202051001990,17773598419823958,23407974547652160,30214868724225936,15823927983135272,26376502588448080,28322110357967964,33909298783160592⟩,⟨2129196247222946,17773592616044914,19861506661098088,28141317869713232,14809498036235244,25739244624030216,25766661751177148,32319567015283816⟩,⟨2129196051385598,9050410477968666,12768582299710684,19398220631050392,9737377124792978,17306014297015952,17937710561502094,23531943312198556⟩,⟨3800234780,5219605218797384,6377215306185388,11596816724747992,6972066927967912,12241006020311250,13349278433918518,18618217526261860⟩]
private theorem credit : claim92 p_17_17_16_0_0_r134 mn introIndices startCap (flat92 57410318219790896) qs92 = true := by decide +kernel
private theorem amount : price p_17_17_16_0_0_r134 lg 57410318219790896 ≤ 114865880007292960 := by decide +kernel
theorem cert : Cert p_17_17_16_0_0_r134 vx1 114865880007292960 := approve _ lg mn tickets _ success 57410318219790896 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_17_17_16_0_0_r134 114865880007292960 ≤ 118645006052414029 := by decide +kernel
end p_17_17_16_0_0_r134_v
namespace p_25_25_25_0_0_r134_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![719722925152,35233361028,5048497232,119528513],
vx0,
![577604698076,0,5676411186,0],
![0,99770815572,0,0],
![0,0,25135407437,0],
![0,0,0,616823235],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,555998022265,7046130678,2817753527],
![6423594291507,0,102354514036,0],
![0,594937103554,34554602091,0],
![31609808990354,0,0,0],
![20700024612651,153019612664,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2202630322260,131217791723,16182465583,562668776]
  | some i => match i.val with
    | 1 => ![339162340986,51041092931,8669967157,546763116]
    | 3 => ![805804793801,56824507411,12098327662,323763136]
    | 4 => ![1471964133801,52578385776,19235937794,354778694]
    | 5 => vx9
    | 7 => vx9
    | 9 => ![2225950367260,135968115527,21963223783,529528921]
    | 10 => vx9
    | 12 => ![2274179824260,137451480390,19072241454,519357565]
    | 13 => ![2094334906201,131217791723,16578821694,562668776]
    | 15 => ![2512476854260,145106743302,22625544270,469140591]
    | 16 => ![3584240983260,179669806550,36583711981,318212834]
    | 17 => vx9
    | 18 => ![2362471548597,134021186186,17356799238,522002251]
    | 23 => ![2856962945260,141349650359,20989763633,435102496]
    | 24 => ![2622140547811,137836020674,19264553018,476261996]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292156,1390866),rt443,(183619750,1421302),rt444,rt445,rt446,rt2,(88969748,3070242),rt3,rt1,rt1,rt3,rt0,rt1,rt1,rt0,rt1,rt2,rt1,(106411545,2544689),(49030873,5680394),(164699509,1596177),(101727481,2667816),rt56,rt57] [rt26,rt26,rt26,rt26,rt26,rt26,(63774673,4336622),(63774673,4336622),(106156658,2550770),(106156658,2550770),(82678523,3314668),rt165,rt165,rt165,(82678523,3314668),rt165,rt165,rt165,(82678523,3314668),rt165,rt165,rt25,rt25,rt56,rt57],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt2,rt1,rt1,(193832839,1336660),rt2,(129221867,2066112),rt1,(110132468,2455914),rt0,rt0,rt1,rt0,rt0,rt2,rt0,rt3,rt2,rt0,rt2,(114478275,2352231),(57926752,4785897),(173243253,1507297),(107004568,2530540),rt166,rt167] [rt58,rt58,rt58,rt58,rt58,rt58,(78944411,3476771),(78944411,3476771),(125417111,2138844),(125417111,2138844),(97679238,2785242),rt168,rt168,rt168,(97679238,2785242),rt168,rt168,rt168,(97679238,2785242),rt168,rt168,(99610493,2729223),(99610493,2729223),rt166,rt167],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt3,(321460933,742622),rt0,rt0,rt2,rt447,rt1,(154191790,1716246),rt2,rt0,rt3,rt4,rt3,rt2,rt1,rt1,rt0,rt9,rt1,(131272652,2035211),(70626147,3901198),(185439955,1406216),(114537923,2350808),rt453,rt454] [rt315,rt315,rt315,rt315,rt315,rt315,(100525926,2702669),(100525926,2702669),(152912548,1730864),(152912548,1730864),(119093648,2260331),rt261,rt261,rt261,(119093648,2260331),rt261,rt261,rt261,(119093648,2260331),rt261,(115817344,2323276),(105553639,2565157),(106623289,2539637),rt453,rt454],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt4,rt7,rt7,rt4,rt0,rt455,rt4,rt4,rt0,rt0,rt7,rt1,rt10,rt2,rt7,rt7,rt4,rt29,rt386,(179707362,1453726),rt387,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt115,rt115,rt144,rt144,rt79,rt6,rt6,rt6,rt79,rt6,rt6,rt6,rt79,rt6,rt388,rt316,rt389,rt50,rt51],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt2,rt0,rt0,rt69,rt1,rt455,rt1,rt0,rt3,rt1,rt2,rt3,rt0,rt0,rt3,rt0,rt2,rt29,rt386,(179707362,1453726),rt387,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt115,rt115,rt144,rt144,rt79,rt6,rt6,rt6,rt79,rt6,rt6,rt6,rt79,rt6,rt388,rt316,rt389,rt50,rt51],
quote90 11937 135967319379 4200082925 186128943 1400506 0 0 0 0 0 0 [rt1,rt9,rt1,rt4,rt1,rt2,rt1,(166738966,1572872),rt1,rt1,rt1,rt9,rt0,rt3,rt1,rt3,rt0,rt0,rt3,(136055341,1963144),(67166344,4110808),(182117105,1433755),(112485548,2399774),(123713735,2171570),(126795734,2112358)] [rt317,rt317,rt317,rt317,rt317,rt317,(94691819,2871931),(94691819,2871931),(145421735,1822008),(145421735,1822008),(113259541,2381308),rt169,rt169,rt169,(113259541,2381308),rt169,rt169,rt169,(113259541,2381308),rt169,rt169,(104594565,2588038),(104712734,2585219),(123713735,2171570),(126795734,2112358)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt7,rt1,rt0,rt2,rt2,rt69,rt1,rt455,rt2,rt2,rt0,rt7,rt0,rt0,rt2,rt0,rt2,rt1,rt1,rt29,rt386,rt2,rt387,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt115,rt115,rt144,rt144,rt79,rt6,rt6,rt6,rt79,rt6,rt6,rt6,rt79,rt6,rt388,rt316,rt389,rt50,rt51],
quote90 11937 137450671084 3927569469 161629094 1631262 0 0 0 0 0 0 [rt2,rt3,rt1,rt0,rt1,(192648841,1346472),rt0,(148893397,1776790),rt0,rt0,rt1,rt4,rt3,rt2,rt2,rt1,rt2,rt3,rt0,(129253029,2065643),(68085773,4053543),(183000139,1426437),(113030958,2386762),(123857314,2168811),(126893961,2110471)] [rt318,rt318,rt318,rt318,rt318,rt318,(96242209,2826925),(96242209,2826925),(147412388,1793713),(147412388,1793713),(114809931,2344319),rt170,rt170,rt170,(114809931,2344319),rt170,rt170,rt170,(114809931,2344319),rt170,rt170,(105005179,2578242),(105220456,2573106),(123857314,2168811),(126893961,2110471)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt2,rt0,rt2,rt4,rt10,rt2,rt33,(133501917,2001619),rt4,rt0,rt0,rt2,rt2,rt4,rt0,rt10,rt2,rt1,rt1,rt456,rt386,rt0,rt387,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt115,rt115,rt144,rt144,rt79,rt6,rt6,rt6,rt79,rt6,rt6,rt6,rt79,rt6,rt388,rt316,rt389,rt50,rt51],
quote90 11937 145105953237 3556873375 191741830 1353989 0 0 0 0 0 0 [rt10,rt7,rt10,rt2,rt1,rt4,rt2,(170827365,1527319),rt1,rt0,rt1,rt0,rt10,rt0,rt4,rt3,rt25,rt25,rt33,(137613742,1939661),(72628569,3791820),(187363113,1390278),(115725771,2325035),(124566721,2155182),(127379291,2101147)] [rt319,rt319,rt319,rt319,rt319,rt319,(103902518,2604726),(103902518,2604726),rt2,rt2,(122470240,2195460),rt262,rt262,rt262,(122470240,2195460),rt262,rt262,rt262,(122470240,2195460),rt262,(119101045,2260189),(107275660,2524072),(107729056,2513255),(124566721,2155182),(127379291,2101147)],
quote90 0 179668994311 0 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt4,rt0,rt1,rt3,rt1,rt1,rt0,rt0,rt1,rt0,rt1,rt2,rt0,rt0,rt0,rt0,rt0,rt0,(93060251,2928477),rt1,(127845962,2092181),(127757350,2093883),(129562110,2060986)] [rt320,rt320,rt320,rt320,rt320,rt320,(138355530,1928484),(138355530,1928484),(201484585,1273246),(201484585,1273246),(156923252,1685034),rt263,rt263,rt263,(156923252,1685034),rt263,rt263,rt263,(156923252,1685034),rt263,(152606244,1734364),(116194617,2316028),(119011735,2261905),(127757350,2093883),(129562110,2060986)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt1,rt4,rt4,rt69,rt2,rt455,rt7,rt3,rt1,rt1,rt1,rt0,rt1,rt4,rt4,rt0,rt1,rt29,rt386,rt4,rt387,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt115,rt115,rt4,rt144,rt79,rt6,rt6,rt6,rt79,rt6,rt6,rt6,rt79,rt6,rt388,rt316,rt389,rt50,rt51],
quote90 11937 134020393275 4724172347 147091443 1797381 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt1,(175321137,1490077),rt1,(138304244,1929256),rt1,rt3,rt1,rt2,rt2,rt1,rt1,rt1,rt0,rt1,rt4,(125216694,2142695),(69768932,3948712),(184616672,1413039),(114029418,2362940),(124120157,2163762),(127073781,2107016)] [rt321,rt321,rt321,rt321,rt321,rt321,(99080443,2744598),(99080443,2744598),(151056592,1752072),(151056592,1752072),(117648165,2288102),rt264,rt264,rt264,(117648165,2288102),rt264,rt264,rt264,(117648165,2288102),rt264,(114411626,2353822),(103909050,2604537),(106149921,2550930),(124120157,2163762),(127073781,2107016)],
quote90 11937 141348780262 1280692476 177879278 1468876 0 0 0 0 0 0 [rt3,rt0,rt3,rt4,rt3,(212017748,1209930),rt1,(160729951,1641536),rt0,rt3,rt0,rt2,rt1,rt1,rt4,rt0,rt4,rt4,rt2,(133764845,1997657),(79195716,3464842),(193670306,1338007),(119621440,2250191),(125592252,2135480),(128080892,2087668)] [rt322,rt322,rt322,rt322,rt322,rt322,(114976398,2340347),(114976398,2340347),(171466505,1522022),(171466505,1522022),(133544120,2000983),rt265,rt265,rt265,(133544120,2000983),rt265,rt265,rt265,(133544120,2000983),rt265,(129870279,2056342),(106230433,2549010),(111355532,2426734),(125592252,2135480),(128080892,2087668)],
quote90 6842 137835225194 99834101 163258849 1612639 0 0 0 0 0 0 [rt3,rt3,rt1,rt1,rt1,rt0,rt1,(150080502,1763225),rt2,rt2,rt3,rt2,rt1,rt0,rt0,rt1,rt0,rt2,rt2,(129705526,2058824),(74719155,3677627),(189370945,1373638),(116965918,2301209),(124893189,2148910),(127602638,2096856)] [rt323,rt323,rt323,rt323,rt323,rt323,(107427777,2520443),(107427777,2520443),(161774311,1629602),(161774311,1629602),(125995499,2127732),rt266,rt266,rt266,(125995499,2127732),rt266,rt266,rt266,(125995499,2127732),rt266,(122529323,2194325),(105128062,2575310),(108883508,2485712),(124893189,2148910),(127602638,2096856)],
quote90 11937 131216935897 1766432565 137139467 1946808 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt4,(163459185,1610350),rt0,(131055273,2038486),rt2,rt0,rt0,rt0,rt1,rt2,rt2,rt0,rt1,rt9,rt0,(122453557,2195780),(66721783,4138496),(181690141,1437293),(112221831,2406066),(123644312,2172904),(126748239,2113271)] [rt324,rt324,rt324,rt324,rt324,rt324,(93942174,2897912),(93942174,2897912),(144459215,1836511),(144459215,1836511),(112509896,2399193),rt6,rt6,rt6,(112509896,2399193),rt6,rt6,rt6,(112509896,2399193),rt6,(109414713,2473039),rt316,(104467240,2591076),(123644312,2172904),(126748239,2113271)]]
private theorem success : checkAll p_25_25_25_0_0_r134 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26272311076009312,44743306786946640,40099302746750144,52327973771886064,34931974788412548,48652660926986800,46859657457050992,54338018909823840⟩,⟨26272309687978100,41345125484801848,35674664024081868,47283627633847352,32071191638248124,44548219329919328,40608682053751704,49621857558364624⟩,⟨12583684936272410,29716004268623348,32356185708265812,39684797747542416,26797697183077404,36671459163496288,35779171599537520,42139174931039768⟩,⟨12583676452165802,27942650450115504,32356177224159204,38926213631300160,25147341366858756,35649429702469132,35779163115430912,41480850312619768⟩,⟨9649511176087486,25837046827362856,30558668165928036,36990346653551984,22396174784555896,33464091420959260,34378547662043136,39845489781315360⟩,⟨9164150196957266,25350427424716388,26376834555254096,34759684475608328,20947688070887748,32597379595344744,31345112201273296,38136307507796272⟩,⟨6996430052091252,22338173976625092,26376825523987928,33199638351540812,20041253049319236,29806978284609204,30962927966467192,36589940949617016⟩,⟨6996429665997020,22338173590530860,23954275703906612,31841954918582112,18954184080122672,29184577539516296,29127431339744224,35417060621078912⟩,⟨1335281573339055,19821570015765180,20122886809250408,27076880449468656,14062752888942900,27457340167000312,26445851827258416,33632271721980816⟩,⟨1335279534061887,17738605898468168,20122884769973240,25819510026459588,14062750849665732,25948088856956112,26445849787981276,32822532229777184⟩,⟨1335278967374059,17738605331780340,20122884203285412,25819509459771760,14062750282977904,25948088290268288,26445849221293448,32822531663089356⟩,⟨252931922302052,15707708313685590,20122875211260012,25114204007419480,13947657854435332,24476561259245036,26445840229268048,32033028654460656⟩,⟨252928175903824,15707704567287362,16811214250035456,23546450978732272,12933229964916120,23827012850212772,23803428913951116,30238268290578772⟩,⟨252927901943994,6630163097517917,10187899546422974,16225426984048880,7861108975351370,15372208203250718,15748369254795562,21075558349749248⟩,⟨5117330478,5020095912917457,5331547376680175,10351638172267154,5832260511607219,10897921129833814,11163802770956914,16229463389183510⟩]
private theorem credit : claim92 p_25_25_25_0_0_r134 mn introIndices startCap (flat92 55534064555698560) qs92 = true := by decide +kernel
private theorem amount : price p_25_25_25_0_0_r134 lg 55534064555698560 ≤ 100353293893772946 := by decide +kernel
theorem cert : Cert p_25_25_25_0_0_r134 vx1 100353293893772946 := approve _ lg mn tickets _ success 55534064555698560 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_25_25_0_0_r134 100353293893772946 ≤ 103950608679038647 := by decide +kernel
end p_25_25_25_0_0_r134_v
namespace pk2_29_29_29_0_r134_v
private def lg : Ledger := ⟨vx1,![405211970651,72710841571,2561760545,719101610],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![858389821530,36960574560,13420047148,0],
vx0,
![0,4171838094,0,0],
![0,100271715137,0,1466105562],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,555594179004,365306756,146191221],
![7342357999136,0,123117498006,1928637649],
![0,2284620006,1683006996,0],
![31660244695230,739675988282,39362586535,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1097753461702,115031297184,16563793540,848774086]
  | some i => match i.val with
    | 1 => ![339162332107,51041092863,8669967027,546762934]
    | 3 => ![693339279802,59411799342,14014070270,259534836]
    | 4 => ![594651716802,55292408863,12524991395,305435323]
    | 5 => vx3
    | 7 => vx3
    | 9 => ![1387678259926,119413429129,21126235754,669985324]
    | 10 => vx3
    | 12 => ![1411822016453,120125188297,21497582524,658446579]
    | 13 => vx3
    | 15 => ![1743548499382,127986955435,26308063915,531883464]
    | 16 => ![2979552771046,178928697514,45610488676,292541803]
    | 17 => vx3
    | 18 => ![1374811188184,118137352009,20919669230,690668364]
    | 23 => ![1995549690394,136893279805,30110457315,453286064]
    | 24 => ![1700589427453,127632024361,25659860752,536769394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt2,rt2,(170177637,1533579),(153859238,1720046),(113451731,2376723),rt4,(69331600,3975951),rt0,(249007780,1000914),(127070966,2107070),rt2,(210698870,1217382),rt0,rt1,rt1,rt2,rt4,(218157244,1175238),(58004129,4779067),(30554447,9195399),(163776082,1606729),(101157122,2684361),rt56,rt57] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt114,rt114,rt114,rt35,rt35,rt35,rt114,rt35,rt35,rt35,rt114,rt35,rt35,rt293,rt293,rt56,rt57],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,rt3,rt1,rt0,rt0,(167432572,1564947),rt0,(102319891,2650633),rt2,rt0,(154617890,1711377),rt1,rt1,rt1,rt1,rt2,rt0,rt2,rt1,(70578490,3903801),(37306332,7506889),(170260701,1532630),(105162380,2574491),rt457,rt458] [rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt171,rt171,rt171,rt86,rt86,rt86,rt171,rt86,rt86,rt86,rt171,rt86,(61177347,4524634),rt459,rt459,rt457,rt458],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt3,(243334655,1032970),rt3,(228587097,1116303),(206667791,1240161),(152391372,1736819),(188584353,1380157),(93128046,2926127),rt1,rt1,(146942226,1799097),rt3,rt0,rt9,rt1,rt0,rt0,rt2,rt0,(67074775,4116511),(35424989,7912044),(168453829,1553277),(104046356,2601118),(121642272,2211367),(125378575,2139585)] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt390,rt390,rt390,rt267,rt267,rt267,rt390,rt267,rt267,rt267,rt390,rt267,(58092199,4771293),(96856695,2809101),(96856695,2809101),(121642272,2211367),(125378575,2139585)],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt4,rt1,rt4,rt1,rt1,rt268,rt0,rt116,rt4,rt1,(169876883,1537016),rt2,rt2,rt0,rt2,rt4,rt4,rt4,rt7,rt391,rt392,(173852708,1502247),rt393,rt117,rt118] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt43,rt43,rt43,rt23,rt23,rt23,rt43,rt23,rt23,rt23,rt43,rt23,rt394,rt119,rt119,rt117,rt118],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,(315097937,764994),rt4,rt3,rt1,rt268,rt1,rt116,rt0,rt2,(169876883,1537016),rt9,rt0,rt0,rt4,rt4,rt0,rt0,rt0,rt391,rt392,(173852708,1502247),rt393,rt117,rt118] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt43,rt43,rt43,rt23,rt23,rt23,rt43,rt23,rt23,rt23,rt43,rt23,rt394,rt119,rt119,rt117,rt118],
quote90 11937 119412578566 4803782896 169229049 1544419 0 0 0 0 0 0 [rt0,rt1,rt2,rt3,rt1,(213396259,1202141),rt3,(130408811,2048227),rt1,rt1,rt2,rt0,rt1,rt0,(285506432,869036),rt0,(227278139,1123699),rt0,(305719264,797968),(81285325,3371524),(42818133,6523620),(175554322,1488144),(108432012,2496484),(122796792,2189186),(126168421,2124410)] [rt172,rt172,rt172,rt172,rt172,rt172,rt172,rt172,rt460,rt460,rt460,rt173,rt173,rt173,rt460,rt173,rt173,rt173,rt2,rt173,rt173,(100939300,2690679),(100939300,2690679),(122796792,2189186),(126168421,2124410)],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt10,rt2,rt7,rt1,rt1,rt268,rt1,rt116,rt0,rt10,rt4,rt7,rt2,rt1,rt2,rt4,rt1,rt0,rt2,rt391,rt392,rt2,rt393,rt117,rt118] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt43,rt4,rt10,rt23,rt23,rt23,rt25,rt23,rt23,rt23,rt7,rt23,rt394,rt119,rt119,rt117,rt118],
quote90 11937 120124395080 4586034151 172173387 1516164 0 0 0 0 0 0 [rt1,rt3,rt9,rt1,rt0,rt1,rt3,(132701074,2013687),rt0,rt1,(179987744,1451402),rt1,rt1,rt1,rt0,rt1,rt2,rt3,rt0,(82159082,3335866),(43278396,6452821),(175996367,1484481),(108705043,2489970),(122868667,2187805),(126217594,2123465)] [rt174,rt174,rt174,rt174,rt174,rt174,rt174,rt174,rt461,rt461,rt461,rt175,rt175,rt175,rt4,rt175,rt175,rt175,rt461,rt175,rt175,(101193464,2683306),(101193464,2683306),(122868667,2187805),(126217594,2123465)],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt1,rt4,rt0,rt2,rt2,rt268,rt2,rt116,rt2,rt0,rt10,rt7,rt0,rt10,rt1,rt4,rt33,rt0,rt2,rt391,rt392,(173852708,1502247),rt393,rt117,rt118] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt43,rt43,rt43,rt23,rt23,rt23,rt43,rt23,rt23,rt23,rt43,rt23,rt394,rt119,rt119,rt117,rt118],
quote90 11937 127986125068 4216610102 202924386 1261313 0 0 0 0 0 0 [rt2,rt0,rt10,rt1,rt2,rt0,rt0,(162395403,1622505),rt0,rt1,rt2,rt0,rt4,rt0,rt10,rt1,rt7,rt7,rt2,(93477862,2914004),(49602300,5612515),(182069945,1434146),(112456419,2400469),(123856213,2168832),(126893208,2110485)] [rt176,rt176,rt176,rt176,rt176,rt176,rt176,rt176,rt0,rt0,rt2,rt269,rt269,rt269,rt4,rt269,rt269,rt269,(173717337,1503368),rt269,(81341073,3369249),(103991134,2602435),(104685618,2585866),(123856213,2168832),(126893208,2110485)],
quote90 0 178927904893 0 250671290 991514 0 0 0 0 0 0 [rt9,rt3,rt0,rt9,rt1,rt3,rt3,rt3,rt4,rt0,(173165351,1507943),rt3,rt0,rt3,rt1,rt0,rt1,rt0,rt1,(138895331,1920350),(73164986,3762520),(204699925,1251280),(126433940,2119309),(127535783,2098140),(129410528,2063270)] [rt177,rt177,rt177,rt177,rt177,rt177,rt177,rt177,rt3,rt3,(256238653,971939),rt178,rt178,rt178,rt1,rt178,rt178,rt178,rt3,rt178,rt178,(116621881,2307819),(117697285,2287158),(127535783,2098140),(129410528,2063270)],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt3,rt0,rt2,rt0,rt0,rt0,rt2,rt116,rt10,rt2,rt10,rt4,rt0,rt4,rt0,rt10,rt2,rt0,rt0,rt391,rt392,rt4,rt393,rt117,rt118] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt43,rt43,rt43,rt23,rt23,rt23,rt43,rt23,rt23,rt23,rt43,rt23,rt394,rt119,rt119,rt117,rt118],
quote90 11937 118136529688 5251513968 167659895 1562349 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt1,rt0,rt1,rt4,rt0,rt3,rt0,rt2,rt2,rt2,rt1,rt2,rt0,rt3,rt3,(80799286,3391359),(42572840,6561352),(175318739,1490097),(108286503,2499956),(122758487,2189922),(126142215,2124914)] [rt179,rt179,rt179,rt179,rt179,rt179,rt179,rt179,rt395,rt395,rt395,rt270,rt270,rt270,rt395,rt270,rt270,rt270,rt395,rt270,(69813709,3945924),(100483668,2703895),(100803845,2694608),(122758487,2189922),(126142215,2124914)],
quote90 11937 136892473551 1526310334 243359703 1032829 0 0 0 0 0 0 [rt1,rt1,rt3,rt3,rt3,rt3,rt3,(185866968,1402678),rt0,rt0,rt0,rt3,rt4,rt3,rt0,rt0,rt0,rt2,rt0,(102424670,2647593),(54406347,5105718),(186683828,1395908),(115306207,2333096),(124606418,2154419),(127406448,2100625)] [rt180,rt180,rt180,rt180,rt180,rt180,rt180,rt180,rt396,rt396,rt396,rt271,rt271,rt271,rt396,rt271,rt271,rt271,rt396,rt271,(89219062,3061601),(106698505,2537842),(107338484,2522574),(124606418,2154419),(127406448,2100625)],
quote90 11937 127631202223 709274297 207388931 1236086 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt3,rt1,rt0,(158394150,1668227),rt1,rt3,(201442787,1273592),rt1,rt2,rt2,rt1,rt0,rt1,rt4,rt1,(91952678,2966862),(48783343,5709798),(181283405,1440664),(111970609,2412060),(123728324,2171289),(126805715,2112166)] [rt181,rt181,rt181,rt181,rt181,rt181,rt181,rt181,rt462,rt462,rt462,rt272,rt272,rt272,rt462,rt272,rt272,rt272,rt0,rt272,(79998094,3426757),(103873876,2605557),(104233377,2596656),(123728324,2171289),(126805715,2112166)],
quote90 11937 115030514846 2667237753 133872368 1996037 0 0 0 0 0 0 [rt0,rt3,rt2,rt3,rt1,(167310983,1566336),(207047372,1238016),(102245587,2652788),rt1,rt1,(154555842,1712086),rt3,rt0,rt3,rt0,rt1,rt2,rt2,rt2,(70550167,3905348),(37291124,7510046),(170246094,1532797),(105153358,2574707),(121933689,2205768),(125577943,2135754)] [rt182,rt182,rt182,rt182,rt182,rt182,rt182,rt182,rt397,rt397,rt397,rt273,rt273,rt273,rt397,rt273,rt273,rt273,rt397,rt273,(61152408,4526607),(97887203,2779209),(97887203,2779209),(121933689,2205768),(125577943,2135754)]]
private theorem success : checkAll pk2_29_29_29_0_r134 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19125150045471552,37596145756408880,32952141716212392,45180812741348320,27784813757874788,41505499896449040,39712496426513232,47190857879286080⟩,⟨19125149536147204,34197965332970956,28527503872250980,40136467482016464,24924031486417224,37401059178088440,33461521901920804,42474697406533736⟩,⟨10148805192814372,26761918124807884,25209025400324844,32537637439601444,22789886805541592,30553865680688648,28632011291596552,34992014623098788⟩,⟨10148802071121572,25042312085592948,25209022278632044,31779058685772992,20990837814754916,29750222640340272,28632008169903752,34333695367092600⟩,⟨7682482188468116,23147830952767524,23839908008341612,30234654110868360,18820965484323992,28075993377511040,27507787473786484,32858254232081740⟩,⟨7682481939116520,23147830703415928,20608422595015316,28817289229896596,17555228496806958,27515974670802224,25183831891141588,31551289018416068⟩,⟨5227101294682852,20269746814626996,20608419305860580,27289626903308796,16674802930554942,25247478910762628,24831874040746372,30129642553141944⟩,⟨5227100481239336,20269746001183480,18685753741019848,26412141078780052,15720826980788752,24832667089307812,23385032205403164,29260435433932604⟩,⟨260096998907045,15353112715577142,14120525872863594,21649938416845928,11551781864448624,22372952664004568,21214115944112432,27916058708511408⟩,⟨10887016072,13652486500099456,14120521146588170,20696691986149800,11551777138173200,21153661087074956,21214111217837008,27160905501740324⟩,⟨9967154900,13652485580238284,14120520226726998,20696691066288628,11551776218312028,21153660167213780,21214110297975836,27160904581879152⟩,⟨6577275200,11962175685881594,14120516836847298,19882495096272728,11551772828432328,19964852097946244,21214106908096136,26424631423516184⟩,⟨1487595316,11962170596201710,11767093370572064,18562436771527656,10696081349777842,19372056162928240,19023222476652516,24845362396262520⟩,⟨683411060,6516535152692309,5581081483771290,12097615953052534,6417648600720574,12317807160891754,12239521458309876,16800588521248266⟩,⟨293154354,5117278894798525,3720720826727841,8837999428372011,3908306203441217,9072228447374236,7629026737014702,12792948980947724⟩]
private theorem credit : claim92 pk2_29_29_29_0_r134 mn introIndices startCap (flat92 48386902213398120) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_29_0_r134 lg 48386902213398120 ≤ 84514454485553231 := by decide +kernel
theorem cert : Cert pk2_29_29_29_0_r134 vx1 84514454485553231 := approve _ lg mn tickets _ success 48386902213398120 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_29_0_r134 84514454485553231 ≤ 88120841382305930 := by decide +kernel
end pk2_29_29_29_0_r134_v
namespace pk1_8_8_8_0_r134_v
private def lg : Ledger := ⟨vx1,![1001688429104,105414315327,1181115295,345725720],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx17,
vx0,
![477221851553,0,30469559670,0],
vx0,
![0,101757685186,0,0],
vx4,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,59010933909,10778102297,1669573377],
![28708011462909,885061387758,156925076256,0],
![31309119639584,0,0,0],
![0,357505105810,0,1672],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2549228903426,128840630884,18728881219,458024276]
  | some i => match i.val with
    | 1 => ![339162332140,51041109131,8669967050,546762869]
    | 3 => ![805804793801,56824507411,12098327939,310017478]
    | 4 => ![1471964133801,52578385776,19235937845,354778694]
    | 5 => vx10
    | 7 => vx10
    | 9 => ![2348915659489,134947661839,21144295959,499536628]
    | 10 => vx10
    | 12 => ![2391637424150,136261617780,19880259544,490432284]
    | 13 => ![2200798952905,130226917016,16578821805,534984794]
    | 15 => ![2496111393905,139616165214,21487148334,468168222]
    | 16 => ![3445785976530,148428587488,25315770761,358770411]
    | 17 => vx10
    | 18 => ![2455820915905,133152426410,18325388349,476754408]
    | 23 => ![2549228903426,133959244143,18728881219,458024276]
    | 24 => ![2549228903426,133959244143,18728881219,458024276]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt4,(158888371,1662579),(193158416,1342249),(149258769,1772615),(134946289,1979855),(99505820,2732259),rt0,(92763218,2938771),rt3,rt3,rt1,rt1,rt4,rt3,rt3,rt1,rt0,rt4,rt0,(107052211,2529403),rt325,rt3,rt1,rt183,rt184] [rt52,rt52,rt52,rt52,rt52,rt52,rt463,rt463,rt120,rt120,rt53,rt14,rt14,rt14,rt53,rt14,rt14,rt14,rt53,rt14,rt14,rt185,rt185,rt183,rt184],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,(214184510,1197686),rt1,(201203627,1275574),(181910133,1435470),(134135725,1992069),rt1,(113925937,2365409),rt1,rt4,(252193622,986161),rt0,rt4,rt2,rt0,rt3,rt0,rt4,rt0,(115118942,2336946),rt398,rt3,(236236269,1073080),rt326,rt327] [rt97,rt97,rt97,rt97,rt97,rt97,rt464,rt464,rt121,rt121,rt80,rt17,rt17,rt17,rt80,rt17,rt17,rt17,rt80,rt17,rt17,rt328,rt328,rt326,rt327],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt9,rt1,rt2,rt2,rt0,(206232797,1242619),rt2,(157985259,1672899),rt0,rt0,rt3,rt0,rt1,rt2,rt2,rt0,rt0,rt3,rt1,(131913318,2025557),rt465,rt3,(244019923,1029098),rt186,rt329] [rt98,rt98,rt98,rt98,rt98,rt98,rt466,rt466,rt187,rt187,rt99,rt87,rt87,rt87,rt99,rt87,rt87,rt87,rt99,rt87,rt467,rt188,rt188,rt186,rt329],
quote90 11937 130226130031 4538424688 137025441 1948526 0 0 0 0 0 0 [rt2,rt0,rt10,rt7,rt4,rt122,rt0,rt100,rt7,rt1,rt1,rt2,rt7,rt0,rt7,rt7,rt4,rt7,rt4,rt29,rt123,rt1,rt468,rt189,rt124] [rt8,rt8,rt8,rt8,rt8,rt8,rt39,rt39,rt54,rt54,rt27,rt6,rt6,rt6,rt27,rt6,rt6,rt6,rt27,rt6,rt125,rt190,rt190,rt189,rt124],
quote90 11937 130226130031 4821422952 137025441 1948526 0 0 0 0 0 0 [rt0,rt3,rt0,(244984953,1023645),rt2,rt122,rt4,rt100,rt2,rt3,rt3,rt9,rt0,rt1,rt2,rt1,rt3,rt3,rt1,rt29,rt123,rt1,rt468,rt189,rt124] [rt8,rt8,rt8,rt8,rt8,rt8,rt39,rt39,rt54,rt54,rt27,rt6,rt6,rt6,rt27,rt6,rt6,rt6,rt27,rt6,rt125,rt190,rt190,rt189,rt124],
quote90 11937 134946849859 4237296279 179188873 1458023 0 0 0 0 0 0 [rt1,rt1,rt2,rt0,rt4,rt0,rt1,(162474409,1621603),rt0,rt3,rt0,rt1,rt0,rt1,rt1,rt2,rt3,rt2,rt1,(133624477,1999773),(68007358,4058427),rt3,rt1,(143446175,1851776),(129500050,2061921)] [rt101,rt101,rt101,rt101,rt101,rt101,rt469,rt469,rt470,rt470,rt330,rt72,rt72,rt72,rt330,rt72,rt72,rt72,rt330,rt72,rt72,(143446246,1851775),(143446246,1851775),(143446175,1851776),(129500050,2061921)],
quote90 11937 130226130031 4939639164 137025441 1948526 0 0 0 0 0 0 [rt7,rt1,rt1,rt0,rt0,rt4,rt4,rt100,rt2,rt2,rt1,rt7,rt0,rt0,rt4,rt1,rt2,rt2,rt2,rt29,rt123,rt2,rt468,rt189,rt124] [rt8,rt8,rt8,rt8,rt8,rt8,rt39,rt39,rt54,rt54,rt27,rt6,rt6,rt6,rt27,rt6,rt6,rt6,rt27,rt6,rt125,rt190,rt190,rt189,rt124],
quote90 11937 136260806891 3972788854 168476699 1553016 0 0 0 0 0 0 [rt0,rt0,rt1,rt4,rt1,(200810633,1278831),rt0,(154671715,1710762),rt0,rt0,rt0,rt0,rt1,rt1,rt0,rt1,rt4,rt3,rt1,(130650273,2044589),(68821790,4007703),rt3,rt1,(142638484,1863947),(129587060,2060610)] [rt102,rt102,rt102,rt102,rt102,rt102,rt471,rt471,rt472,rt472,rt331,rt73,rt73,rt73,rt331,rt73,rt73,rt73,rt331,rt73,rt73,(142638555,1863946),(142638555,1863946),(142638484,1863947),(129587060,2060610)],
quote90 11937 130226130031 5051130818 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt10,rt33,rt7,rt332,rt4,(134292473,1989707),rt25,rt2,rt0,rt4,rt0,rt4,rt1,rt10,rt0,rt0,rt0,(122882186,2187546),rt123,rt2,rt2,(140528939,1895734),rt124] [rt8,rt8,rt8,rt8,rt8,rt8,rt333,rt333,rt54,rt54,rt27,rt88,rt88,rt88,rt27,rt88,rt88,rt88,rt27,rt88,rt125,(140529010,1895733),(140529010,1895733),(140528939,1895734),rt124],
quote90 11937 139615376178 3768460506 182094402 1433943 0 0 0 0 0 0 [rt4,rt2,rt4,rt7,rt0,rt0,rt1,(164590782,1597419),rt0,rt0,rt1,rt2,rt4,rt2,rt7,rt2,rt10,rt4,rt2,(134431188,1987617),(70813438,3890967),rt3,(245186875,1022504),(143665250,1848475),(129799838,2057403)] [rt334,rt334,rt334,rt334,rt334,rt334,(104068661,2600585),(104068661,2600585),(153318051,1726230),(153318051,1726230),(119409468,2254264),rt191,rt191,rt191,(119409468,2254264),rt191,rt191,rt191,(119409468,2254264),rt191,rt191,(143665321,1848474),(143665321,1848474),(143665250,1848475),(129799838,2057403)],
quote90 10200 148427775228 203145073 202924386 1261313 0 0 0 0 0 0 [rt0,rt3,rt0,rt0,rt0,rt3,rt0,(188224256,1383141),rt2,rt0,rt2,rt2,rt1,rt1,rt1,rt4,rt0,rt0,rt0,(143439713,1851874),(88917652,3072047),rt3,(249362036,998912),(146111654,1811612),(131734002,2028259)] [rt40,rt40,rt40,rt40,rt40,rt40,rt335,rt335,rt0,(192515453,1347578),rt336,rt89,rt89,rt89,rt336,rt89,rt89,rt89,rt336,rt89,(145812942,1816113),(146111725,1811611),(146111725,1811611),(146111654,1811612),(131734002,2028259)],
quote90 11937 130226130031 4882305065 137025441 1948526 0 0 0 0 0 0 [rt4,rt2,rt1,rt25,rt4,rt2,rt4,rt100,rt2,rt2,rt0,rt1,rt0,rt2,rt4,rt25,rt0,rt0,rt0,rt29,rt123,rt0,rt468,rt189,rt124] [rt8,rt8,rt8,rt8,rt8,rt8,rt39,rt39,rt54,rt54,rt27,rt6,rt6,rt6,rt27,rt6,rt6,rt6,rt27,rt6,rt125,rt190,rt190,rt189,rt124],
quote90 11937 133151616545 4753015590 155299829 1703585 0 0 0 0 0 0 [rt1,rt3,rt1,rt0,rt1,(185104870,1408994),rt1,(145073748,1827251),rt1,rt1,rt1,rt0,rt2,rt3,rt3,rt3,rt0,rt2,rt2,(126991754,2108592),(70045354,3932922),rt9,rt1,(141644956,1878918),(129717780,2058640)] [rt103,rt103,rt103,rt103,rt103,rt103,rt473,rt473,rt474,rt474,rt337,rt90,rt90,rt90,rt337,rt90,rt90,rt90,rt337,rt90,(114864921,2343007),(141645027,1878916),(141645027,1878916),(141644956,1878918),(129717780,2058640)],
quote90 11937 133958459404 1688024129 158719261 1664512 0 0 0 0 0 0 [rt1,rt3,rt2,rt2,rt0,rt104,rt1,rt66,rt1,rt2,rt0,rt4,rt0,rt1,rt2,rt1,rt1,rt2,rt4,rt338,rt339,rt0,rt1,rt340,rt341] [rt12,rt12,rt12,rt12,rt12,rt12,rt24,rt24,rt105,rt105,rt59,rt32,rt32,rt32,rt59,rt32,rt32,rt32,rt59,rt32,rt342,rt343,rt343,rt340,rt341],
quote90 11803 133958459404 297096534 158719261 1664512 0 0 0 0 0 0 [rt1,(302078675,810769),rt3,rt3,rt3,rt104,rt3,rt66,rt0,rt4,rt3,rt1,rt2,rt0,rt1,rt1,rt4,rt1,rt1,rt338,rt339,rt1,rt1,rt340,rt341] [rt12,rt12,rt12,rt12,rt12,rt12,rt24,rt24,rt105,rt105,rt59,rt32,rt32,rt32,rt59,rt32,rt32,rt32,rt59,rt32,rt342,rt343,rt343,rt340,rt341],
quote90 11937 128839624891 5056043250 158719261 1664512 0 0 0 0 0 0 [rt3,(302078675,810769),rt1,rt1,rt0,rt104,rt4,rt66,rt0,rt2,rt3,rt0,rt3,rt4,rt1,rt0,rt4,rt1,rt0,rt338,rt339,rt3,(242178950,1039501),rt340,rt341] [rt12,rt12,rt12,rt12,rt12,rt12,rt24,rt24,rt105,rt105,rt59,rt6,rt6,rt6,rt59,rt6,rt6,rt6,rt59,rt6,rt342,rt343,rt343,rt340,rt341]]
private theorem success : checkAll pk1_8_8_8_0_r134 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨36015032711204008,54486028422141344,49842024381944848,62070695407080768,44674696423607248,58395382562181504,56602379092245688,64080740545018544⟩,⟨36015031230286944,51087847027110704,45417385566390712,57026349176156200,41813913180556968,54290940872228176,50351403596060552,59364579100673480⟩,⟨21700370996645848,38775886634180000,42098907246039744,49427519285316344,34712950955873672,46294705281467752,45521893137311448,51881896468813688⟩,⟨21700369716277432,37008419700101904,42098905965671328,48668942372812272,34712949675505256,45095890834064160,45521891856943032,51223579054131888⟩,⟨18703855686434572,34838230196093460,40244492206852224,46672130112675792,31897425195843920,42885984245470872,44098335305264704,49559058544499600⟩,⟨18588183449767864,34225426770663636,35936361690394696,44305346916985336,30398152721037048,41971463527485816,41007946845937024,47779088931940936⟩,⟨15990513284338306,31315355484931080,35936360350030632,42747888684677272,29489692205959956,39163659297780600,40617823570531240,46228902660542528⟩,⟨15990513127771722,31315355328364496,33443129310252512,41318821878142416,28364760472591564,38509633823476560,38744833853131544,45010169983173344⟩,⟨10370108746754400,28851817766245212,30949897043605064,39692732207247696,23433899946926756,36739998961879664,36003147240042604,43160591859377392⟩,⟨10370108502541428,26769371435329044,30949896799392092,38707623775582040,23433899702713784,35240719955418472,36003146995829632,42354118981999928⟩,⟨10370108369606772,26769371302394388,30949896666457436,38707623642647384,23433899569779128,35240719822483816,36003146862894976,42354118849065272⟩,⟨9064599622307786,24738984966121372,30949895264720028,37747141758143600,23264714264711660,33778921627554400,36003145461157568,41567806629992496⟩,⟨9064595738209998,24738981082023584,27302342106886868,35446090566047072,22212850036732104,33109292805572688,33392830629200372,39922207578566416⟩,⟨21143092032,17825042533139694,20007243437219116,26595752581141268,16953548195126258,24517468583565584,25355400336897280,30923458633980064⟩,⟨21038007336,6321739790426917,9465337098277370,15787055850696954,10010849384147892,16385308665728176,19476165444417928,25850624725998216⟩]
private theorem credit : claim92 pk1_8_8_8_0_r134 mn introIndices startCap (flat92 65276788171165368) qs92 = true := by decide +kernel
private theorem amount : price pk1_8_8_8_0_r134 lg 65276788171165368 ≤ 113613830517909319 := by decide +kernel
theorem cert : Cert pk1_8_8_8_0_r134 vx1 113613830517909319 := approve _ lg mn tickets _ success 65276788171165368 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_8_8_8_0_r134 113613830517909319 ≤ 117976916073017311 := by decide +kernel
end pk1_8_8_8_0_r134_v
namespace pk1_16_16_16_0_r134_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx17,
vx0,
![4057371535591,17982430249,30078336390,0],
![1621041873544,180336653832,12169466802,0],
vx0,
![0,0,1387083938,416858460],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,4075739590,237852325,2742138881],
![3037043962828,487667247637,118385935306,0],
![0,49090330740,12380320528,0],
![29874016932078,512324959381,0,0],
![20700024612651,151857751235,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2549228930940,128840533900,18728881125,458023474]
  | some i => match i.val with
    | 1 => ![339162344145,51041092931,8669966993,546762873]
    | 3 => ![805804793800,56824507411,12098327937,288942867]
    | 4 => ![1486498353957,51596681600,19235937884,385046874]
    | 5 => vx11
    | 7 => vx11
    | 9 => ![2357604368700,130674686538,21968561322,497685072]
    | 10 => vx11
    | 12 => ![2406431656259,146064973061,18628572035,487279726]
    | 13 => ![2200798893420,130226917016,16578821685,534984794]
    | 15 => ![2592664109400,154780338593,20652963910,450494282]
    | 16 => ![3445785992546,165896519609,25315771140,332896944]
    | 17 => vx11
    | 18 => ![2460935111259,131883397051,18531737133,475664514]
    | 23 => ![2549228930940,150193253213,18728881673,458022794]
    | 24 => ![2549228930940,150193253213,18728881673,458022794]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292156,1390866),rt443,rt4,rt444,rt445,rt446,rt0,(89760304,3042843),rt3,rt3,rt1,rt3,rt0,rt3,rt1,rt4,rt2,rt0,rt1,(136884812,1950645),(146681140,1803031),(196480095,1314721),(121356921,2216849),rt56,rt57] [rt26,rt26,rt26,rt26,rt26,rt26,(64341355,4296703),(64341355,4296703),rt3,rt3,rt1,rt192,rt192,rt192,(247341709,1010328),rt192,rt192,rt192,(247341709,1010328),rt192,rt192,rt85,rt85,rt56,rt57],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,(206338188,1242023),rt1,(193832839,1336660),rt0,(129221867,2066112),rt0,(110923024,2437053),rt2,rt2,rt1,rt0,rt1,rt0,rt1,rt9,rt0,rt2,rt2,(144951543,1829093),(155577019,1700418),(205023840,1249450),(126634008,2115465),rt166,rt167] [rt58,rt58,rt58,rt58,rt58,rt58,(79511093,3449873),(79511093,3449873),rt3,rt1,rt3,rt193,rt193,rt193,(262342424,950479),rt193,rt193,rt193,rt3,rt193,rt193,(115161736,2335925),(117883527,2283580),rt166,rt167],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt3,rt3,rt0,rt0,rt2,rt447,rt0,(154982346,1707213),rt2,rt1,rt3,rt4,rt3,rt0,rt2,rt2,rt0,rt3,rt3,(161745920,1629927),(168553490,1552138),(217486650,1179027),(134331725,1989116),rt309,rt310] [rt96,rt96,rt96,rt96,rt96,rt96,(101685370,2669038),(101685370,2669038),rt3,rt1,rt3,rt194,rt194,rt194,rt1,rt194,rt194,rt194,(284224055,873544),rt194,rt194,(119722509,2248250),(125049328,2145910),rt309,rt310],
quote90 11937 130226130031 4538424688 137025441 1948526 0 0 0 0 0 0 [rt1,rt2,rt7,rt4,rt4,rt2,rt0,rt100,rt7,rt1,rt4,rt0,rt7,rt1,rt10,rt4,rt7,rt4,rt7,rt158,rt2,(213437196,1201909),rt399,rt126,rt127] [rt8,rt8,rt8,rt8,rt8,rt8,rt39,rt39,rt0,rt2,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt400,rt401,rt126,rt127],
quote90 11937 130226130031 4821422952 137025441 1948526 0 0 0 0 0 0 [rt4,rt0,rt0,rt1,rt4,rt122,rt2,rt100,rt1,rt2,rt9,rt3,rt0,rt3,rt2,rt4,rt3,rt0,rt1,rt158,rt255,(213437196,1201909),rt399,rt126,rt127] [rt8,rt8,rt8,rt8,rt8,rt8,rt39,rt39,rt1,rt3,rt311,rt11,rt11,rt11,rt311,rt11,rt11,rt11,rt311,rt11,rt11,rt400,rt401,rt126,rt127],
quote90 11937 130673846249 4393119446 186174178 1400132 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt0,rt0,rt1,(167562471,1563462),rt1,rt1,rt1,rt3,rt2,rt3,rt3,rt4,rt1,rt0,rt9,(166541167,1575133),(167326410,1566160),(216308143,1185687),(133603814,2000084),(124105668,2164040),(127063868,2107207)] [rt344,rt344,rt344,rt344,rt344,rt344,(99616201,2729057),(99616201,2729057),rt3,rt9,(282154886,880819),rt195,rt195,rt195,(282154886,880819),rt195,rt195,rt195,(282154886,880819),rt195,rt195,(113528660,2374887),(124371717,2158929),(124105668,2164040),(127063868,2107207)],
quote90 11937 130226130031 4939639164 137025441 1948526 0 0 0 0 0 0 [rt7,rt1,rt2,rt0,rt0,rt122,rt0,rt100,rt1,rt2,rt2,rt7,rt2,rt0,rt1,rt2,rt2,rt2,rt0,rt158,rt255,rt2,rt399,rt126,rt127] [rt8,rt8,rt8,rt8,rt8,rt8,rt39,rt39,rt3,rt9,rt1,rt11,rt11,rt11,rt3,rt11,rt11,rt11,rt1,rt11,rt11,rt400,rt401,rt126,rt127],
quote90 11937 146064167558 3600223695 157869183 1674226 0 0 0 0 0 0 [rt0,(300460785,816457),rt1,rt1,rt2,(188167331,1383613),rt1,rt2,rt2,rt0,rt0,rt2,rt3,rt0,rt0,rt1,rt4,rt1,rt1,(158682369,1664933),(168257233,1555523),(217202120,1180635),(134155984,1991764),(124251026,2161247),(127163313,2105296)] [rt345,rt345,rt345,rt345,rt345,rt345,(101185805,2683529),(101185805,2683529),rt1,rt3,(283724490,875301),rt196,rt196,rt196,(283724490,875301),rt196,rt196,rt196,(283724490,875301),rt196,rt196,(117848184,2284259),(124885731,2149053),(124251026,2161247),(127163313,2105296)],
quote90 11937 130226130031 5051130818 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt7,rt4,rt4,rt332,rt7,(134292473,1989707),rt4,rt4,rt0,rt7,rt4,rt2,rt3,rt2,rt1,rt4,rt1,(153859427,1720044),rt255,rt1,rt399,rt126,rt127] [rt8,rt8,rt8,rt8,rt8,rt8,rt333,rt333,rt0,rt0,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt400,rt401,rt126,rt127],
quote90 11937 154779465168 3184090947 175025046 1492531 0 0 0 0 0 0 [rt0,rt0,rt10,rt4,rt1,rt1,rt0,rt2,rt0,rt0,rt0,rt0,rt33,rt0,rt4,rt0,rt4,rt4,rt4,(163445644,1610504),(171807495,1519196),(220611848,1161368),(136262020,1960029),(124805438,2150596),(127542605,2098009)] [rt346,rt346,rt346,rt346,rt346,rt346,(107172450,2526535),(107172450,2526535),rt4,rt0,rt1,rt197,rt197,rt197,rt2,rt197,rt197,rt197,rt2,rt197,rt197,(120184095,2239382),(126846238,2111388),(124805438,2150596),(127542605,2098009)],
quote90 0 165895732484 0 202924386 1261313 0 0 0 0 0 0 [rt9,rt3,rt0,rt4,rt3,rt3,rt0,(188224256,1383141),rt1,rt1,rt0,rt0,rt3,rt2,rt4,rt0,rt0,rt3,rt0,(174416954,1497570),(188071068,1384411),(236231643,1073107),(145909665,1814656),(127345171,2101802),(129280124,2065235)] [rt40,rt40,rt40,rt40,rt40,rt40,rt335,rt335,rt1,rt3,rt3,rt274,rt274,rt274,rt3,rt274,rt274,rt274,(317135655,757829),rt274,(151148398,1751023),(123163525,2182140),(131074273,2038200),(127345171,2101802),(129280124,2065235)],
quote90 11937 130226130031 4882305065 137025441 1948526 0 0 0 0 0 0 [rt0,rt0,rt0,rt7,rt4,rt2,rt1,rt100,rt10,rt2,rt1,rt0,rt2,rt0,rt0,rt25,rt1,rt0,rt2,rt158,rt2,rt1,rt399,rt126,rt127] [rt8,rt8,rt8,rt8,rt8,rt8,rt39,rt39,rt0,rt1,rt311,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt3,rt11,rt11,rt400,rt401,rt126,rt127],
quote90 11937 131882552687 4795148298 157048549 1683603 0 0 0 0 0 0 [rt0,rt3,rt0,rt0,rt2,rt0,rt3,(146347507,1808058),rt3,rt3,rt3,rt1,rt3,rt3,rt1,rt3,rt0,rt1,rt0,(158454522,1667537),(169296268,1543651),(218200025,1174996),(134772345,1982476),(124413282,2158130),(127274318,2103164)] [rt347,rt347,rt347,rt347,rt347,rt347,(102937882,2632707),(102937882,2632707),rt1,rt3,(285476567,869141),rt198,rt198,rt198,(285476567,869141),rt198,rt198,rt198,(285476567,869141),rt198,rt198,(113896086,2366121),(125459501,2138030),(124413282,2158130),(127274318,2103164)],
quote90 11937 150192395835 793259708 158719261 1664512 0 0 0 0 0 0 [rt1,rt3,rt0,rt1,rt1,rt104,rt3,rt66,rt1,rt0,rt3,rt0,rt4,rt1,rt0,rt1,rt0,rt9,rt1,(158918390,1662236),(170979466,1526059),(219816596,1165862),(135770828,1967431),rt348,rt349] [rt12,rt12,rt12,rt12,rt12,rt12,rt24,rt24,(289720580,854219),rt3,rt3,rt91,rt91,rt91,rt3,rt91,rt91,rt91,rt475,rt91,(137412270,1942697),(118954650,2263002),(126388988,2120173),rt348,rt349],
quote90 0 150192395835 0 158719261 1664512 0 0 0 0 0 0 [rt1,(302078675,810769),rt3,rt3,rt1,rt104,(298818060,822233),rt66,rt1,rt0,rt1,rt0,rt0,rt1,rt2,rt1,rt2,rt1,rt0,(158918390,1662236),(170979466,1526059),(219816596,1165862),(135770828,1967431),rt348,rt349] [rt12,rt12,rt12,rt12,rt12,rt12,rt24,rt24,rt3,rt3,rt475,rt91,rt91,rt91,rt475,rt91,rt91,rt91,rt475,rt91,(137412270,1942697),(118954650,2263002),(126388988,2120173),rt348,rt349],
quote90 11937 128839624891 5056043250 158719261 1664512 0 0 0 0 0 0 [rt9,rt3,rt4,rt0,rt1,rt104,rt2,rt66,rt0,rt0,rt3,rt0,rt9,rt2,rt2,rt0,rt1,rt1,rt3,(158918390,1662236),(170979466,1526059),(219816596,1165862),(135770828,1967431),rt348,rt349] [rt12,rt12,rt12,rt12,rt12,rt12,rt24,rt24,rt3,rt1,rt1,rt11,rt11,rt11,rt3,rt11,rt11,rt11,rt1,rt11,(137412270,1942697),rt85,(126388988,2120173),rt348,rt349]]
private theorem success : checkAll pk1_16_16_16_0_r134 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨36015033517291160,54486029228228496,49842025188032000,62070696213167920,44674697229694400,58395383368268656,56602379898332840,64080741351105696⟩,⟨36015032037050464,51087847833874224,45417386373154232,57026349982919720,41813913987320488,54290941678991696,50351404402824072,59364579907437000⟩,⟨21700371940496792,38775887578030944,42098908189890688,49427520229167288,34712951899724616,46294706225318696,45521894081162392,51881897412664632⟩,⟨21700371109717200,37008421093541672,42098907359111096,48668943766252040,34712951068945024,45095892227503928,45521893250382800,51223580447571656⟩,⟨18703857570045244,34838232079704132,40244494090462896,46672131996286464,31897427079454592,42885986129081544,44098337188875376,49559060428110272⟩,⟨18588183098070972,34225426418967148,35936361338698128,44305346565288768,30398152369340480,41971463175789248,41007946494240456,47779088580244368⟩,⟨15990513402843266,31315355603436040,35936360468535592,42747888803182232,29489692324464912,39163659416285560,40617823689036200,46228902779047488⟩,⟨15990511812587482,31315354013180256,33443127995068272,41318820562958176,28364759157407320,38509632508292320,38744832537947328,45010168667989104⟩,⟨10370107880753666,28851816900244464,30949896177604324,39692731341246960,23433899080926016,36739998095878920,36003146374041884,43160590993376640⟩,⟨10370100441485222,26769363374272832,30949888738335880,38707615714525824,23433891641657572,35240711894362260,36003138934773440,42354110920943712⟩,⟨10370100257869370,26769363190656980,30949888554720028,38707615530909976,23433891458041720,35240711710746408,36003138751157588,42354110737327864⟩,⟨9064592018136760,24738977361950348,30949887660549004,37747134153972576,23264706660540636,33778914023383376,36003137856986564,41567799025821472⟩,⟨9064586502616968,24738971846430556,27302332871293840,35446081330454100,22212840801139076,33109283569979660,33392821393607364,39922198342973392⟩,⟨9064586272423848,15346438607111140,20007234093629972,26595743237552148,16953538851537110,24517459239976440,25355390993308144,30923449290390932⟩,⟨11670054072,6321730422473653,9465327730324106,15787046482743690,10010840016194628,16385299297774912,19476156076464664,25850615358044952⟩]
private theorem credit : claim92 pk1_16_16_16_0_r134 mn introIndices startCap (flat92 65276785546820232) qs92 = true := by decide +kernel
private theorem amount : price pk1_16_16_16_0_r134 lg 65276785546820232 ≤ 122577975871860089 := by decide +kernel
theorem cert : Cert pk1_16_16_16_0_r134 vx1 122577975871860089 := approve _ lg mn tickets _ success 65276785546820232 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_16_16_16_0_r134 122577975871860089 ≤ 126940705781648081 := by decide +kernel
end pk1_16_16_16_0_r134_v
namespace pk2_21_17_16_0_r134_v
private def lg : Ledger := ⟨vx1,![904854541683,116042192301,3219924375,646892395],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3915744119334,86550319592,37425280004,0],
![0,123996110446,0,0],
vx0,
![0,0,54179318987,783517079],
vx0,
vx0,
vx0,
vx0,
![0,0,0,2370016285],
vx0,
vx0,
vx0,
![0,0,73305362092,0],
![5571588893452,499906596727,0,0],
![0,49469828597,12380320528,0],
![29874016932078,679036059720,0,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2581726753874,146172834227,24675243140,560160852]
  | some i => match i.val with
    | 1 => ![339162344147,51041092743,8669966979,546762889]
    | 3 => ![767009209253,58285714048,12759172987,270022592]
    | 4 => ![1435012263923,55074262434,19235937719,308694356]
    | 5 => vx5
    | 7 => vx5
    | 9 => ![2213592190226,144073299311,22299536792,657501020]
    | 10 => vx5
    | 12 => ![2192286636485,168576581801,20953113064,664558322]
    | 13 => vx5
    | 15 => ![2342683864485,171841343087,23945086324,620327862]
    | 16 => ![3153358527656,186607019171,30138694798,452860732]
    | 17 => vx5
    | 18 => ![2224462909646,150172436627,21260643008,653900162]
    | 23 => ![2581726753874,173582008823,24675243334,560160776]
    | 24 => ![2581091508710,173567575943,24669171888,560305200]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(237797777,1064257),(191772389,1353736),rt0,(180149816,1450059),(162875181,1617023),(120099851,2241000),(148623596,1779873),(73394339,3749992),rt1,rt0,rt1,rt4,rt0,rt0,rt1,rt0,rt2,rt1,rt1,(243516401,1031943),(98363599,2765391),(196480095,1314721),(121356921,2216849),rt56,rt57] [rt26,rt26,rt26,rt26,rt26,rt26,rt26,rt26,(218208617,1174948),(218208617,1174948),(218208617,1174948),rt199,rt199,rt199,rt1,rt199,rt199,rt199,rt1,rt199,rt199,rt85,rt85,rt56,rt57],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt1,rt4,rt1,rt0,(161404962,1633823),rt0,(98636351,2757479),rt0,rt1,rt2,rt4,rt0,rt1,rt1,rt3,rt2,rt0,rt2,(248843286,1001843),(106519896,2542104),(204313533,1253464),(126195284,2123894),(122155379,2201509),(125729608,2132841)] [rt200,rt200,rt200,rt200,rt200,rt200,rt200,rt200,rt1,rt476,rt476,rt201,rt201,rt201,rt476,rt201,rt201,rt201,rt476,rt201,rt201,(115584001,2327759),(117475119,2291427),(122155379,2201509),(125729608,2132841)],
quote90 11937 55073474271 8038767761 221278160 1157603 221278160 1157603 176075538 1483825 99521492 2731804 [rt3,rt1,rt3,rt3,rt3,rt1,rt1,(138616381,1924553),rt2,rt1,rt3,rt0,rt2,rt4,rt3,rt2,rt1,rt0,rt0,(246481944,1015186),(119254437,2257242),(216543990,1184354),(133749487,1997889),(124144016,2163303),(127090103,2106703)] [rt202,rt202,rt202,rt202,rt202,rt202,rt202,rt202,rt1,rt1,rt3,rt203,rt203,rt203,rt1,rt203,rt203,rt203,rt3,rt203,rt203,(119722509,2248250),(124507323,2156323),(124144016,2163303),(127090103,2106703)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt4,rt1,rt0,rt4,rt2,rt0,rt1,rt402,rt2,rt0,rt0,rt1,rt10,rt0,rt7,rt2,rt4,rt7,rt10,rt1,rt403,rt0,rt404,rt128,rt129] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt7,rt0,rt0,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt0,rt18,rt18,rt85,rt405,rt128,rt129],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt3,rt4,rt3,rt3,rt477,(244201005,1028075),rt402,rt2,rt2,rt2,rt1,rt2,rt1,rt0,rt0,rt2,rt0,rt0,(226597402,1127546),rt403,(211127432,1214961),rt404,rt128,rt129] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt1,rt1,rt18,rt18,rt18,(252041328,986697),rt18,rt18,rt18,rt3,rt18,rt18,rt85,rt405,rt128,rt129],
quote90 11937 144072471852 3904513193 188979054 1376886 0 0 0 0 0 0 [rt1,rt1,rt2,rt1,rt3,(225247784,1135172),rt3,(137651410,1939093),rt0,rt3,rt0,rt3,rt1,rt3,rt3,rt2,rt3,rt0,rt3,(226597402,1127546),(116847190,2303490),rt1,(132321494,2019406),(123768098,2170525),(126832925,2111644)] [rt204,rt204,rt204,rt204,rt204,rt204,rt204,rt204,(259212393,961484),rt3,rt3,rt205,rt205,rt205,rt1,rt205,rt205,rt205,rt3,rt205,rt205,rt85,(123178005,2181862),(123768098,2170525),(126832925,2111644)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt25,rt0,rt4,rt0,rt4,rt477,rt4,rt402,rt1,rt7,rt2,rt33,rt1,rt0,rt1,rt0,rt0,rt3,rt2,rt0,rt403,rt0,rt404,rt128,rt129] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt3,rt4,rt18,rt18,rt18,rt1,rt18,rt18,rt18,rt1,rt18,rt18,rt85,rt405,rt128,rt129],
quote90 11937 168575788629 2744696090 177568679 1471450 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,rt2,(211647539,1212022),rt3,(129340148,2064330),rt2,rt1,rt0,rt1,rt3,rt0,rt2,rt2,rt0,rt3,rt1,(244614402,1025739),(116441027,2311294),(213841946,1199622),(132080556,2023037),(123704671,2171744),(126789533,2112477)] [rt206,rt206,rt206,rt206,rt206,rt206,rt206,rt206,rt3,rt3,rt3,rt207,rt207,rt207,rt3,rt207,rt207,rt207,rt1,rt207,rt207,(118762286,2266697),(122953716,2186171),(123704671,2171744),(126789533,2112477)],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt4,rt477,rt1,rt402,rt7,rt0,rt7,rt4,rt2,rt2,rt0,rt7,rt7,rt0,rt2,(226597402,1127546),rt403,rt0,rt404,rt128,rt129] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt7,rt2,rt2,rt18,rt18,rt18,rt7,rt18,rt18,rt18,rt7,rt18,rt18,rt85,rt405,rt128,rt129],
quote90 11937 171840483529 2526620539 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt4,rt2,rt2,rt4,rt2,(147809120,1789180),rt2,rt0,rt1,rt0,rt7,rt2,rt10,rt3,rt10,rt7,rt2,rt0,(119308142,2256210),rt0,(133781345,1997409),(124152402,2163142),(127095841,2106592)] [rt208,rt208,rt208,rt208,rt208,rt208,rt208,rt208,rt0,rt1,rt1,rt209,rt209,rt209,rt2,rt209,rt209,rt209,rt1,rt209,rt209,(120674090,2229968),(124536979,2155754),(124152402,2163142),(127095841,2106592)],
quote90 0 186606227920 0 250671290 991514 0 0 0 0 0 0 [rt3,rt3,rt1,rt3,rt3,rt1,rt9,(186041274,1401233),rt2,rt0,rt3,rt0,rt2,rt0,rt1,rt3,rt4,rt0,rt1,rt3,(134762516,1982624),(231438197,1100193),(142948969,1859268),(126565771,2116776),(128746909,2074872)] [rt210,rt210,rt210,rt210,rt210,rt210,rt210,rt210,rt3,rt1,rt3,rt211,rt211,rt211,rt3,rt211,rt211,rt211,rt3,rt211,rt211,(124631667,2153934),(132542415,2016077),(126565771,2116776),(128746909,2074872)],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt2,rt4,rt2,rt2,rt2,rt477,rt1,rt402,rt4,rt2,rt10,rt2,rt0,rt1,rt0,rt10,rt0,rt1,rt0,rt1,rt403,rt2,rt404,rt128,rt129] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt0,rt0,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt0,rt18,rt18,rt85,rt405,rt128,rt129],
quote90 11937 150171569602 4187955988 180174870 1449851 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt1,(214753908,1194469),rt1,(131238485,2035725),rt1,rt3,rt0,rt1,rt1,rt3,rt3,rt3,rt2,rt1,rt0,rt1,(117054425,2299509),(214431063,1196293),(132444427,2017554),(123800460,2169904),(126855065,2111218)] [rt212,rt212,rt212,rt212,rt212,rt212,rt212,rt212,rt3,rt3,rt1,rt213,rt213,rt213,rt3,rt213,rt213,rt213,rt1,rt213,rt213,(114825107,2343957),(123292443,2179664),(123800460,2169904),(126855065,2111218)],
quote90 0 173581199655 0 209112159 1226348 0 0 0 0 0 0 [rt1,rt3,rt1,rt9,rt3,(249244818,999574),rt3,(152316264,1737678),rt0,rt0,rt1,rt1,rt1,rt0,rt1,rt9,rt0,rt0,rt0,(248294822,1004942),(123865159,2168661),(220972201,1159332),(136484594,1956675),rt478,rt479] [rt74,rt74,rt74,rt74,rt74,rt74,rt74,rt74,rt3,rt1,rt3,rt75,rt75,rt75,rt3,rt75,rt75,rt75,rt1,rt75,rt75,(121140644,2221004),(127053432,2107407),rt478,rt479],
quote90 0 173566725584 0 209060708 1226639 0 0 0 0 0 0 [rt3,rt1,rt9,rt1,rt3,(249183493,999921),rt3,(152278787,1738106),rt3,rt0,rt0,rt0,rt2,rt4,rt0,rt9,rt1,rt0,rt1,rt1,(123853049,2168893),(220960571,1159398),(136477410,1956784),(124862139,2149507),(127581396,2097264)] [rt214,rt214,rt214,rt214,rt214,rt214,rt214,rt214,rt3,rt1,rt3,rt215,rt215,rt215,rt3,rt215,rt215,rt215,rt1,rt215,rt215,(121136764,2221079),(127046745,2107536),(124862139,2149507),(127581396,2097264)],
quote90 11937 146172018273 2184246238 209112159 1226348 0 0 0 0 0 0 [rt4,rt9,rt0,rt3,rt3,(249244818,999574),rt1,(152316264,1737678),rt0,rt0,rt3,rt0,rt1,rt0,rt1,rt0,rt2,rt4,rt1,(228141174,1118823),(123865159,2168661),(220972201,1159332),(136484594,1956675),rt478,rt479] [rt74,rt74,rt74,rt74,rt74,rt74,rt74,rt74,rt3,rt3,rt1,rt75,rt75,rt75,(274780970,906746),rt75,rt75,rt75,rt3,rt75,rt75,(113609315,2372963),(127053432,2107407),rt478,rt479]]
private theorem success : checkAll pk2_21_17_16_0_r134 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨32986358315318492,51457354026255824,46813349986059336,59042021011195248,41646022027721728,55366708166295992,53573704696360176,61052066149133032⟩,⟨32986357365083860,48059173161907616,42388711701187632,53997675310953120,38785239315353888,51262267007025096,47322729730857456,56335905235470392⟩,⟨17179744917179298,36892183077651528,39070232520990536,46398844560267128,34312478225653728,43448915402200800,42493218412262248,48853221743764488⟩,⟨17179740350554290,34851768245293432,38855214637487320,45640264361506472,30701973847610672,42503209443617416,42493213845637240,48194901042826088⟩,⟨14127904450416114,32603853764327676,36884712108863800,43670523567710816,27903876378292336,40145108202503784,40958363176501000,46554004063855888⟩,⟨14127903912117770,32376111541072048,32333350038875928,41457189068735848,26338424484553516,39288146932594520,37664043092233080,44838697616406304⟩,⟨11405060899703254,28980139853821604,32333345242215632,39759250102841528,25399148874628932,36270671874452488,37253984983776080,43215480098494560⟩,⟨11405059342825494,28980138296943844,29717308142523820,38411859764836280,24232973319840700,35663125982522164,35267560515694000,42019417701213600⟩,⟨5526617809200063,27082572708759612,27101267214810248,36844890978776224,19185299439487088,33975021371078952,32451097175678128,40201849589463888⟩,⟨5526617598680367,24653732509557148,27101267004290552,35747017668091352,19185299228967392,32308573618971432,32451096965158432,39328525163306352⟩,⟨5526617469843451,24653732380720232,27101266875453636,35747017539254436,19185299100130476,32308573490134516,32451096836321516,39328525034469440⟩,⟨4518938010756424,22285608462230532,27101261945929628,34676586337069376,19151857608954520,30683782207562388,32451091906797508,38477028994698544⟩,⟨4518930667834616,22285601119308724,23337533947145620,30170222932820680,18067930295795812,30061687920541928,29723655768524856,36839870804124688⟩,⟨4518930480582020,10438449778197118,15810092448168622,22428294970759684,12648330257358740,21095346232490196,21360856214575836,27221091196688584⟩,⟨2848897488,6368191268689147,7083172158600427,13451360578392086,8434827194866740,14872501099250526,15517996504569678,21955670408953464⟩]
private theorem credit : claim92 pk2_21_17_16_0_r134 mn introIndices startCap (flat92 62248110377235968) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_17_16_0_r134 lg 62248110377235968 ≤ 111480804245959140 := by decide +kernel
theorem cert : Cert pk2_21_17_16_0_r134 vx1 111480804245959140 := approve _ lg mn tickets _ success 62248110377235968 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_21_17_16_0_r134 111480804245959140 ≤ 115269002402567207 := by decide +kernel
end pk2_21_17_16_0_r134_v
namespace pk1_24_24_24_0_r134_v
private def lg : Ledger := ⟨vx1,![1001688429104,105414315327,1181115295,345725720],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx17,
vx0,
![477221851553,101757685186,3775437109,0],
![0,0,6013375453,0],
![0,0,20680747109,0],
vx4,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,59010933909,10778102297,2809985369],
![6409839408204,499573939716,97508218575,0],
![0,22621802645,35396642776,0],
![31636198196639,568689922059,0,0],
![20700024612651,151680829149,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2549228940442,128840498708,18728881491,458023089]
  | some i => match i.val with
    | 1 => ![339162362486,51041109131,8669967049,546763279]
    | 3 => ![805804793800,56824507411,12098327724,321306249]
    | 4 => ![1471964133800,52578385776,19235937956,354778694]
    | 5 => vx12
    | 7 => vx12
    | 9 => ![2348915653175,134947661839,21144295394,499536628]
    | 10 => vx12
    | 12 => ![2391637443754,136261617780,19880258900,490432284]
    | 13 => ![2200798952904,130226917016,16578821891,534984794]
    | 15 => ![2536189958554,138842551652,21151039816,460308276]
    | 16 => ![3445786089875,148428645065,25315770866,332896944]
    | 17 => vx12
    | 18 => ![2455820915904,133152426410,18325388496,476754408]
    | 23 => ![2549228940442,133959244143,18728881491,458023089]
    | 24 => ![2549228940442,133959244143,18728881491,458023089]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,(158888371,1662579),rt2,(149258769,1772615),(134946289,1979855),(99505820,2732259),(187845575,1386280),(92763218,2938771),rt3,rt3,(234521660,1082769),rt3,rt2,rt1,rt3,rt2,rt1,rt0,rt2,(107052211,2529403),rt325,(164216349,1601698),(101429056,2676473),rt56,rt57] [rt52,rt52,rt52,rt52,rt52,rt52,rt463,rt463,rt120,rt120,rt53,rt14,rt14,rt14,rt53,rt14,rt14,rt14,rt53,rt14,rt14,(94420251,2881343),(94420251,2881343),rt56,rt57],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,rt1,rt1,(201203627,1275574),rt0,(134135725,1992069),(230700082,1104363),(113925937,2365409),rt0,rt4,rt1,rt0,rt2,rt1,rt1,rt3,rt0,rt0,rt4,(115118942,2336946),rt398,(172760094,1511302),(106706143,2537660),rt166,rt167] [rt97,rt97,rt97,rt97,rt97,rt97,rt464,rt464,rt121,rt121,rt80,rt17,rt17,rt17,rt80,rt17,rt17,rt17,rt80,rt17,rt17,(99332689,2737281),(99332689,2737281),rt166,rt167],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt3,rt1,rt2,rt1,rt0,(206232797,1242619),rt2,(157985259,1672899),rt1,rt2,rt3,rt2,rt3,rt2,rt2,rt1,rt1,rt1,rt0,(131913318,2025557),rt465,rt0,(114239497,2357928),rt453,rt454] [rt98,rt98,rt98,rt98,rt98,rt98,rt466,rt466,rt187,rt187,rt99,rt87,rt87,rt87,rt99,rt87,rt87,rt87,rt99,rt87,rt467,(105015594,2577993),(106345484,2546265),rt453,rt454],
quote90 11937 130226130031 4538424688 137025441 1948526 0 0 0 0 0 0 [rt2,rt2,rt25,rt7,rt4,rt122,rt2,rt100,rt2,rt0,rt1,rt0,rt7,rt4,rt10,rt4,rt7,rt4,rt4,rt29,rt123,rt480,rt406,rt130,rt131] [rt8,rt8,rt8,rt8,rt8,rt8,rt39,rt39,rt54,rt54,rt27,rt6,rt6,rt6,rt27,rt6,rt6,rt6,rt27,rt6,rt125,rt481,rt407,rt130,rt131],
quote90 11937 130226130031 4821422952 137025441 1948526 0 0 0 0 0 0 [rt2,(260790438,955935),rt2,rt1,rt1,rt122,rt4,rt100,rt1,rt1,rt3,rt3,rt0,rt3,rt1,rt0,rt3,rt1,rt0,rt29,rt123,rt480,rt406,rt130,rt131] [rt8,rt8,rt8,rt8,rt8,rt8,rt39,rt39,rt54,rt54,rt27,rt6,rt6,rt6,rt27,rt6,rt6,rt6,rt27,rt6,rt125,rt481,rt407,rt130,rt131],
quote90 11937 134946849859 4237296279 179188873 1458023 0 0 0 0 0 0 [rt3,rt1,rt2,rt0,rt2,rt2,rt2,(162474409,1621603),rt1,rt3,rt3,rt0,rt1,rt3,rt1,rt0,rt3,rt2,rt3,(133624477,1999773),(68007358,4058427),(182672990,1429148),(112828893,2391583),(123882681,2168324),(126911315,2110138)] [rt101,rt101,rt101,rt101,rt101,rt101,rt469,rt469,rt470,rt470,rt330,rt72,rt72,rt72,rt330,rt72,rt72,rt72,rt330,rt72,rt72,(105032354,2577594),(105032354,2577594),(123882681,2168324),(126911315,2110138)],
quote90 11937 130226130031 4939639164 137025441 1948526 0 0 0 0 0 0 [rt4,rt0,rt0,rt0,rt4,rt2,rt1,rt100,rt1,rt4,rt1,rt0,rt1,rt0,rt1,rt0,rt0,rt1,rt4,rt29,rt123,rt2,rt406,rt130,rt131] [rt8,rt8,rt8,rt8,rt8,rt8,rt39,rt39,rt54,rt54,rt27,rt6,rt6,rt6,rt27,rt6,rt6,rt6,rt27,rt6,rt125,rt481,rt407,rt130,rt131],
quote90 11937 136260806891 3972788854 168476699 1553016 0 0 0 0 0 0 [rt1,rt3,rt3,rt1,rt4,(200810633,1278831),rt0,(154671715,1710762),rt1,rt1,rt2,rt2,rt3,rt1,rt0,rt1,rt3,rt3,rt2,(130650273,2044589),(68821790,4007703),(183455184,1422665),(113312019,2380056),(124009863,2165881),(126998325,2108466)] [rt102,rt102,rt102,rt102,rt102,rt102,rt471,rt471,rt472,rt472,rt331,rt73,rt73,rt73,rt331,rt73,rt73,rt73,rt331,rt73,rt73,(104672594,2586177),(105482095,2566864),(124009863,2165881),(126998325,2108466)],
quote90 11937 130226130031 5051130818 140498418 1896194 0 0 0 0 0 0 [rt2,rt2,rt7,rt2,rt10,rt2,rt25,(134292473,1989707),rt2,rt2,rt1,rt4,rt2,rt33,rt0,rt4,rt4,rt4,rt2,(122882186,2187546),rt123,rt480,rt406,rt130,rt131] [rt8,rt8,rt8,rt8,rt8,rt8,rt333,rt333,rt54,rt54,rt27,rt88,rt88,rt88,rt27,rt88,rt88,rt88,rt27,rt88,rt125,(102563050,2643580),rt407,rt130,rt131],
quote90 11937 138841751344 3798273231 179246029 1457549 0 0 0 0 0 0 [rt25,rt7,rt4,rt7,rt1,rt1,rt4,rt2,rt0,rt0,rt1,rt0,rt25,rt0,rt25,rt1,rt2,rt33,rt2,(133640346,1999533),(71577481,3849233),(186101793,1400731),(114946710,2341055),(124440194,2157613),(127292729,2102810)] [rt350,rt350,rt350,rt350,rt350,rt350,(105357030,2569847),(105357030,2569847),(154972278,1707328),(154972278,1707328),(120697838,2229511),rt275,rt275,rt275,(120697838,2229511),rt275,rt275,rt275,(120697838,2229511),rt275,(117377402,2293304),(105484595,2566804),(107003829,2530558),(124440194,2157613),(127292729,2102810)],
quote90 10200 148427775228 203145073 214540358 1195676 0 0 0 0 0 0 [rt1,rt3,rt1,rt1,rt3,(255714792,973781),rt0,(188224256,1383141),rt0,rt2,rt1,rt0,rt3,rt0,rt2,rt4,rt0,rt0,rt1,(143439713,1851874),(88917652,3072047),(202755571,1262712),(125233000,2142382),(127148051,2105589),(129145267,2067267)] [rt40,rt40,rt40,rt40,rt40,rt40,rt335,rt335,(192515453,1347578),(192515453,1347578),rt336,rt89,rt89,rt89,rt336,rt89,rt89,rt89,rt336,rt89,(145812942,1816113),(108145765,2503313),(116579330,2308637),(127148051,2105589),(129145267,2067267)],
quote90 11937 130226130031 4882305065 137025441 1948526 0 0 0 0 0 0 [rt1,rt0,rt2,rt2,rt0,rt122,rt1,rt100,rt4,rt0,rt1,rt3,rt0,rt0,rt4,rt7,rt0,rt0,rt0,rt29,rt123,rt480,rt406,rt130,rt131] [rt8,rt8,rt8,rt8,rt8,rt8,rt39,rt39,rt54,rt54,rt27,rt6,rt6,rt6,rt27,rt6,rt6,rt6,rt27,rt6,rt125,rt481,rt407,rt130,rt131],
quote90 11937 133151616545 4753015590 155299829 1703585 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt0,(185104870,1408994),rt1,(145073748,1827251),rt1,rt3,rt3,rt0,rt4,rt1,rt3,rt1,rt1,rt1,rt0,(126991754,2108592),(70045354,3932922),(184630314,1412926),(114037844,2362739),(124200936,2162210),(127129045,2105955)] [rt103,rt103,rt103,rt103,rt103,rt103,rt473,rt473,rt474,rt474,rt337,rt90,rt90,rt90,rt337,rt90,rt90,rt90,rt337,rt90,(114864921,2343007),(103679067,2611208),(106157765,2550743),(124200936,2162210),(127129045,2105955)],
quote90 11937 133958459404 1688024129 158719261 1664512 0 0 0 0 0 0 [rt1,rt3,rt2,rt1,rt3,rt104,rt0,rt66,rt1,rt0,rt4,rt2,rt0,rt1,rt0,rt1,rt0,rt0,rt1,rt338,rt339,(186340523,1398753),(115094163,2337537),rt351,rt352] [rt12,rt12,rt12,rt12,rt12,rt12,rt24,rt24,rt105,rt105,rt59,rt32,rt32,rt32,rt59,rt32,rt32,rt32,rt59,rt32,rt342,rt10,(107141093,2527283),rt351,rt352],
quote90 11803 133958459404 297096534 158719261 1664512 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,rt1,rt104,rt1,rt66,rt0,rt4,rt3,rt1,rt2,rt0,rt0,rt2,rt2,rt2,rt2,rt338,rt339,(186340523,1398753),(115094163,2337537),rt351,rt352] [rt12,rt12,rt12,rt12,rt12,rt12,rt24,rt24,rt105,rt105,rt59,rt32,rt32,rt32,rt59,rt32,rt32,rt32,rt59,rt32,rt342,rt10,(107141093,2527283),rt351,rt352],
quote90 11937 128839624891 5056043250 158719261 1664512 0 0 0 0 0 0 [rt9,rt3,rt0,rt0,rt1,rt104,rt1,rt66,rt2,rt2,rt1,rt0,rt3,rt0,rt2,rt0,rt0,rt3,rt1,rt338,rt339,(186340523,1398753),(115094163,2337537),rt351,rt352] [rt12,rt12,rt12,rt12,rt12,rt12,rt24,rt24,rt105,rt105,rt59,rt6,rt6,rt6,rt59,rt6,rt6,rt6,rt59,rt6,rt342,rt10,(107141093,2527283),rt351,rt352]]
private theorem success : checkAll pk1_24_24_24_0_r134 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨36015020196141400,54486015907078736,49842011866882240,62070682892018160,44674683908544640,58395370047118896,56602366577183080,64080728029955936⟩,⟨36015018787325568,51087834584149328,45417373123429336,57026336733194824,41813900737595592,54290928429266800,50351391153099176,59364566657712104⟩,⟨21700358543815736,38775874181349880,42098894793209632,49427506832486232,34712938503043560,46294692828637640,45521880684481336,51881884015983576⟩,⟨21700357172020336,37008407155844800,42098893421414232,48668929828555176,34712937131248160,45095878289807064,45521879312685936,51223566509874792⟩,⟨18703843045009996,34838217554668884,40244479565427648,46672117471251216,31897412554419344,42885971604046296,44098322663840128,49559045903075024⟩,⟨18588171028672908,34225414349568744,35936349269299792,44305334495890432,30398140299942144,41971451106390912,41007934424842120,47779076510846032⟩,⟨15990500763458090,31315342964050864,35936347829150416,42747876163797056,29489679685079736,39163646776900384,40617811049651024,46228890139662312⟩,⟨15990500571058258,31315342771651032,33443116753539048,41318809321428952,28364747915878096,38509621266763096,38744821296418104,45010157426459880⟩,⟨10370096154484680,29059704290599592,30949884451335340,39692719614977976,23433887354657032,36739986369609936,36003134647772900,43160579267107656⟩,⟨9064588614219796,26953832756615740,30949884256632040,38707611232821984,23433887159953732,35240707412658420,36003134453069600,42354106439239872⟩,⟨9064588390790880,26953832533186824,30949884033203124,38707611009393064,23433886936524816,35240707189229504,36003134229640684,42354106215810960⟩,⟨9064586890555640,24738972234369228,30949882532967884,37747129026391448,23264701532959516,33778908895802256,36003132729405444,41567793898240352⟩,⟨9064582953609804,24738968297423392,27302329322286676,35446077781446900,22212837252131912,33109280020972496,33392817844600196,39922194793966224⟩,⟨9064582726673204,15346435061360566,20007230547879328,26595739691801484,16953535305786466,24517455694225796,25355387447557500,30923445744640284⟩,⟨8125447168,6321726877866749,9465324185717202,15787042938136786,10010836471587724,16385295753168008,19476152531857760,25850611813438048⟩]
private theorem credit : claim92 pk1_24_24_24_0_r134 mn introIndices startCap (flat92 65276778468057560) qs92 = true := by decide +kernel
private theorem amount : price pk1_24_24_24_0_r134 lg 65276778468057560 ≤ 110190101914188326 := by decide +kernel
theorem cert : Cert pk1_24_24_24_0_r134 vx1 110190101914188326 := approve _ lg mn tickets _ success 65276778468057560 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_24_24_24_0_r134 110190101914188326 ≤ 114552831823976318 := by decide +kernel
end pk1_24_24_24_0_r134_v
namespace p_25_25_24_0_0_r134_v
private def lg : Ledger := ⟨vx1,vx18,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![368754727384,0,2978543098,0],
![0,101757685186,26496805037,0],
vx0,
vx4,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,558584873624,10663300127,2809985369],
![6398582581562,0,98617232281,0],
![0,21764884352,34599748765,0],
![31647455023281,569836657977,0,0],
![20700024612651,151711610796,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2384750847425,129161205816,17520481144,491900243]
  | some i => match i.val with
    | 1 => ![339162332019,51041107484,8669967025,546763333]
    | 3 => ![805804793801,56824507411,12098327596,320257753]
    | 4 => ![1486498361269,51596681600,19235937754,385046874]
    | 5 => vx13
    | 7 => vx13
    | 9 => ![2231223151197,133371158108,22470987150,527238234]
    | 10 => vx13
    | 12 => ![2277692870346,134800393097,18775008619,515406040]
    | 13 => ![2094334837761,131217734240,16578821722,562667710]
    | 15 => ![2454536048946,138585701776,20667996758,479804202]
    | 16 => ![3350924648526,147638088231,24618835994,354390248]
    | 17 => vx13
    | 18 => ![2340079667425,133267362199,18008354244,501419690]
    | 23 => ![2434963453425,133029469383,17889386074,483196688]
    | 24 => ![2384750847425,132291789886,17520481144,491900243]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(188791468,1378441),(152251172,1738421),(185089664,1409120),(143023825,1858140),(129309216,2064796),(95349190,2852828),rt0,(97682316,2785152),rt3,rt9,(233504559,1088516),rt3,rt0,rt1,rt3,rt0,rt0,rt1,rt2,(106587934,2540480),rt325,(164010248,1604053),(101301756,2680165),rt56,rt57] [rt60,rt60,rt60,rt60,rt60,rt60,rt353,rt353,rt120,rt120,rt53,rt14,rt14,rt14,rt53,rt14,rt14,rt14,rt53,rt14,rt14,(94301748,2885450),(94301748,2885450),rt56,rt57],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,rt1,rt4,(194968682,1327247),rt0,(129979095,2054702),(240661257,1048077),(118845036,2265108),rt0,rt0,rt3,rt0,rt1,rt0,rt0,rt1,rt2,rt1,rt1,(114654665,2348023),rt398,(172553993,1513010),(106578843,2540697),rt166,rt167] [rt61,rt61,rt61,rt61,rt61,rt61,rt354,rt354,rt121,rt121,rt80,rt17,rt17,rt17,rt80,rt17,rt17,rt17,rt80,rt17,rt17,(99214186,2740718),(99214186,2740718),rt166,rt167],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt1,rt3,rt1,rt1,rt1,(202076168,1268343),rt4,(162904358,1616690),rt0,rt0,rt3,rt3,rt1,rt2,rt1,rt4,rt0,rt1,rt1,(131449042,2032553),(70662368,3899219),(185016803,1409723),(114276561,2357044),rt309,rt310] [rt355,rt355,rt355,rt355,rt355,rt355,(107300709,2523475),(107300709,2523475),(152990969,1729968),(152990969,1729968),rt216,rt44,rt44,rt44,rt216,rt44,rt44,rt44,rt216,rt44,(115876741,2322135),(105524791,2565845),(106379987,2545441),rt309,rt310],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt7,rt0,rt7,rt4,rt25,rt69,rt1,rt68,rt4,rt1,rt0,rt1,rt7,rt0,rt10,rt7,rt2,rt4,rt10,rt29,rt81,rt0,rt408,rt132,rt133] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt28,rt28,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt134,rt134,rt132,rt133],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt4,rt0,rt1,rt2,rt2,rt69,rt1,rt68,rt0,rt0,(267088300,933793),rt1,rt0,rt3,rt0,rt4,rt3,rt0,rt0,rt29,rt81,(178831281,1460986),rt408,rt132,rt133] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt28,rt28,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt134,rt134,rt132,rt133],
quote90 11937 133370372590 4294785507 190432024 1364844 0 0 0 0 0 0 [rt1,rt3,rt3,rt0,rt0,rt1,rt0,(178123126,1466855),rt4,rt3,rt3,rt1,rt2,rt3,rt3,rt1,rt9,rt0,rt9,(137250078,1945141),(66831490,4131663),(181337566,1440215),(112004062,2411262),(123699056,2171852),(126785691,2112551)] [rt62,rt62,rt62,rt62,rt62,rt62,rt356,rt356,rt357,rt357,rt145,rt41,rt41,rt41,rt145,rt41,rt41,rt41,rt145,rt41,rt41,(104264519,2595913),(104264519,2595913),(123699056,2171852),(126785691,2112551)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt4,rt0,rt2,rt1,rt0,rt69,rt0,rt68,rt2,rt2,rt1,rt2,rt1,rt4,rt1,rt2,rt1,rt0,rt1,rt29,rt81,(178831281,1460986),rt408,rt132,rt133] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt28,rt28,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt134,rt134,rt132,rt133],
quote90 11937 134799598261 4028320364 159110168 1660045 0 0 0 0 0 0 [rt3,rt3,rt0,rt0,rt0,(189646486,1371355),rt1,(155308442,1703487),rt4,rt2,rt0,rt1,rt3,rt2,rt2,rt1,rt1,rt3,rt2,(128553657,2078585),(67717369,4076489),(182188379,1433164),(112529570,2398724),(123837396,2169194),(126880334,2110733)] [rt63,rt63,rt63,rt63,rt63,rt63,rt358,rt358,rt359,rt359,rt146,rt42,rt42,rt42,rt146,rt42,rt42,rt42,rt146,rt42,rt42,(104738505,2584604),(104753715,2584241),(123837396,2169194),(126880334,2110733)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt2,rt2,rt4,rt10,rt4,rt332,rt7,rt448,rt25,rt2,rt2,rt7,rt1,rt7,rt1,rt4,rt0,rt0,rt0,rt456,rt81,rt4,rt408,rt132,rt133] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt28,rt28,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt134,rt134,rt132,rt133],
quote90 11937 138584904595 3808171182 175152444 1491475 0 0 0 0 0 0 [rt2,rt10,rt25,rt7,rt1,rt0,rt1,(166993556,1569963),rt2,rt4,rt2,rt2,rt2,rt0,rt10,rt2,rt33,rt7,rt4,(133007748,2009066),(71088634,3875935),(185426196,1406331),(114529425,2351011),(124363856,2159080),(127240503,2103813)] [rt36,rt36,rt36,rt36,rt36,rt36,rt161,rt161,rt2,(153913878,1719422),rt147,rt45,rt45,rt45,rt147,rt45,rt45,rt45,rt147,rt45,(116575761,2308705),(105948082,2555746),(106615378,2539826),(124363856,2159080),(127240503,2103813)],
quote90 11212 147637230599 245433094 208634130 1229050 0 0 0 0 0 0 [rt3,rt1,rt1,rt4,rt1,(248675046,1002794),rt1,rt449,rt1,rt1,rt2,rt0,rt1,rt1,rt1,rt4,rt2,rt1,rt1,(142303840,1868989),(88177025,3097715),(201838159,1270315),(124666356,2153268),(127032394,2107811),(129066142,2068739)] [rt37,rt37,rt37,rt37,rt37,rt37,rt162,rt162,rt360,rt360,rt148,rt46,rt46,rt46,rt148,rt46,rt46,rt46,rt148,rt46,(144598413,1834414),(108472580,2495516),(116051842,2318771),(127032394,2107811),(129066142,2068739)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt3,rt4,rt7,rt69,rt4,rt68,rt33,rt0,rt1,rt0,rt4,rt0,rt0,rt7,rt1,rt0,rt0,rt29,rt81,rt0,rt408,rt132,rt133] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt28,rt28,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt134,rt134,rt132,rt133],
quote90 11937 133266560432 4749199472 152613095 1734286 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt0,(181902499,1435533),rt1,(150576005,1757563),rt9,rt3,rt3,rt0,rt1,rt3,rt3,rt3,rt2,rt1,rt0,(126749764,2113241),(68906684,4002415),(183330617,1423698),(113235079,2381892),(124023120,2165626),(127007395,2108292)] [rt64,rt64,rt64,rt64,rt64,rt64,rt361,rt361,rt362,rt362,rt149,rt47,rt47,rt47,rt149,rt47,rt47,rt47,rt149,rt47,(112997657,2387556),(104248630,2596292),(105410472,2568572),(124023120,2165626),(127007395,2108292)],
quote90 11937 133028667512 1739271385 151604895 1745806 0 0 0 0 0 0 [rt9,(288538431,858375),rt2,rt1,(245060038,1023221),(180700807,1445492),rt4,rt450,rt4,rt2,rt0,rt2,rt0,rt1,rt1,rt1,rt2,rt1,rt2,(126469840,2118619),(70715509,3896316),(185067840,1409300),(114308084,2356292),(124305588,2160199),(127200641,2104579)] [rt38,rt38,rt38,rt38,rt38,rt38,rt164,rt164,rt363,rt363,rt150,rt48,rt48,rt48,rt150,rt48,rt48,rt48,rt150,rt48,(115963885,2320461),(104172612,2598105),(106409332,2544741),(124305588,2160199),(127200641,2104579)],
quote90 11937 132290987815 405683747 148478580 1781530 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt1,rt259,rt3,rt66,rt1,rt0,rt3,rt4,rt3,rt4,rt0,rt0,rt1,rt1,rt0,rt364,rt365,(184148500,1416919),(113740249,2369839),rt482,rt483] [rt13,rt13,rt13,rt13,rt13,rt13,rt24,rt24,rt106,rt106,rt65,rt49,rt49,rt49,rt65,rt49,rt49,rt49,rt65,rt49,rt366,rt10,(105880734,2557353),rt482,rt483],
quote90 11937 129160224163 2989995591 148478580 1781530 0 0 0 0 0 0 [rt0,rt3,rt0,rt1,rt2,rt259,rt4,rt66,rt1,rt1,rt3,rt1,rt1,rt2,rt4,rt4,rt2,rt3,rt2,rt364,rt365,(184148500,1416919),(113740249,2369839),rt482,rt483] [rt13,rt13,rt13,rt13,rt13,rt13,rt24,rt24,rt106,rt106,rt65,rt6,rt6,rt6,rt65,rt6,rt6,rt6,rt65,rt6,rt366,rt10,(105880734,2557353),rt482,rt483]]
private theorem success : checkAll p_25_25_24_0_0_r134 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28148546402277484,46619542113214816,41975538073018328,54204209098154256,36808210114680720,50528896253254976,48735892783319168,56214254236092024⟩,⟨28148545036377916,43221360833201672,37550899372481688,49159862982247176,33947426986647940,46424454678319144,42484917402151512,51498092906764448⟩,⟨19954153573651772,30957875725649376,34232420733082808,41561032772359408,28889945774070580,38522753287326200,37655406624354512,44015409955856752⟩,⟨14459918286403816,29818892284353508,34232419058397216,40802455465538168,27023583201096760,37525671536707136,37655404949668920,43357092146857768⟩,⟨11525760226074430,27713295877349800,32434917215914992,38866595703538936,24272423834542840,35340340470946216,36254796712030088,41721738831302312⟩,⟨11040400648174234,27226677875933276,28253085006471056,36635934926825296,22823938522104708,34473630046561716,33221362652490260,40012557959013232⟩,⟨8872687769007944,24214431693541788,28253083240904620,35075896068457504,21917510766235928,31683236001525900,32839185683383888,38466198666533696⟩,⟨8872687476009604,24214431400543448,25830533513919200,33718212728594696,20830441890135256,31060835349528884,31003689149756812,37293318431091504⟩,⟨3211547605619268,21941731308881052,23407982049222828,32163226370540548,15939018921223110,29364052852101560,28322117859538632,35508537754261032⟩,⟨3211547059743004,19831287528834448,23407981503346564,31176719422262284,15939018375346846,27851372426689696,28322117313662368,34698799755458300⟩,⟨3211546830929904,19831287300021348,23407981274533464,31176719193449184,15939018146533746,27851372197876596,28322117084849268,34698799526645200⟩,⟨2129206995376590,17773603364198558,23407979492026760,30214873668600540,15823932927509872,26376507532822680,28322115302342564,33909303727535192⟩,⟨2129204044423970,17773600413245938,19861514458299112,28141325666914260,14809505833436268,25739252421231240,25766669548378168,32319574812484840⟩,⟨2129203499101030,9050417925684142,12768589747426116,19398228078765820,9737384572508410,17306021744731382,17937718009217526,23531950759913984⟩,⟨11181006840,5219612599569444,6377222686957448,11596824105520052,6972074308739972,12241013401083310,13349285814690578,18618224907033920⟩]
private theorem credit : claim92 p_25_25_24_0_0_r134 mn introIndices startCap (flat92 57410304030347888) qs92 = true := by decide +kernel
private theorem amount : price p_25_25_24_0_0_r134 lg 57410304030347888 ≤ 102449873599373273 := by decide +kernel
theorem cert : Cert p_25_25_24_0_0_r134 vx1 102449873599373273 := approve _ lg mn tickets _ success 57410304030347888 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_25_24_0_0_r134 102449873599373273 ≤ 106228999644494342 := by decide +kernel
end p_25_25_24_0_0_r134_v
namespace p_9_8_8_0_0_r134_v
private def lg : Ledger := ⟨vx1,vx18,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![368754727384,0,29475348135,0],
![0,101757685186,0,0],
vx0,
vx4,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,55306663748,10663300127,81169343],
![29019593500128,890303238640,157237195951,1600413545],
![30997537602365,0,0,0],
![0,206170322291,0,0],
![0,150117802071,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2384750847426,129161070686,17520481372,491900164]
  | some i => match i.val with
    | 1 => ![339162332019,51041109131,8669966977,546762981]
    | 3 => ![805804793802,56824507411,12098327938,292190407]
    | 4 => ![1471964133802,52578385776,19235937844,354778694]
    | 5 => ![2094334825860,131217734240,15954821594,562667710]
    | 7 => vx2
    | 9 => ![2231223140815,133371209575,22470987501,527238234]
    | 10 => vx2
    | 12 => ![2277692824815,134800393097,18775008847,515406040]
    | 13 => ![2094334825860,131217734240,16578821722,562667710]
    | 15 => ![2454535923775,138585701776,20667997057,479804279]
    | 16 => ![3350924524775,147638019883,24618836427,384940239]
    | 17 => ![2094334825860,131217734240,15954821594,562667710]
    | 18 => ![2340079667426,133267362199,18008353815,501419690]
    | 23 => ![2434963453426,133029469383,17889386507,486341284]
    | 24 => ![2384750847426,132291789886,17520481372,491900164]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt4,rt0,(143023825,1858140),(129309216,2064796),(95349190,2852828),rt0,(97682316,2785152),rt1,rt3,(233504559,1088516),rt1,rt2,rt1,rt3,rt1,rt2,rt1,rt0,(106587934,2540480),rt325,rt3,rt1,rt183,rt184] [rt60,rt60,rt60,rt60,rt60,rt60,rt353,rt353,rt120,rt120,rt53,rt14,rt14,rt14,rt53,rt14,rt14,rt14,rt53,rt14,rt14,rt185,rt185,rt183,rt184],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,(207547311,1235191),rt1,(194968682,1327247),rt4,(129979095,2054702),(240661257,1048077),(118845036,2265108),rt1,rt2,rt3,rt2,rt1,rt1,rt2,rt1,rt0,rt0,rt0,(114654665,2348023),rt398,rt3,(236236269,1073080),rt326,rt327] [rt61,rt61,rt61,rt61,rt61,rt61,rt354,rt354,rt121,rt121,rt80,rt17,rt17,rt17,rt80,rt17,rt17,rt17,rt80,rt17,rt17,rt328,rt328,rt326,rt327],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt3,rt3,rt0,rt1,rt1,(202076168,1268343),rt2,(162904358,1616690),rt1,rt0,(287968326,860380),rt4,rt1,rt4,rt2,rt2,rt3,rt3,rt1,(131449042,2032553),rt465,rt1,(244019923,1029098),rt186,rt329] [rt107,rt107,rt107,rt107,rt107,rt107,rt484,rt484,rt187,rt187,rt99,rt44,rt44,rt44,rt99,rt44,rt44,rt44,rt99,rt44,rt467,rt188,rt188,rt186,rt329],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt7,rt1,rt7,rt10,rt7,rt2,rt1,rt68,rt7,rt4,rt0,rt4,rt4,rt1,rt10,rt7,rt7,rt33,rt10,rt29,rt81,rt1,rt1,rt76,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt28,rt28,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt77,rt77,rt76,rt55],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt2,rt1,rt1,rt1,rt2,rt69,rt1,rt68,rt1,rt1,rt3,rt3,rt4,rt1,rt0,rt2,rt9,rt1,rt0,rt29,rt81,rt1,rt409,rt76,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt28,rt28,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt77,rt77,rt76,rt55],
quote90 11937 133370372590 4294785507 190432024 1364844 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt1,rt0,rt0,(178123126,1466855),rt4,rt9,rt1,rt3,rt2,rt3,rt1,rt0,rt3,rt0,rt3,(137250078,1945141),(66831490,4131663),rt3,(246708517,1013906),rt485,rt486] [rt62,rt62,rt62,rt62,rt62,rt62,rt356,rt356,rt357,rt357,rt145,rt41,rt41,rt41,rt145,rt41,rt41,rt41,rt145,rt41,rt41,rt487,rt487,rt485,rt486],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt0,rt4,rt2,rt0,rt2,rt69,rt1,rt68,rt0,rt10,rt4,rt7,rt0,rt0,rt0,rt4,rt2,rt0,rt1,rt29,rt81,rt1,rt1,rt76,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt28,rt28,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt77,rt77,rt76,rt55],
quote90 11937 134799598261 4028320364 159110168 1660045 0 0 0 0 0 0 [rt0,rt1,rt2,rt4,rt0,(189646486,1371355),rt1,(155308442,1703487),rt2,rt0,rt0,rt0,rt3,rt1,rt0,rt0,rt0,rt3,rt2,(128553657,2078585),(67717369,4076489),rt3,rt1,rt488,rt489] [rt63,rt63,rt63,rt63,rt63,rt63,rt358,rt358,rt359,rt359,rt146,rt42,rt42,rt42,rt146,rt42,rt42,rt42,rt146,rt42,rt42,rt490,rt490,rt488,rt489],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt2,rt4,rt7,rt332,rt4,rt448,rt4,rt0,rt0,rt33,rt0,rt4,rt1,rt10,rt0,rt2,rt2,rt456,rt81,rt1,rt4,rt491,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt28,rt28,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt492,rt492,rt491,rt55],
quote90 11937 138584904595 3808171182 175152444 1491475 0 0 0 0 0 0 [rt7,rt7,rt25,rt7,rt1,rt4,rt2,rt4,rt2,rt1,rt4,rt1,rt10,rt4,rt10,rt1,rt10,rt4,rt4,(133007748,2009066),(71088634,3875935),rt1,rt0,rt493,rt494] [rt36,rt36,rt36,rt36,rt36,rt36,rt161,rt161,rt2,rt2,rt147,rt45,rt45,rt45,rt147,rt45,rt45,rt45,rt147,rt45,(116575761,2308705),(143404845,1852399),(141906511,1874976),rt493,rt494],
quote90 11212 147637230599 245433094 208634130 1229050 0 0 0 0 0 0 [rt0,rt1,rt2,rt2,rt3,rt1,rt2,rt449,rt1,rt1,rt0,rt1,rt3,rt2,rt0,rt4,rt2,rt4,rt0,(142303840,1868989),(88177025,3097715),rt3,(249050772,1000671),rt495,rt496] [rt37,rt37,rt37,rt37,rt37,rt37,rt162,rt162,rt360,rt360,rt148,rt46,rt46,rt46,rt148,rt46,rt46,rt46,rt148,rt46,(144598413,1834414),rt497,rt497,rt495,rt496],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt0,rt2,rt25,rt7,rt4,rt1,rt68,rt4,rt2,rt2,rt4,rt2,rt1,rt2,rt4,rt2,rt0,rt4,rt29,rt81,rt2,rt409,rt76,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt28,rt28,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt77,rt77,rt76,rt55],
quote90 11937 133266560432 4749199472 152613095 1734286 0 0 0 0 0 0 [rt4,rt1,rt0,rt0,rt0,(181902499,1435533),rt1,(150576005,1757563),rt9,rt3,rt3,rt0,rt0,rt3,rt9,rt1,rt4,rt0,rt1,(126749764,2113241),(68906684,4002415),rt3,(241841959,1041405),rt498,rt499] [rt64,rt64,rt64,rt64,rt64,rt64,rt361,rt361,rt362,rt362,rt149,rt47,rt47,rt47,rt149,rt47,rt47,rt47,rt149,rt47,(112997657,2387556),rt500,rt500,rt498,rt499],
quote90 11937 133028667512 1739271385 151604895 1745806 0 0 0 0 0 0 [rt3,rt3,rt4,rt1,(245060038,1023221),(180700807,1445492),rt1,rt450,rt1,rt1,rt1,rt0,rt2,rt4,rt0,rt0,rt2,rt0,rt0,(126469840,2118619),(70715509,3896316),rt9,(241712223,1042138),rt501,rt502] [rt38,rt38,rt38,rt38,rt38,rt38,rt164,rt164,rt363,rt363,rt150,rt48,rt48,rt48,rt150,rt48,rt48,rt48,rt150,rt48,(115963885,2320461),rt503,rt503,rt501,rt502],
quote90 11937 132290987815 405683747 148478580 1781530 0 0 0 0 0 0 [rt1,rt3,rt9,rt3,rt1,rt259,rt0,rt66,rt2,rt1,rt3,rt2,rt4,rt2,rt0,rt1,rt0,rt0,rt0,rt364,rt365,rt1,rt504,rt217,rt218] [rt13,rt13,rt13,rt13,rt13,rt13,rt24,rt24,rt106,rt106,rt65,rt49,rt49,rt49,rt65,rt49,rt49,rt49,rt65,rt49,rt366,rt219,rt219,rt217,rt218],
quote90 11937 129160224163 3679383162 148478580 1781530 0 0 0 0 0 0 [rt3,rt3,rt0,rt0,rt1,rt259,rt2,rt66,rt2,rt2,(275158708,905418),rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt364,rt365,rt1,rt504,rt217,rt218] [rt13,rt13,rt13,rt13,rt13,rt13,rt24,rt24,rt106,rt106,rt65,rt6,rt6,rt6,rt65,rt6,rt6,rt6,rt65,rt6,rt366,rt219,rt219,rt217,rt218]]
private theorem success : checkAll p_9_8_8_0_0_r134 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29585717293878400,48056713004815728,43412708964619240,55641379989755160,38245381006281640,51966067144855904,50173063674920080,57651425127692936⟩,⟨29585715813290952,44658531610114704,38988070149394720,50597033759160208,35384597763560976,47861625455232184,43922088179064560,52935263683677472⟩,⟨21501915607819204,32382276629891160,35669590596387068,42998202635663664,30111102071198648,39984864051617536,39092576487658768,45452579819161008⟩,⟨15897088236827604,31256062234777296,35669589008821004,42239625415961952,28460753151520548,38962841487130920,39092574900092704,44794262097281552⟩,⟨12962930259412482,29150465910687852,33872087249253040,40303765736876984,25709593867880892,36777510504284264,37691966745368144,43158908864640360⟩,⟨12477566830341326,28663844058100360,29690251188638148,38073101108992384,24261104704271800,35910796228728808,34658528834657352,41449724141180320⟩,⟨10309854029685920,25651597954219764,29690249501582596,36513062329135488,23354677026913904,33120402262203876,34276351944061864,39903364927211688⟩,⟨10309853864682160,25651597789216004,27267699902591756,35155379117267260,22267608278807812,32498001738201440,32440855538429368,38730484819764064⟩,⟨4648714074230837,23378897777492620,24845148517834392,33600392839152116,17376185389834680,30801219320713124,29759284328150192,36945704222872608⟩,⟨4648713915277345,21268454384368784,24845148358880900,32613886277796624,17376185230881188,29288539282224032,29759284169196700,36135966610992640⟩,⟨4648713728280329,21268454197371768,24845148171883884,32613886090799608,17376185043884172,29288539095227016,29759283982199684,36135966423995624⟩,⟨3566373991227187,19210770360049152,24845146487877352,31652040664451140,17261099923360470,27813674528673272,29759282298193152,35346470723385784⟩,⟨3566371194515711,19210767563337676,21298681608390852,29578492817006004,16246672983528010,27176419571322972,27203836698469908,33756741962576576⟩,⟨3566370597360735,10487585023943916,14205756845685818,20835395177025504,11174551670768114,18743188842991088,19374885107477232,24969117858173668⟩,⟨4961914176,5395651442024911,7099484811412283,12495131291523018,7510927995471283,12955912149362754,14610407844969392,20055391998860860⟩]
private theorem credit : claim92 p_9_8_8_0_0_r134 mn introIndices startCap (flat92 58847473296722824) qs92 = true := by decide +kernel
private theorem amount : price p_9_8_8_0_0_r134 lg 58847473296722824 ≤ 107311995869244462 := by decide +kernel
theorem cert : Cert p_9_8_8_0_0_r134 vx1 107311995869244462 := approve _ lg mn tickets _ success 58847473296722824 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_9_8_8_0_0_r134 107311995869244462 ≤ 111240427228867475 := by decide +kernel
end p_9_8_8_0_0_r134_v
namespace pk2_5_5_5_0_r134_v
private def lg : Ledger := ⟨vx1,![405211970651,72710841571,2561760545,719101610],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3615062394676,157012148813,54546942262,0],
vx0,
![227351209071,0,3430456220,0],
![0,97891109524,0,1027289566],
vx0,
vx0,
![0,0,0,1286591781],
vx0,
vx0,
vx0,
![0,0,149638407864,0],
![0,37737715530,0,0],
vx0,
![26876882703800,801806698999,0,0],
![0,344511242215,0,0],
![15274774915260,0,0,0],
![19602578075741,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1447284491452,119669479124,21837794996,636362049]
  | some i => match i.val with
    | 1 => ![339162323400,51041149012,8669967027,546762934]
    | 3 => ![693339321802,59411799342,14014070169,259534836]
    | 4 => ![594651716801,55292408863,12524991364,305435323]
    | 5 => vx14
    | 7 => ![1294739629452,116673356402,19536075438,714398328]
    | 9 => ![1389164622483,118408418862,20960835698,664290286]
    | 10 => vx14
    | 12 => ![1413776687452,118873306138,21332201082,651420038]
    | 13 => vx14
    | 15 => ![1501513968452,121000198994,22833490736,632554404]
    | 16 => ![1956567867453,135393372024,29522269548,600608059]
    | 17 => vx14
    | 18 => ![1383724224123,118305673819,20878747706,667135400]
    | 23 => ![1451085813452,119762771260,21895153202,636094434]
    | 24 => ![1447216733452,119667826368,21836772188,636391038]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt0,rt0,rt2,(153859238,1720046),(113451731,2376723),rt4,(69331600,3975951),rt0,rt3,rt0,rt0,rt3,rt2,rt1,rt1,rt2,rt4,rt3,(237805261,1064215),(87440671,3123235),rt3,rt1,rt505,(135114100,1977326)] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt1,rt1,(306235003,796155),rt220,rt220,rt220,rt1,rt220,rt220,rt220,(306235003,796155),rt220,rt220,rt506,rt506,rt505,(135114100,1977326)],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt2,rt3,rt0,rt3,rt1,(167432572,1564947),rt1,(102319891,2650633),rt0,rt2,rt0,rt1,rt2,rt1,rt1,rt1,rt2,rt1,rt0,rt3,(94192556,2889234),rt3,(244483694,1026477),(140194165,1900778),(135835438,1966457)] [rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt1,rt3,rt0,rt221,rt221,rt221,rt3,rt221,rt221,rt221,rt3,rt221,rt221,(141412655,1882418),(141412655,1882418),(140194165,1900778),(135835438,1966457)],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt3,(243334655,1032970),rt3,rt1,(206667791,1240161),(152391372,1736819),(188584353,1380157),(93128046,2926127),rt2,rt2,rt2,rt1,rt1,rt9,rt2,rt1,rt4,rt1,rt1,rt3,(92311214,2954436),rt3,(242859835,1035653),(139900373,1905205),(135634445,1969486)] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt1,rt3,rt3,rt222,rt222,rt222,rt3,rt222,rt222,rt222,rt1,rt222,rt222,(140974042,1889027),(140974042,1889027),(139900373,1905205),(135634445,1969486)],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt25,rt2,rt0,rt4,rt2,rt4,rt2,rt116,rt7,rt0,rt2,rt2,rt7,rt1,rt7,rt4,rt7,rt2,rt4,rt4,rt410,rt2,rt1,rt223,rt135] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt1,rt1,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt2,rt19,rt19,rt136,rt136,rt223,rt135],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt3,rt268,(244200896,1028075),rt116,rt0,rt0,rt2,rt3,rt4,rt0,rt1,rt1,rt0,rt1,rt2,(266339331,936426),rt410,rt1,rt1,rt223,rt135] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt1,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt136,rt136,rt223,rt135],
quote90 11937 118407637067 4840429991 169410302 1542348 0 0 0 0 0 0 [rt2,rt1,rt0,rt1,rt3,rt1,rt3,(129387823,2063612),rt0,rt0,rt2,rt0,rt1,rt2,rt3,rt0,rt0,rt4,rt3,rt3,(99732691,2725678),rt3,rt1,(141059318,1887742),(136427318,1957538)] [rt224,rt224,rt224,rt224,rt224,rt224,rt224,rt224,rt3,rt1,rt3,rt225,rt225,rt225,rt3,rt225,rt225,rt225,rt2,rt225,rt225,(142704269,1862955),(142704269,1862955),(141059318,1887742),(136427318,1957538)],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt4,rt1,rt10,rt1,rt0,rt268,rt1,rt116,rt0,rt7,rt4,rt10,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt410,rt2,(247711878,1008236),rt223,rt135] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt7,rt7,rt2,rt19,rt19,rt19,rt7,rt19,rt19,rt19,rt4,rt19,rt19,rt136,rt136,rt223,rt135],
quote90 11937 118872510904 4633610532 172411763 1514188 0 0 0 0 0 0 [rt1,rt1,rt1,(323215113,736454),rt4,(215476716,1190385),rt1,(131680201,2029069),rt0,rt2,rt3,rt2,rt3,rt0,rt1,rt0,rt4,rt3,rt4,rt0,(100201884,2712069),rt1,rt1,(141132587,1886638),(136477445,1956783)] [rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt1,rt2,rt0,rt227,rt227,rt227,rt1,rt227,rt227,rt227,rt1,rt227,rt227,(142813656,1861307),(142813656,1861307),(141132587,1886638),(136477445,1956783)],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt1,rt4,rt1,rt0,rt0,rt0,rt1,rt116,rt33,rt0,rt10,rt10,rt2,rt4,rt2,rt7,rt7,rt0,rt0,rt2,rt410,rt0,rt0,rt505,rt135] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt2,rt4,rt19,rt19,rt19,rt1,rt19,rt19,rt19,rt0,rt19,rt19,rt136,rt136,rt505,rt135],
quote90 11937 120999417244 4485852743 183111436 1425514 0 0 0 0 0 0 [rt4,rt0,rt4,rt0,rt1,rt0,rt4,(140947422,1889428),rt0,rt2,rt2,rt0,rt10,rt2,rt7,rt4,rt4,rt7,rt4,rt7,(101874473,2663553),rt3,rt3,(141393780,1882702),(136656136,1954091)] [rt228,rt228,rt228,rt228,rt228,rt228,rt228,rt228,rt0,rt1,rt0,rt229,rt229,rt229,rt0,rt229,rt229,rt229,rt0,rt229,rt229,(143203599,1855431),(143203599,1855431),(141393780,1882702),(136656136,1954091)],
quote90 11937 135392576966 974743156 238605832 1059691 0 0 0 0 0 0 [rt3,rt1,rt2,rt3,rt3,rt1,rt3,(182236180,1432768),rt2,rt1,rt0,rt3,rt0,rt1,rt1,rt0,rt1,rt1,rt0,rt3,(110549439,2445966),rt1,rt3,(142748470,1862289),(137582926,1940125)] [rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt0,rt3,rt9,rt231,rt231,rt231,rt1,rt231,rt231,rt231,rt1,rt231,rt231,(145226062,1824956),(145226062,1824956),(142748470,1862289),(137582926,1940125)],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt4,rt268,rt0,rt116,rt7,rt0,rt7,rt0,rt2,rt0,rt1,rt7,rt0,rt0,rt1,rt1,rt410,rt1,(247711878,1008236),rt223,rt135] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt0,rt2,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt2,rt19,rt19,rt136,rt136,rt223,rt135],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt3,(210896380,1216266),rt3,(128881107,2072294),rt1,rt3,rt2,rt0,rt1,rt7,rt3,rt2,rt0,rt0,rt3,(267504333,932330),(99628979,2728687),rt1,(249176079,999963),(141043122,1887986),(136416238,1957705)] [rt232,rt232,rt232,rt232,rt232,rt232,rt232,rt232,rt1,rt3,rt3,rt233,rt233,rt233,rt3,rt233,rt233,rt233,rt3,rt233,rt233,(142680090,1863320),(142680090,1863320),(141043122,1887986),(136416238,1957705)],
quote90 11937 119761977863 2470490331 176961676 1476481 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,rt3,rt1,rt1,(135155215,1976707),rt0,rt0,rt0,rt1,rt0,rt3,rt2,rt1,rt0,rt1,rt0,rt3,(100913133,2691438),rt3,(250284482,993699),(141243656,1884964),(136553431,1955638)] [rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt1,rt3,rt1,rt235,rt235,rt235,rt3,rt235,rt235,rt235,rt3,rt235,rt235,(142979475,1858809),(142979475,1858809),(141243656,1884964),(136553431,1955638)],
quote90 11937 119667033402 1228149328 176489826 1480391 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt1,rt1,rt3,(134794838,1982137),rt1,rt3,rt0,rt3,rt2,rt1,rt0,rt2,rt2,rt0,rt0,rt3,(100839373,2693577),rt1,(250220817,994059),(141232138,1885138),(136545551,1955757)] [rt236,rt236,rt236,rt236,rt236,rt236,rt236,rt236,rt3,rt3,rt3,rt237,rt237,rt237,rt3,rt237,rt237,rt237,rt1,rt237,rt237,(142962279,1859068),(142962279,1859068),(141232138,1885138),(136545551,1955757)],
quote90 11937 119668696892 2409114080 176498093 1480323 0 0 0 0 0 0 [rt0,rt3,rt2,rt3,rt1,(220583726,1161527),rt1,(134801152,1982042),rt1,rt1,rt2,rt3,rt2,rt1,rt2,rt1,rt0,rt0,rt0,rt3,(100840665,2693540),rt1,(250221932,994053),(141232340,1885135),(136545689,1955755)] [rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt3,rt1,rt1,rt239,rt239,rt239,rt3,rt239,rt239,rt239,rt3,rt239,rt239,(142962580,1859063),(142962580,1859063),(141232340,1885135),(136545689,1955755)]]
private theorem success : checkAll pk2_5_5_5_0_r134 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19888150690954364,38359146401891688,33715142361695200,45943813386831128,28547814403357600,42268500541931856,40475497071996040,47953858524768888⟩,⟨19888149975594144,34960965772417900,29290504311697916,40899467921463392,25687031925864164,38164059617535376,34224522341367744,43237697845980672⟩,⟨18197885598744852,26683668629909752,25972025842530016,33300637881806628,23552887247746768,31316866122893828,29395011733801724,35755015065303968⟩,⟨10911798109793158,25805308124264536,25972018317303624,32542054724444584,21753833853426504,30513218679011860,29395004208575332,35096691405764192⟩,⟨8445473507958864,23910822272258268,24602899327832348,30997645430359108,19583956803814740,28838984697001780,28270778793277220,33621245551572496⟩,⟨8445472972351228,23910821736650632,21371413628250016,29580280263131304,18318219530041664,28278965704036924,25946822924376280,32314280051650780⟩,⟨5990087723737635,21032733243681764,21371405734915344,28052613332363572,17437789359609722,26010465339817388,25594860469801128,30892628982196716⟩,⟨5990086964354771,21032732484298900,19448740224135268,27175127561895484,16483813463904182,25595653572423224,24148018688518576,30023421917048020⟩,⟨1023078286434819,20388752281443920,17526066637357334,26104320942359072,12314763151976400,24484636369755264,21977097231640212,28679039996039172⟩,⟨1023077559145255,18206703780068824,17526065910067770,25137756349717196,12314762424686836,23113382322152588,21977096504350648,27923890788253948⟩,⟨1023077389499707,18206703610423276,17526065740422222,25137756180071648,12314762255041288,23113382152507040,21977096334705100,27923890618608400⟩,⟨762987856463894,16079198883269626,17307905557638424,24195348263932896,12314754107621032,21776402017781504,21977088187284844,27187612702704880⟩,⟨762985938667454,16079196965473186,14550417356312896,22842654782692580,11459065800849988,21354385052984184,19935861708070492,26030698814848716⟩,⟨1839570944,9219234863955390,6329958198142187,15591958260099244,7180633633895170,14305195886817120,13541263700729456,18862238491556640⟩,⟨1673100952,5413504043051996,4219972578815114,9633474948766158,5152733912319164,10627731512843776,9372704818033326,14847702418557936⟩]
private theorem credit : claim92 pk2_5_5_5_0_r134 mn introIndices startCap (flat92 49149915221044432) qs92 = true := by decide +kernel
private theorem amount : price pk2_5_5_5_0_r134 lg 49149915221044432 ≤ 100368476554788341 := by decide +kernel
theorem cert : Cert pk2_5_5_5_0_r134 vx1 100368476554788341 := approve _ lg mn tickets _ success 49149915221044432 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_5_5_5_0_r134 100368476554788341 ≤ 103975153022093040 := by decide +kernel
end pk2_5_5_5_0_r134_v
namespace p_9_9_8_0_0_r134_v
private def lg : Ledger := ⟨vx1,vx18,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![368754727384,0,2978543098,0],
![0,101757685186,26496805037,0],
vx0,
vx4,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,945609902387,10663300127,1681582888],
![29019593500128,0,157237195951,0],
![30997537602365,0,0,0],
![0,356288124361,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2384750847426,129161020024,17520481372,491900164]
  | some i => match i.val with
    | 1 => ![339162332019,51041107484,8669967025,546762981]
    | 3 => ![805804793802,56824507411,12098327938,292190407]
    | 4 => ![1471964133802,52578385776,19235937749,354778694]
    | 5 => vx2
    | 7 => vx2
    | 9 => ![2231223140815,133371209576,22470987150,527238234]
    | 10 => vx2
    | 12 => ![2277692824815,134800393097,18775008847,515406040]
    | 13 => ![2094334825860,131217734240,16578821722,562667710]
    | 15 => ![2454535923775,138585701776,20667997057,479804202]
    | 16 => ![3350924524775,147638019883,24618836427,384940239]
    | 17 => vx2
    | 18 => ![2340079667426,133267362199,18008353558,501419690]
    | 23 => ![2434963453426,133029469383,17889386507,486341284]
    | 24 => ![2384750847426,132291789886,17520481372,491900164]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,(152251172,1738421),rt0,(143023825,1858140),(129309216,2064796),(95349190,2852828),rt0,(97682316,2785152),rt1,rt3,(233504559,1088516),rt1,rt0,rt3,rt3,rt2,rt1,rt2,rt0,(106587934,2540480),rt325,rt3,(232497599,1094206),rt183,rt184] [rt60,rt60,rt60,rt60,rt60,rt60,rt353,rt353,rt120,rt120,rt53,rt14,rt14,rt14,rt53,rt14,rt14,rt14,rt53,rt14,rt14,rt185,rt185,rt183,rt184],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,rt1,rt1,(194968682,1327247),rt0,(129979095,2054702),rt1,(118845036,2265108),rt3,rt2,rt0,rt0,rt1,rt2,rt2,rt3,rt0,rt1,rt1,(114654665,2348023),rt398,rt1,(236236269,1073080),rt326,rt327] [rt61,rt61,rt61,rt61,rt61,rt61,rt354,rt354,rt121,rt121,rt80,rt17,rt17,rt17,rt80,rt17,rt17,rt17,rt80,rt17,rt17,rt328,rt328,rt326,rt327],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt3,rt3,rt2,rt0,rt0,rt0,rt4,(162904358,1616690),rt2,rt0,rt3,rt1,rt1,rt0,rt2,rt2,rt0,rt3,rt0,(131449042,2032553),rt465,rt1,rt1,rt186,rt329] [rt107,rt107,rt107,rt107,rt107,rt107,rt484,rt484,rt187,rt187,rt99,rt44,rt44,rt44,rt99,rt44,rt44,rt44,rt99,rt44,rt467,rt188,rt188,rt186,rt329],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt4,rt0,rt7,rt7,rt25,rt69,rt0,rt68,rt4,rt1,rt0,rt0,rt2,rt0,rt4,rt4,rt2,rt7,rt4,rt29,rt81,rt3,rt409,rt76,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt28,rt28,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt77,rt77,rt76,rt55],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt2,rt69,rt0,rt68,rt0,rt0,(267088300,933793),rt3,rt1,rt3,rt0,rt4,rt3,rt0,rt0,rt29,rt81,rt3,rt409,rt76,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt28,rt28,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt77,rt77,rt76,rt55],
quote90 11937 133370372590 4294785507 190432024 1364844 0 0 0 0 0 0 [rt0,rt3,rt2,rt0,rt2,rt4,rt0,(178123126,1466855),rt1,rt3,rt3,rt1,rt0,rt3,rt9,rt1,rt3,rt0,rt1,(137250078,1945141),(66831490,4131663),rt3,rt1,rt485,rt486] [rt62,rt62,rt62,rt62,rt62,rt62,rt356,rt356,rt357,rt357,rt145,rt41,rt41,rt41,rt145,rt41,rt41,rt41,rt145,rt41,rt41,rt487,rt487,rt485,rt486],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt4,rt2,rt3,rt2,rt0,rt69,rt0,rt68,rt1,rt7,rt0,rt10,rt2,rt1,rt1,rt1,rt0,rt0,rt0,rt29,rt81,rt4,rt1,rt76,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt28,rt28,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt77,rt77,rt76,rt55],
quote90 11937 134799598261 4028320364 159110168 1660045 0 0 0 0 0 0 [rt1,rt3,rt0,rt2,rt2,(189646486,1371355),rt2,(155308442,1703487),rt1,rt0,rt2,rt4,rt1,rt0,rt0,rt0,rt2,rt3,rt0,(128553657,2078585),(67717369,4076489),rt3,rt1,rt488,rt489] [rt63,rt63,rt63,rt63,rt63,rt63,rt358,rt358,rt359,rt359,rt146,rt42,rt42,rt42,rt146,rt42,rt42,rt42,rt146,rt42,rt42,rt490,rt490,rt488,rt489],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt7,rt7,rt7,rt332,rt4,rt448,rt4,rt0,rt2,rt7,rt0,rt2,rt2,rt4,rt1,rt0,rt0,rt456,rt81,rt1,rt4,rt491,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt28,rt28,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt492,rt492,rt491,rt55],
quote90 11937 138584904595 3808171182 175152444 1491475 0 0 0 0 0 0 [rt0,rt2,rt10,rt4,rt0,rt1,rt0,rt2,rt0,rt4,rt0,rt1,rt4,rt4,rt7,rt4,rt10,rt2,rt2,(133007748,2009066),(71088634,3875935),rt3,(244742333,1025016),rt493,rt494] [rt36,rt36,rt36,rt36,rt36,rt36,rt161,rt161,rt2,(153913878,1719422),rt147,rt45,rt45,rt45,rt147,rt45,rt45,rt45,rt147,rt45,(116575761,2308705),(143404845,1852399),(143404845,1852399),rt493,rt494],
quote90 11212 147637230599 245433094 208634130 1229050 0 0 0 0 0 0 [rt3,rt3,rt2,rt0,rt1,rt1,rt0,rt449,rt1,rt2,rt2,rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt4,(142303840,1868989),(88177025,3097715),rt3,(249050772,1000671),rt495,rt496] [rt37,rt37,rt37,rt37,rt37,rt37,rt162,rt162,rt360,rt360,rt148,rt46,rt46,rt46,rt148,rt46,rt46,rt46,rt148,rt46,(144598413,1834414),rt497,rt497,rt495,rt496],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt10,rt69,rt0,rt68,rt4,rt1,rt2,rt0,rt2,rt2,rt0,rt4,rt1,rt0,rt0,rt29,rt81,rt0,rt409,rt76,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt28,rt28,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt6,rt15,rt6,rt6,rt77,rt77,rt76,rt55],
quote90 11937 133266560432 4749199472 152613095 1734286 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt1,(181902499,1435533),rt1,(150576005,1757563),rt3,rt3,rt3,rt0,rt4,rt3,rt3,rt3,rt0,rt0,rt4,(126749764,2113241),(68906684,4002415),rt3,rt1,rt498,rt499] [rt64,rt64,rt64,rt64,rt64,rt64,rt361,rt361,rt362,rt362,rt149,rt47,rt47,rt47,rt149,rt47,rt47,rt47,rt149,rt47,(112997657,2387556),rt500,rt500,rt498,rt499],
quote90 11937 133028667512 1739271385 151604895 1745806 0 0 0 0 0 0 [rt9,rt3,rt0,rt2,rt1,(180700807,1445492),rt2,rt450,rt0,rt2,rt1,rt0,rt4,rt2,rt0,rt4,rt0,rt1,rt1,(126469840,2118619),(70715509,3896316),rt9,(241712223,1042138),rt501,rt502] [rt38,rt38,rt38,rt38,rt38,rt38,rt164,rt164,rt363,rt363,rt150,rt48,rt48,rt48,rt150,rt48,rt48,rt48,rt150,rt48,(115963885,2320461),rt503,rt503,rt501,rt502],
quote90 11937 132290987815 405683747 148478580 1781530 0 0 0 0 0 0 [rt3,rt3,rt1,rt1,(240006543,1051776),rt259,rt1,rt66,rt0,rt0,rt3,rt1,rt0,rt2,rt1,rt0,rt1,rt0,rt2,rt364,rt365,rt1,rt504,rt217,rt218] [rt13,rt13,rt13,rt13,rt13,rt13,rt24,rt24,rt106,rt106,rt65,rt49,rt49,rt49,rt65,rt49,rt49,rt49,rt65,rt49,rt366,rt219,rt219,rt217,rt218],
quote90 11937 129160224163 2989995591 148478580 1781530 0 0 0 0 0 0 [rt1,(282588347,879295),rt2,rt0,rt0,rt0,rt0,rt66,rt0,rt1,rt3,rt4,rt3,rt1,rt1,rt1,rt2,rt1,rt0,rt364,rt365,rt3,rt504,rt217,rt218] [rt13,rt13,rt13,rt13,rt13,rt13,rt24,rt24,rt106,rt106,rt65,rt6,rt6,rt6,rt65,rt6,rt6,rt6,rt65,rt6,rt366,rt219,rt219,rt217,rt218]]
private theorem success : checkAll p_9_9_8_0_0_r134 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28148540777791316,46619536488728648,41975532448532160,54204203473668080,36808204490194560,50528890628768824,48735887158833008,56214248611605856⟩,⟨28148539297203868,43221355094027624,37550893633307640,49159857243073128,33947421247473900,46424448939145112,42484911662977480,51498087167590408⟩,⟨20064739144258212,30945100166330116,34232414132826024,41561026172102808,28673925607637464,38547687588056512,37655400024097736,44015403355599968⟩,⟨14459911761837396,29818885759787088,34232412533830792,40802448940971912,27023576676530344,37525665012140712,37655398425102504,43357085622291344⟩,⟨11525753784422274,27713289435697644,32434910774262828,38866589261886904,24272417392890684,35340334029294056,36254790270377936,41721732389650168⟩,⟨11040390470173048,27226667697932184,28253074828469888,36635924748824224,22823928344103536,34473619868560540,33221352474489088,40012547781012080⟩,⟨8872677669517687,24214421594051512,28253073141414344,35075885968967308,21917500666745672,31683225902035624,32839175583893604,38466188567043448⟩,⟨8872677504513927,24214421429047752,25830523542423500,33718202757099072,20830431918639580,31060825378033188,31003679178261120,37293308459595824⟩,⟨3211537714062602,21941721417324368,23407972157666148,32163216478983924,15939009029666444,29364042960544880,28322107967981948,35508527862704372⟩,⟨3211537555109110,19831278024200536,23407971998712656,31176709917628428,15939008870712952,27851362922055788,28322107809028456,34698790250824404⟩,⟨3211537368112094,19831277837203520,23407971811715640,31176709730631412,15939008683715936,27851362735058772,28322107622031440,34698790063827388⟩,⟨2129197618745819,17773593987567774,23407970115395976,30214864291969804,15823923550879102,26376498156191900,28322105925711776,33909294350904416⟩,⟨2129194914438695,17773591283260650,19861505328313828,28141316536929016,14809496703450994,25739243291245952,25766660418392880,32319565682499560⟩,⟨2181967820,9849440190455120,12372090559505346,19398218896948484,9737375390691082,17306012562914046,17937708827400192,23531941578096648⟩,⟨1992756748,5219603411319352,6377213498707356,11596814917269960,6972065120489880,12241004212833218,13349276626440486,18618215718783828⟩]
private theorem credit : claim92 p_9_9_8_0_0_r134 mn introIndices startCap (flat92 57410296461741776) qs92 = true := by decide +kernel
private theorem amount : price p_9_9_8_0_0_r134 lg 57410296461741776 ≤ 105874819034252700 := by decide +kernel
theorem cert : Cert p_9_9_8_0_0_r134 vx1 105874819034252700 := approve _ lg mn tickets _ success 57410296461741776 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_9_9_8_0_0_r134 105874819034252700 ≤ 109654250345125769 := by decide +kernel
end p_9_9_8_0_0_r134_v
namespace pk2_8_8_8_0_r134_v
private def lg : Ledger := ⟨vx1,![1382448424409,149318783889,3837587259,586396785],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![837718457296,9230906438,30156444930,0],
vx0,
![0,91823893723,0,0],
![0,0,0,759154000],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,951804860837,18795207653,1587517776],
![29075975769707,0,151741181048,0],
vx0,
![30941155332786,200405003319,0,0],
![0,185694250765,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3917376554920,167224166014,28459819874,481160559]
  | some i => match i.val with
    | 1 => ![339162335075,51041087759,8669967047,546762869]
    | 3 => ![807376620075,56765299641,12071549811,298137281]
    | 4 => ![1486498354443,51596681600,19235937874,385046874]
    | 5 => vx6
    | 7 => vx6
    | 9 => ![3230147853211,175760661471,26897674434,589101442]
    | 10 => vx6
    | 12 => ![3207196058211,182168415429,29681582600,593938294]
    | 13 => vx6
    | 15 => ![3507291940432,177735398878,27755618510,540947396]
    | 16 => ![4571172945211,192896305183,34241282066,412122040]
    | 17 => vx6
    | 18 => ![3348116986211,170497070251,24324140586,568537250]
    | 23 => ![3917376554920,179356279195,28459819879,481160452]
    | 24 => ![3916531974211,179342164237,28453682398,481278424]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(250151034,994454),rt0,rt1,rt4,(171336316,1523101),(126338870,2121135),(156344382,1691649),(77207073,3559234),rt4,rt0,rt0,rt2,rt1,rt1,rt4,rt1,rt4,rt3,rt1,(100385834,2706733),rt325,rt1,(232497599,1094206),rt183,rt184] [rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt53,rt53,rt53,rt14,rt14,rt14,rt53,rt14,rt14,rt14,rt53,rt14,rt14,rt185,rt185,rt183,rt184],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt1,rt1,rt0,(241047473,1045894),rt1,(160698289,1641898),(198864163,1294962),(98204496,2770006),rt1,rt0,(237451415,1066214),rt2,rt2,rt0,rt2,rt9,rt0,rt0,rt1,(108389557,2497497),(57715865,4804513),rt9,(236207068,1073245),(138403599,1927759),(128400558,2081526)] [rt240,rt240,rt240,rt240,rt240,rt240,rt240,rt240,rt411,rt411,rt411,rt276,rt276,rt276,rt411,rt276,rt276,rt276,rt411,rt276,(94646225,2873512),(138403670,1927758),(138403670,1927758),(138403599,1927759),(128400558,2081526)],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt3,rt1,rt3,rt9,rt3,(233065848,1090995),rt1,(142429115,1867102),rt1,rt0,rt1,rt0,rt1,rt1,rt1,rt0,rt2,rt0,rt0,(125246942,2142114),(70662368,3899219),rt1,(244019923,1029098),rt186,(129783698,2057647)] [rt241,rt241,rt241,rt241,rt241,rt241,rt241,rt241,rt216,rt216,rt216,rt277,rt277,rt277,rt216,rt277,rt277,rt277,rt216,rt277,(115876741,2322135),rt188,rt188,rt186,(129783698,2057647)],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt4,rt1,rt1,rt1,rt2,rt0,rt2,rt412,rt25,rt2,rt1,rt2,rt2,rt0,rt2,rt25,rt7,rt2,rt7,rt29,rt413,rt9,rt507,rt137,rt138] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt34,rt34,rt34,rt6,rt6,rt6,rt34,rt6,rt6,rt6,rt34,rt6,rt414,rt139,rt139,rt137,rt138],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt1,rt3,rt0,rt9,rt3,(218774610,1171750),rt3,rt412,rt1,rt0,rt3,rt1,rt2,rt3,rt0,rt0,rt3,rt4,rt1,rt29,rt413,rt9,rt507,rt137,rt138] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt34,rt34,rt34,rt6,rt6,rt6,rt34,rt6,rt6,rt6,rt34,rt6,rt414,rt139,rt139,rt137,rt138],
quote90 11937 175759869970 2748972219 227946321 1119924 0 0 0 0 0 0 [rt3,rt3,rt2,rt3,rt1,rt3,rt3,(166034974,1580917),rt4,rt1,rt1,rt3,rt0,rt9,rt1,rt0,rt3,rt4,rt9,(134244940,1990423),(77548159,3543044),rt9,rt1,(145425029,1821958),(130519342,2046562)] [rt242,rt242,rt242,rt242,rt242,rt242,rt242,rt242,rt415,rt415,rt415,rt278,rt278,rt278,rt415,rt278,rt278,rt278,rt415,rt278,(127168508,2105196),(145425100,1821957),(145425100,1821957),(145425029,1821958),(130519342,2046562)],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt4,rt1,rt7,rt0,rt2,(218774610,1171750),rt4,rt412,rt1,rt4,rt1,rt2,rt1,rt4,rt1,rt0,rt1,rt0,rt2,rt29,rt413,rt0,rt507,rt137,rt138] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt34,rt34,rt34,rt6,rt6,rt6,rt34,rt6,rt6,rt6,rt34,rt6,rt414,rt139,rt139,rt137,rt138],
quote90 11937 182167633840 2228154046 250671290 991514 0 0 0 0 0 0 [rt1,rt1,rt3,rt3,rt0,rt3,rt9,(183219594,1424618),rt2,rt2,rt0,rt0,rt1,rt0,rt0,rt1,rt1,rt9,rt4,(140795312,1891720),(77110612,3563812),rt3,rt3,(147203884,1796096),(130472597,2047266)] [rt243,rt243,rt243,rt243,rt243,rt243,rt243,rt243,rt416,rt416,rt416,rt279,rt279,rt279,rt416,rt279,rt279,rt279,rt416,rt279,(126450991,2118981),(147203955,1796095),(147203955,1796095),(147203884,1796096),(130472597,2047266)],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt1,rt0,rt2,rt0,rt0,rt0,rt0,rt412,rt4,rt4,rt0,rt7,rt0,rt10,rt0,rt4,rt2,rt1,rt0,rt29,rt413,rt1,rt1,rt137,rt138] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt34,rt34,rt34,rt6,rt6,rt6,rt34,rt6,rt6,rt6,rt34,rt6,rt414,rt139,rt139,rt137,rt138],
quote90 11937 177734612932 2299481948 235217034 1078840 0 0 0 0 0 0 [rt7,rt1,rt25,rt0,rt0,rt1,rt0,(171330926,1523146),rt0,rt2,rt1,rt0,rt4,rt0,rt2,rt1,rt0,rt4,rt2,(136263632,1960005),(82831522,3308424),rt1,rt1,(145973236,1813698),(131083790,2038056)] [rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt508,rt508,rt4,rt280,rt280,rt280,rt508,rt280,rt280,rt280,rt508,rt280,(135832511,1966501),(145973307,1813697),(145973307,1813697),(145973236,1813698),(131083790,2038056)],
quote90 0 192895511821 0 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt0,rt3,rt1,rt3,rt3,(211365887,1213613),rt0,rt2,rt0,rt0,rt1,rt2,rt0,rt2,rt4,rt1,rt1,(151524017,1746730),(103112920,2627630),rt1,rt1,(150117430,1762803),(133250554,2005407)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt417,rt417,rt417,rt281,rt281,rt281,rt417,rt281,rt281,rt281,rt417,rt281,(169091264,1545993),(150117501,1762802),(150117501,1762802),(150117430,1762803),(133250554,2005407)],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt2,(218774610,1171750),rt2,rt412,rt7,rt0,rt1,rt0,rt0,rt0,rt1,rt10,rt2,rt2,rt2,rt29,rt413,rt2,rt507,rt137,rt138] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt34,rt34,rt34,rt6,rt6,rt6,rt34,rt6,rt6,rt6,rt34,rt6,rt414,rt139,rt139,rt137,rt138],
quote90 11937 170496264022 3513179525 206136713 1243161 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt3,(245698327,1019614),rt3,(150148964,1762443),rt9,rt3,rt1,rt0,rt0,rt3,rt1,rt3,rt0,rt0,rt1,(128189566,2085580),(79797072,3436299),rt3,rt1,(143780598,1846737),(130759605,2042941)] [rt245,rt245,rt245,rt245,rt245,rt245,rt245,rt245,rt418,rt418,rt418,rt282,rt282,rt282,rt418,rt282,rt282,rt282,rt418,rt282,(130856422,2041482),(143780669,1846736),(143780669,1846736),(143780598,1846737),(130759605,2042941)],
quote90 0 179355483268 0 241184840 1045118 0 0 0 0 0 0 [rt1,rt3,rt3,rt1,rt3,rt3,rt3,(175677846,1487121),rt0,rt0,rt2,rt3,rt2,rt2,rt1,rt1,rt0,rt0,rt0,(137920576,1935038),(90649210,3012037),rt3,(249893745,995907),rt509,rt510] [rt78,rt78,rt78,rt78,rt78,rt78,rt78,rt78,rt140,rt140,rt140,rt283,rt283,rt283,rt140,rt283,rt283,rt283,rt140,rt283,(148652462,1779543),rt511,rt511,rt509,rt510],
quote90 0 179341357053 0 241132829 1045412 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt3,rt3,rt1,(175639962,1487435),rt0,rt1,rt3,rt0,rt0,rt0,rt2,rt0,rt0,rt1,rt1,(137906135,1935255),(90633105,3012595),rt3,(249887052,995945),(146419283,1806977),(131917273,2025497)] [rt246,rt246,rt246,rt246,rt246,rt246,rt246,rt246,rt419,rt419,rt419,rt284,rt284,rt284,rt419,rt284,rt284,rt284,rt419,rt284,(148626053,1779845),(146419354,1806975),(146419354,1806975),(146419283,1806977),(131917273,2025497)],
quote90 11937 167223352188 3329490093 241184840 1045118 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,rt3,rt3,rt3,(175677846,1487121),rt0,rt3,rt3,rt1,rt9,rt0,rt4,rt1,rt0,rt3,rt2,(137920576,1935038),(90649210,3012037),rt9,rt1,rt509,rt510] [rt78,rt78,rt78,rt78,rt78,rt78,rt78,rt78,rt140,rt140,rt140,rt285,rt285,rt285,rt140,rt285,rt285,rt285,rt140,rt285,(148652462,1779543),rt511,rt511,rt509,rt510]]
private theorem success : checkAll pk2_8_8_8_0_r134 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨51901170325615336,70372166036552672,65728161996356176,77956833021492096,60560834038018568,74281520176592832,72488516706657024,79966878159429856⟩,⟨51901170029127160,66973985825950920,61303524365230928,72912487974996416,57700051979397176,70177079671068392,66237542394900768,75250717899513696⟩,⟨27958218676206208,49949971642813480,57985046182182984,65313658221459568,45507631247085680,60240256829360072,61408032073454688,67768035404956928⟩,⟨27958216342261584,47673629966711256,57129473803213552,64555080255379296,45507628913141056,58715298514092312,61408029739510064,67109716936698920⟩,⟨24197506693136000,44978036709352512,54477538829361016,61933735102829032,41987464780585152,55824090013077768,59402842660695280,65167096969759416⟩,⟨24197505562264144,44046314699669424,48421531271244160,58542594293261872,39965877503412248,54591582824964416,55067693830783520,62758051248200160⟩,⟨20836908340256612,40352475557405416,48421528807017456,56659075616417536,38752923351404928,50983811605554520,54556448092746096,60967821460676304⟩,⟨20836906968295660,40352474185444464,44973449876711400,54620749237080064,37259920728514944,50097865562914472,51947043107166984,59294896388513040⟩,⟨13914348626371840,36951084418948568,41525369527464056,52338739853978448,31316114913507712,47720680983370720,48335514440276728,56808525393325136⟩,⟨13914348376980776,34355395629548856,41525369278072992,51120331680473088,31316114664116648,45872278923290864,48335514190885664,55853819684435664⟩,⟨13914348271980712,34355395524548792,41525369173072928,51120331575473024,31316114559116584,45872278818290800,48335514085885600,55853819579435600⟩,⟨11904493964982948,31824596699650344,41525366674682904,49932381351071560,31062136950006336,44070084554479208,48335511587495576,54922979258034624⟩,⟨11904490525536748,31824593260204144,36588551116953384,42933036717195880,29643048845002852,43163007940601248,44799718948602568,52654919573061968⟩,⟨3249162264,23238541889322504,21420306728214840,33668844759846380,22547625316951312,32044156830899996,33928201096187208,40296159532653504⟩,⟨3053853368,7519576910786822,11942353751658992,19461927608592444,13964466205217722,21564182913722372,25906816903023340,33506533611527992⟩]
private theorem credit : claim92 pk2_8_8_8_0_r134 mn introIndices startCap (flat92 81162921070290880) qs92 = true := by decide +kernel
private theorem amount : price pk2_8_8_8_0_r134 lg 81162921070290880 ≤ 130933654914724880 := by decide +kernel
theorem cert : Cert pk2_8_8_8_0_r134 vx1 130933654914724880 := approve _ lg mn tickets _ success 81162921070290880 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_8_8_8_0_r134 130933654914724880 ≤ 135158180654278095 := by decide +kernel
end pk2_8_8_8_0_r134_v
namespace p_31_31_30_0_0_r134_v
private def lg : Ledger := ⟨vx1,![247967995399,46540120715,176260917,450245449],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![163780746368,25744240805,2484131640,257139819],
vx0,
![851853050415,11715298916,13321415137,0],
vx0,
![0,130115308925,0,0],
![0,0,0,1477821904],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,250624346941,956874325,146191221],
![7342357999136,300389413380,122466256982,1864403321],
![0,3458061840,871824799,0],
![31660244695230,604463272947,40233442186,0],
![20700024612651,112448971328,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1001759861985,91729566188,15093396914,574642746]
  | some i => match i.val with
    | 1 => ![339162332106,51041099754,8669966989,546762984]
    | 3 => ![693339279801,59411799342,14014070269,259534836]
    | 4 => ![554279421712,53828834459,11911107575,328445965]
    | 5 => ![1021234710200,91976459540,15386820511,565335691]
    | 7 => ![1082221329200,91976483585,15573434395,562667710]
    | 9 => ![1072789710200,93175347605,16316039661,540699461]
    | 10 => ![1063100678981,91976459540,15386820511,562668931]
    | 12 => ![1076077224257,93272268797,16366606161,539128201]
    | 13 => ![1152087192200,92055192713,16578822169,558855026]
    | 15 => ![1231220680200,97481742269,18550649887,470897331]
    | 16 => ![1515451891169,105689824645,22833127993,370938570]
    | 17 => ![1108724527200,93048844289,16073556991,542748046]
    | 18 => ![1166597237261,94947075029,17589686036,511980146]
    | 23 => ![1207670632511,96871096997,18209432523,480794391]
    | 24 => ![1055784907200,92673949841,15917658810,548824941]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,(142681042,1863305),rt2,(134033703,1993606),(121181161,2220226),(89355776,3056863),(141629448,1879151),(69940439,3938653),rt2,(249007780,1000914),(127070966,2107070),rt0,rt1,rt0,(203733637,1256740),rt4,rt2,rt0,(218157244,1175238),(58004129,4779067),(30554447,9195399),(163776082,1606729),(101157122,2684361),rt56,rt57] [rt30,rt30,rt30,rt30,rt30,rt30,rt420,rt420,(135666506,1969003),(135666506,1969003),rt114,rt35,rt35,rt35,rt114,rt35,rt35,rt35,rt114,rt35,rt35,rt293,rt293,rt56,rt57],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,(228876255,1114669),rt2,(215004963,1193050),(194388054,1332059),(143336616,1853427),(208430738,1230199),(102928731,2632972),rt2,rt0,(154617890,1711377),rt1,rt1,rt1,rt2,rt0,(197341264,1307584),rt2,rt1,(70578490,3903801),(37306332,7506889),(170260701,1532630),(105162380,2574491),rt457,rt458] [rt367,rt367,rt367,rt367,rt367,rt367,(73780741,3728885),(73780741,3728885),(165645928,1585362),(165645928,1585362),rt171,rt86,rt86,rt86,rt171,rt86,rt86,rt86,rt171,rt86,(61177347,4524634),rt459,rt459,rt457,rt458],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,(194957503,1327339),rt1,rt0,(165580346,1586112),(122094569,2202677),rt2,(89947480,3036356),rt4,rt0,(143777876,1846778),rt1,rt1,rt1,rt2,rt0,(183505984,1422244),rt1,rt1,(65630342,4206473),(34655351,8091655),(167714656,1561723),(103589803,2613797),rt421,rt422] [rt94,rt94,rt94,rt94,rt94,rt94,rt423,rt423,rt4,(153875161,1719864),rt295,rt82,rt82,rt82,rt295,rt82,rt82,rt82,rt295,rt82,(56830097,4882705),rt424,rt424,rt421,rt422],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt7,rt4,rt2,rt7,rt4,rt2,rt2,rt10,rt2,rt2,(160785361,1640903),rt4,rt10,rt2,rt7,rt7,rt4,rt10,rt10,rt425,(38830035,7206490),(171724090,1519888),(106066249,2552927),rt426,rt427] [rt5,rt5,rt5,rt5,rt5,rt5,rt152,rt152,rt0,rt0,rt296,rt31,rt31,rt31,rt296,rt31,rt31,rt31,rt296,rt31,(63676015,4343572),rt428,rt428,rt426,rt427],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,(157307355,1680645),rt1,(111466405,2424089),rt4,rt2,(161747288,1629911),rt9,rt2,rt0,rt1,rt2,rt0,rt1,rt2,(73832850,3726039),(39992658,6993945),(172840691,1510634),(106755924,2536472),rt429,rt430] [rt5,rt5,rt5,rt5,rt5,rt5,rt431,rt431,rt2,rt0,rt297,rt83,rt83,rt83,rt297,rt83,rt83,rt83,rt297,rt83,(65582559,4209449),(98851685,2751233),(99379030,2735937),rt429,rt430],
quote90 11937 93174491933 5760604408 130827992 2041911 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt1,(164808419,1594932),rt1,(116050388,2318799),rt0,rt0,(165575150,1586171),rt4,rt2,rt2,rt1,rt0,(211326189,1213838),rt1,rt1,(75580157,3636455),(39812858,7026253),(172668008,1512065),(106649265,2539017),rt432,rt433] [rt95,rt95,rt95,rt95,rt95,rt95,rt434,rt434,rt2,rt2,rt298,rt67,rt67,rt67,rt298,rt67,rt67,rt67,rt298,rt67,rt67,rt435,rt435,rt432,rt433],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt7,rt0,rt2,rt0,rt0,rt7,rt0,(110314467,2451572),rt0,rt7,rt2,rt4,rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt425,(39628151,7059443),rt0,(106539696,2541631),rt436,rt437] [rt5,rt5,rt5,rt5,rt5,rt5,rt152,rt152,(175237951,1490766),rt2,rt4,rt31,rt31,rt31,(138019257,1933551),rt31,rt31,rt31,rt10,rt31,(64984816,4251374),(98795784,2752855),(99177744,2741775),rt436,rt437],
quote90 11937 93271420177 5606549787 131228923 2035869 0 0 0 0 0 0 [rt0,rt1,rt0,rt4,rt0,(165319191,1589096),rt0,(116362526,2312802),rt0,rt2,(165835802,1583193),rt2,rt3,rt0,rt4,rt0,rt1,rt3,rt1,(75699137,3630808),(39875532,7014991),(172728202,1511566),(106686444,2538130),(122337273,2198014),(125854048,2130450)] [rt368,rt368,rt368,rt368,rt368,rt368,(82778603,3310583),(82778603,3310583),rt2,rt2,(139652221,1908945),rt247,rt247,rt247,rt4,rt247,rt247,rt247,(139652221,1908945),rt247,rt247,(99314352,2737813),(99314352,2737813),(122337273,2198014),(125854048,2130450)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt7,rt10,rt2,rt332,rt7,rt10,rt33,rt0,rt7,rt7,rt2,rt10,rt0,rt33,rt7,rt2,rt2,(76198468,3607107),(41324554,6764370),rt0,(107546012,2517622),rt438,rt439] [rt33,rt33,rt33,rt33,rt33,rt33,rt440,rt440,rt4,rt7,rt300,rt84,rt84,rt84,rt300,rt84,rt84,rt84,rt300,rt84,(67766688,4073417),(98879772,2750418),(100114523,2714603),rt438,rt439],
quote90 11937 97480883252 5392172625 150148833 1762444 0 0 0 0 0 0 [rt4,rt25,rt2,rt4,rt2,(187380240,1390136),rt1,(129844278,2056734),rt0,rt3,(177093760,1475386),rt4,rt10,rt2,rt4,rt2,rt4,rt7,rt4,(80838063,3389777),(42833121,6521315),(175568717,1488025),(108440903,2496272),(122799132,2189141),(126170023,2124379)] [rt369,rt369,rt369,rt369,rt369,rt369,(93074187,2927994),(93074187,2927994),(187555919,1388680),rt0,(150010296,1764027),rt286,rt286,rt286,(150010296,1764027),rt286,rt286,rt286,(150010296,1764027),rt286,(70240534,3922261),(100817400,2694215),(100947576,2690439),(122799132,2189141),(126170023,2124379)],
quote90 11937 105689038372 2746420691 184811202 1411427 0 0 0 0 0 0 [rt1,rt2,rt1,rt3,rt3,rt2,(316465697,760185),rt4,rt0,rt0,rt2,rt1,rt0,rt1,rt1,rt2,rt2,rt2,rt0,(90914482,3002843),(48251594,5772963),(180772705,1444897),(111655172,2419585),(123645286,2172885),(126748905,2113258)] [rt370,rt370,rt370,rt370,rt370,rt370,(112023205,2410805),(112023205,2410805),rt1,rt1,(168986891,1547186),rt287,rt287,rt287,(168986891,1547186),rt287,rt287,rt287,(168986891,1547186),rt287,(79126098,3468147),(103553808,2614841),(103939738,2603661),(123645286,2172885),(126748905,2113258)],
quote90 11937 93048047868 6107746295 135210282 1975877 0 0 0 0 0 0 [rt0,rt10,rt0,rt10,rt2,(162359099,1622920),rt0,(114553581,2350435),rt10,rt1,rt7,rt0,rt4,rt0,rt0,rt10,rt1,rt0,rt2,(75009609,3663536),(40497904,6903158),rt2,(107055639,2529322),rt441,rt442] [rt371,rt371,rt371,rt371,rt371,rt371,(82113599,3337722),(82113599,3337722),rt25,rt4,(141057914,1887763),rt288,rt288,rt288,(141057914,1887763),rt288,rt288,rt288,(141057914,1887763),rt288,(66411094,4157846),(99234593,2740126),(99658035,2727844),rt441,rt442],
quote90 11937 94946262403 6021426972 142267949 1869530 0 0 0 0 0 0 [rt4,rt0,rt0,(266510339,935825),rt2,rt0,rt1,(123912402,2167753),rt4,rt9,rt4,rt0,rt1,rt0,rt3,rt2,rt0,rt0,rt3,(78576972,3494211),(41601169,6718312),(174385531,1497831),(107710102,2513707),(122606750,2192837),(126038407,2126908)] [rt372,rt372,rt372,rt372,rt372,rt372,(88822134,3075358),(88822134,3075358),rt0,rt0,(145695752,1817879),rt289,rt289,rt289,(145695752,1817879),rt289,rt289,rt289,(145695752,1817879),rt289,(68220300,4045165),(99912378,2720466),(100267274,2710172),(122606750,2192837),(126038407,2126908)],
quote90 11937 96870263615 3732210895 147276885 1795262 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt1,(183933597,1418701),rt0,(127737997,2094255),rt1,rt2,rt0,rt1,rt7,rt1,rt0,rt1,rt0,rt1,rt0,(80035198,3424996),(42384174,6590373),(175137541,1491598),(108174585,2502626),(122729025,2190488),(126122059,2125301)] [rt373,rt373,rt373,rt373,rt373,rt373,(91564374,2980320),(91564374,2980320),(186412631,1398155),rt4,(148437992,1781994),rt290,rt290,rt290,(148437992,1781994),rt290,rt290,rt290,(148437992,1781994),rt290,(69504321,3965193),(100599370,2700539),(100699661,2697630),(122729025,2190488),(126122059,2125301)],
quote90 11937 92673144267 2986833176 128754232 2074731 0 0 0 0 0 0 [rt3,(256736380,970189),rt1,(241176595,1045165),rt1,(160784371,1640914),(230022335,1108193),(113591247,2373394),rt0,rt3,rt2,rt3,rt0,rt0,rt0,rt1,rt0,rt0,rt2,(74642790,3681798),(39488685,7084504),(172356667,1514645),(106456964,2543605),(122276862,2199175),(125812720,2131244)] [rt374,rt374,rt374,rt374,rt374,rt374,(81423784,3365873),(81423784,3365873),(175335914,1489954),rt0,(138297402,1929359),rt291,rt291,rt291,(138297402,1929359),rt291,rt291,rt291,(138297402,1929359),rt291,(64756111,4267485),(99100729,2744009),(99100729,2744009),(122276862,2199175),(125812720,2131244)],
quote90 11937 91728615618 4762912319 122165833 2201308 0 0 0 0 0 0 [rt1,rt1,rt3,rt0,(206758818,1239646),(152458493,1736052),rt0,(108503211,2494785),rt0,rt0,(159272868,1658186),rt1,rt0,rt3,rt4,rt0,rt1,rt1,rt1,(72703350,3787735),(38458777,7278283),(171367527,1522843),(105846016,2558181),(122116031,2202265),(125702689,2133358)] [rt375,rt375,rt375,rt375,rt375,rt375,(77776607,3532200),(77776607,3532200),rt0,(170762961,1527853),(134690454,1983710),rt292,rt292,rt292,(134690454,1983710),rt292,rt292,rt292,(134690454,1983710),rt292,(63067200,4386460),(98531998,2760506),(98531998,2760506),(122116031,2202265),(125702689,2133358)]]
private theorem success : checkAll p_31_31_30_0_0_r134 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14269366842597234,32740362553534560,28096358513338076,40325029538474000,22929030555000472,36649716693574728,34856713223638916,42335074676411760⟩,⟨14269366333613926,29342182130437680,23671720669717696,35280684279483184,20068248283883952,32545275975555160,28605738699387528,37618914204000448⟩,⟨14269365953422050,22059106188764316,20353242288548076,27681854327824676,18057968827598504,25698082568911880,23776228179819780,30136231511322024⟩,⟨10549069685027874,21252797939095024,20353240484291404,26923276891432356,17830109234150978,24907261973887684,23776226375563108,29477913572751964⟩,⟨7978553420071300,19764725901031248,19461947908070148,25524254468675488,16158083978416058,23574144290599244,22798990546951808,28035821058111580⟩,⟨7913817555230284,19764725270570852,17165268380009988,24372348124686248,15228591239052854,23141255206778852,20981542668378100,26828583148073440⟩,⟨5802802338291174,17559282845707228,17165263938046040,23031115837861024,14344628224869326,21352604506833340,20687978665770452,25532041838738784⟩,⟨5802802090155494,17559282597571548,15744955989941000,22347136465706120,13632809152852134,21036494120270484,19549217643973704,24787738969247520⟩,⟨559742942248586,16419092509221616,14324639447254816,21501418271935024,10310653489052886,20063459365341488,17764456270620450,23651725679575820⟩,⟨559742588955432,14632123190635726,14324639093961662,20692766783466632,10310653135759732,18964551307677792,17764455917327296,22988371026682064⟩,⟨559742452024834,14632123053705128,14324638957031064,20692766646536036,10310652998829134,18964551170747192,17764455780396698,22988370889751464⟩,⟨559741521158054,12889827381677930,14324638026164284,19904330858873400,10310652067962354,17893115228119128,17764454849529918,22341599516774096⟩,⟨559737561315250,12889823421835126,12030484648820442,18735242986164684,9588358437985898,17522497353725126,16189434442590886,21387963840477132⟩,⟨559737102575608,7841635636143505,7442185355078722,12730761309782212,5976909628577996,11701113918669272,11106276291237038,15451537178378158⟩,⟨9475216856,4366674702710156,3737561655029651,8104226882522950,4130448068165348,8539616301210776,7868000247978141,12277168481023570⟩]
private theorem credit : claim92 p_31_31_30_0_0_r134 mn introIndices startCap (flat92 43531120784878104) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_30_0_0_r134 lg 43531120784878104 ≤ 77685593381556862 := by decide +kernel
theorem cert : Cert p_31_31_30_0_0_r134 vx1 77685593381556862 := approve _ lg mn tickets _ success 43531120784878104 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_31_30_0_0_r134 77685593381556862 ≤ 81464719426677931 := by decide +kernel
end p_31_31_30_0_0_r134_v
namespace pk5_0_0_0_0_r134_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![12263726194904,341104587803,92930045928,95754696],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,748146672454,171285455,254395667],
![17925308501834,0,116381592181,2041349948],
![0,0,5870058135,0],
![16769411498910,203408405990,0,0],
![21998651024091,146299248834,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2549228953262,128840452179,18728881516,458023063]
  | some i => match i.val with
    | 1 => ![339162323400,51041092931,8669967155,546762873]
    | 3 => ![805804793802,56824507411,12098327596,288942867]
    | 4 => ![1450679778143,54016007586,19235937716,324504299]
    | 5 => ![2200798903262,130226917016,16169010406,534984968]
    | 7 => ![2200798903262,130226917016,16169010585,534984794]
    | 9 => ![2360538377261,129231734320,22246897760,497059758]
    | 10 => ![2200798903262,130226917016,16169010585,534985147]
    | 12 => ![2416749721952,129067544104,17755573220,485080714]
    | 13 => ![2200798903262,130226917016,16578821642,534985147]
    | 15 => ![2518183121012,128771261324,21302049886,564323599]
    | 16 => ![3445786003262,147291524698,25315770698,420802771]
    | 17 => ![2200798903262,130226917016,16169010406,534984794]
    | 18 => ![2471426800382,128907834268,18157278736,473428656]
    | 23 => ![2549228953262,128840452179,18728881516,458023063]
    | 24 => ![2549228953262,128840452179,18728881290,458023063]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt443,(183619750,1421302),rt444,rt445,rt446,rt4,rt3,rt9,rt0,rt9,rt0,rt3,rt3,rt0,rt0,rt9,rt3,rt9,(240693262,1047896),rt1,(345730614,686560),(245057255,1023236),(143589300,1849620),(143038152,1857924)] [rt26,rt26,rt26,rt26,rt26,rt26,rt92,rt92,rt0,rt3,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt506,rt506,(143589300,1849620),(143038152,1857924)],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt2,(206338188,1242023),rt1,(193832839,1336660),rt2,(129221867,2066112),rt1,rt1,rt4,rt1,(473490122,445920),rt3,rt3,rt0,rt1,rt3,rt3,rt3,rt3,(248759993,1002314),rt1,rt9,(248795925,1002111),(144978488,1828687),(143988544,1843604)] [rt58,rt58,rt58,rt58,rt58,rt58,rt108,rt108,rt3,rt3,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt1,(141912501,1874886),(141912501,1874886),(144978488,1828687),(143988544,1843604)],
quote90 11937 54015223549 8061614933 216278745 1185853 216278745 1185853 171511913 1521646 94698056 2871715 [rt3,rt3,rt0,rt0,rt1,rt447,rt4,rt1,rt0,rt0,rt1,rt1,rt3,rt0,rt3,rt0,rt0,rt3,rt0,rt3,rt1,rt3,(256579578,970741),(146898274,1799759),(145301935,1823813)] [rt376,rt376,rt376,rt376,rt376,rt376,rt93,rt93,rt3,rt3,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,(144778612,1831699),(144778612,1831699),(146898274,1799759),(145301935,1823813)],
quote90 11937 130226130031 4538424688 137025441 1948526 0 0 0 0 0 0 [rt2,rt1,rt10,rt10,rt2,rt2,rt4,rt1,rt4,rt2,rt3,rt1,rt0,rt4,rt0,rt2,rt1,rt1,rt1,rt3,rt2,rt3,rt1,rt141,rt142] [rt8,rt8,rt8,rt8,rt8,rt8,rt21,rt21,rt1,rt3,rt1,rt1,rt21,rt1,rt21,rt21,rt21,rt1,rt21,rt21,rt2,rt143,rt143,rt141,rt142],
quote90 11937 130226130031 4821422952 137025441 1948526 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt1,rt122,rt4,(473490122,445920),rt1,rt1,rt3,rt0,rt1,rt3,rt0,rt0,rt1,rt3,rt3,(256703616,970304),rt3,rt9,(252477538,985163),rt141,rt142] [rt8,rt8,rt8,rt8,rt8,rt8,rt21,rt21,rt3,rt0,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt143,rt143,rt141,rt142],
quote90 11937 129230947831 4445737469 188532961 1380583 0 0 0 0 0 0 [rt0,rt9,rt4,rt2,rt0,rt0,rt1,rt9,rt0,rt1,rt3,rt3,rt1,rt3,rt1,rt0,rt1,rt3,rt1,(271004527,920023),rt3,rt1,rt3,(146822018,1800908),(145249766,1824599)] [rt377,rt377,rt377,rt377,rt377,rt377,rt109,rt109,rt9,rt9,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt0,(144664767,1833414),(144664767,1833414),(146822018,1800908),(145249766,1824599)],
quote90 11937 130226130031 4939639164 137025441 1948526 0 0 0 0 0 0 [rt10,rt2,rt4,rt1,rt0,rt122,rt0,rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt2,rt0,rt0,rt1,rt0,(256703616,970304),rt3,rt0,rt1,rt141,rt142] [rt8,rt8,rt8,rt8,rt8,rt8,rt21,rt21,rt2,rt4,rt1,rt1,rt21,rt21,rt110,rt110,rt21,rt21,rt21,rt1,rt21,rt143,rt143,rt141,rt142],
quote90 11937 129066756459 4246190255 150470889 1758764 0 0 0 0 0 0 [rt0,rt3,rt0,rt2,rt4,(179349163,1456694),rt0,rt3,rt2,rt1,rt1,rt0,rt1,rt2,rt1,rt2,rt1,rt1,rt0,rt3,rt3,rt3,(254207705,979080),(146989359,1798547),(145364249,1822874)] [rt378,rt378,rt378,rt378,rt378,rt378,rt111,rt111,rt3,rt0,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt1,(144914596,1829650),(144914596,1829650),(146989359,1798547),(145364249,1822874)],
quote90 11937 130226130031 5051130818 140498418 1896194 0 0 0 0 0 0 [rt2,rt2,rt4,rt10,rt7,rt2,rt10,rt9,rt2,rt4,rt3,rt4,rt4,rt7,rt2,rt7,rt3,rt1,rt2,rt3,rt4,rt1,rt0,rt141,rt142] [rt8,rt8,rt8,rt8,rt8,rt8,rt110,rt110,rt1,rt1,rt1,rt110,rt110,rt110,rt110,rt110,rt110,rt1,rt110,rt110,rt1,rt143,rt143,rt141,rt142],
quote90 11937 128770473933 4186384112 180525776 1446943 0 0 0 0 0 0 [rt7,rt1,rt4,rt7,rt2,rt0,rt1,rt0,rt0,rt1,rt3,rt4,rt0,rt0,rt4,rt1,rt2,rt0,rt1,rt3,rt0,rt1,rt1,(147291325,1795097),(145570834,1819761)] [rt10,rt10,rt10,rt10,rt10,rt10,rt151,rt151,rt3,rt3,rt151,rt151,(193234520,1341618),rt151,rt151,rt1,rt151,rt151,rt151,rt1,rt0,(145365411,1822857),(145365411,1822857),(147291325,1795097),(145570834,1819761)],
quote90 11655 147290739423 265228522 202924386 1261313 0 0 0 0 0 0 [rt9,rt9,rt1,rt0,rt3,rt1,rt0,rt3,rt0,rt1,rt1,rt1,rt3,rt0,rt3,rt0,rt1,rt1,rt4,(278225404,894635),(299479795,819906),rt9,(262452195,950093),(150052787,1763542),(147460046,1793169)] [rt40,rt40,rt40,rt40,rt40,rt40,rt112,rt112,rt9,rt9,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,(240685033,1047942),(149488091,1769995),(149488091,1769995),(150052787,1763542),(147460046,1793169)],
quote90 11937 130226130031 4882305065 137025441 1948526 0 0 0 0 0 0 [rt1,rt0,rt1,rt25,rt10,rt122,rt4,rt1,rt4,rt1,rt1,rt4,rt3,rt2,rt3,rt0,rt1,rt3,rt0,rt3,rt1,rt4,(252477538,985163),rt141,rt142] [rt8,rt8,rt8,rt8,rt8,rt8,rt1,rt21,rt3,rt9,rt21,rt21,rt21,rt1,rt21,rt21,rt21,rt21,rt21,rt21,rt0,rt143,rt143,rt141,rt142],
quote90 11937 128907047109 4893934587 153875170 1719864 0 0 0 0 0 0 [rt0,rt1,rt2,rt2,rt0,(183406790,1423066),rt9,rt9,rt3,rt3,rt9,rt1,rt0,rt3,rt3,rt9,rt3,rt3,rt3,(261381893,953856),(280905003,885214),(359621085,660396),(254645770,977540),(147152132,1796687),(145475608,1821196)] [rt379,rt379,rt379,rt379,rt379,rt379,rt113,rt113,(473490122,445920),rt9,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt1,(145157605,1825988),(145157605,1825988),(147152132,1796687),(145475608,1821196)],
quote90 11937 128839624891 1970158472 158719261 1664512 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt0,rt104,rt2,rt1,rt0,rt3,rt3,rt0,rt3,rt2,rt9,rt0,rt9,rt9,rt2,(262726841,949127),rt1,rt9,(255269110,975348),rt380,rt381] [rt12,rt12,rt12,rt12,rt12,rt12,rt22,rt22,rt9,rt9,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt1,rt382,rt382,rt380,rt381],
quote90 11937 128839624891 630544129 158719261 1664512 0 0 0 0 0 0 [rt0,rt3,rt1,rt1,rt3,rt104,rt1,rt1,rt1,rt1,rt3,rt4,rt3,rt0,rt3,rt0,rt1,rt3,rt1,rt1,rt3,(360524091,658695),rt3,rt380,rt381] [rt12,rt12,rt12,rt12,rt12,rt12,rt22,rt22,rt3,rt1,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt382,rt382,rt380,rt381],
quote90 11937 128839624891 5056043250 158719261 1664512 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt1,rt104,rt0,rt9,rt2,rt2,rt3,rt1,rt1,rt2,rt3,rt2,rt3,rt0,rt2,(262726841,949127),rt3,rt9,(255269110,975348),rt380,rt381] [rt12,rt12,rt12,rt12,rt12,rt12,rt22,rt22,rt9,rt9,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt382,rt382,rt380,rt381]]
private theorem success : checkAll pk5_0_0_0_0_r134 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨36015011793262924,54486007504200248,49842003464003768,62070674489139696,44674675505666160,58395361644240408,56602358174304608,64080719627077456⟩,⟨36015010427357644,51087826224181400,45417364763461416,57026328373226888,41813892377627664,54290920069298880,50351382793131240,59364558297744176⟩,⟨28045206266466536,38043289029497792,42098886026613112,49427498065889704,34712929736447036,46294684062041112,45521871917884808,51881875249387048⟩,⟨21700348613511608,37008398597336080,42098884862905512,48668921270046456,34712928572739436,45095869731298336,45521870754177208,51223557951366064⟩,⟨18703834977404236,34838209487063128,40244471497821888,46672109403645464,31897404486813584,42885963536440544,44098314596234376,49559037835469264⟩,⟨18588164335261416,34225407656157416,35936342575888436,44305327802479072,30398133606530788,41971444412979544,41007927731430760,47779069817434680⟩,⟨15990493859429670,31315336060022436,35936340925121996,42747869259768632,29489672781051320,39163639872871952,40617804145622608,46228883235633904⟩,⟨15990493579249094,31315335779841860,33443109761729880,41318802329619784,28364740924068936,38509614274953920,38744814304608888,45010150434650720⟩,⟨10370088733380980,28851797752871784,30949877030231652,39692712193874272,23433879933553336,36739978948506240,36003127226669160,43160571846003968⟩,⟨10370088501307636,26769351434095252,30949876798158308,38707603774348240,23433879701479992,35240699954184680,36003126994595816,42354098980766128⟩,⟨10370088356162736,26769351288950352,30949876653013408,38707603629203344,23433879556335092,35240699809039780,36003126849450916,42354098835621232⟩,⟨9064580081731614,24738965425545208,30949875724143872,37747122217567432,23264694724135488,33778902086978240,36003125920581380,41567787089416328⟩,⟨9064579630348814,24738964974162408,27302325999025696,35446074458185876,22212833928870924,33109276697711512,33392814521339176,39922191470705232⟩,⟨9064579375420714,15346431710108024,20007227196626844,26595736340548988,16953531954533980,24517452342973312,25355384096305004,30923442393387788⟩,⟨4774480888,6321723526900469,9465320834750922,15787039587170506,10010833120621444,16385292402201728,19476149180891480,25850608462471768⟩]
private theorem credit : claim92 pk5_0_0_0_0_r134 mn introIndices startCap (flat92 65276763610965632) qs92 = true := by decide +kernel
private theorem amount : price pk5_0_0_0_0_r134 lg 65276763610965632 ≤ 157914417936518672 := by decide +kernel
theorem cert : Cert pk5_0_0_0_0_r134 vx1 157914417936518672 := approve _ lg mn tickets _ success 65276763610965632 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk5_0_0_0_0_r134 157914417936518672 ≤ 162338570296347904 := by decide +kernel
end pk5_0_0_0_0_r134_v

end
end Band78A1.Early80
