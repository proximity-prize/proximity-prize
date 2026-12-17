-- Adapted finite validity checks from RKursatV PR #811 (2e8a9191).
import ProximityPrize.SubmissionLower.BankMore129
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

section Prof_pk1_4_0_0_0
def pk1_4_0_0_0 : Profile := ⟨HS129048, ML129092, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk1_4_0_0_0_seedTab (i : ℕ) : Mass := ML129024.getD i (fun _ => 0)
private theorem pk1_4_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_4_0_0_0.cutWeight 0) i k = pk1_4_0_0_0_seedTab i k := running_eq_table_fast 25 (pk1_4_0_0_0.cutWeight 0) pk1_4_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_4_0_0_0_seedLimit_eq : pk1_4_0_0_0.seedLimit = 2474236262 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_4_0_0_0.cutWeight 0) pk1_4_0_0_0.history pk1_4_0_0_0_seedTab pk1_4_0_0_0_seedRun]; decide +kernel
private def pk1_4_0_0_0_pointTab (i : ℕ) : Mass := ML129025.getD i (fun _ => 0)
private theorem pk1_4_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_4_0_0_0.cutWeight 2) i k = pk1_4_0_0_0_pointTab i k := running_eq_table_fast 25 (pk1_4_0_0_0.cutWeight 2) pk1_4_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_4_0_0_0_pointLimit_eq : pk1_4_0_0_0.pointLimit = 1578461231304 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_4_0_0_0.cutWeight 2) (fun _ => pk1_4_0_0_0.initialMass) pk1_4_0_0_0_pointTab pk1_4_0_0_0_pointRun]; decide +kernel
theorem pk1_4_0_0_0_valid : pk1_4_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_4_0_0_0 W129018 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_4_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_4_0_0_0
section Prof_pk2_9_8_8_0
def pk2_9_8_8_0 : Profile := ⟨HS129049, ML129093, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk2_9_8_8_0_seedTab (i : ℕ) : Mass := ML129042.getD i (fun _ => 0)
private theorem pk2_9_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_9_8_8_0.cutWeight 0) i k = pk2_9_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_9_8_8_0.cutWeight 0) pk2_9_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_9_8_8_0_seedLimit_eq : pk2_9_8_8_0.seedLimit = (3646784712196 / 441 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_9_8_8_0.cutWeight 0) pk2_9_8_8_0.history pk2_9_8_8_0_seedTab pk2_9_8_8_0_seedRun]; decide +kernel
private def pk2_9_8_8_0_pointTab (i : ℕ) : Mass := ML129043.getD i (fun _ => 0)
private theorem pk2_9_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_9_8_8_0.cutWeight 2) i k = pk2_9_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_9_8_8_0.cutWeight 2) pk2_9_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_9_8_8_0_pointLimit_eq : pk2_9_8_8_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_9_8_8_0.cutWeight 2) (fun _ => pk2_9_8_8_0.initialMass) pk2_9_8_8_0_pointTab pk2_9_8_8_0_pointRun]; decide +kernel
theorem pk2_9_8_8_0_valid : pk2_9_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_9_8_8_0 W129010 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_9_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_9_8_8_0
section Prof_pk2_9_9_8_0
def pk2_9_9_8_0 : Profile := ⟨HS129050, ML129094, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk2_9_9_8_0_seedTab (i : ℕ) : Mass := ML129042.getD i (fun _ => 0)
private theorem pk2_9_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_9_9_8_0.cutWeight 0) i k = pk2_9_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_9_9_8_0.cutWeight 0) pk2_9_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_9_9_8_0_seedLimit_eq : pk2_9_9_8_0.seedLimit = (3611051328916 / 441 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_9_9_8_0.cutWeight 0) pk2_9_9_8_0.history pk2_9_9_8_0_seedTab pk2_9_9_8_0_seedRun]; decide +kernel
private def pk2_9_9_8_0_pointTab (i : ℕ) : Mass := ML129043.getD i (fun _ => 0)
private theorem pk2_9_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_9_9_8_0.cutWeight 2) i k = pk2_9_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_9_9_8_0.cutWeight 2) pk2_9_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_9_9_8_0_pointLimit_eq : pk2_9_9_8_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_9_9_8_0.cutWeight 2) (fun _ => pk2_9_9_8_0.initialMass) pk2_9_9_8_0_pointTab pk2_9_9_8_0_pointRun]; decide +kernel
theorem pk2_9_9_8_0_valid : pk2_9_9_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_9_9_8_0 W129010 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_9_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_9_9_8_0
section Prof_p_17_17_16_0_0
def p_17_17_16_0_0 : Profile := ⟨HS129051, ML129095, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_17_17_16_0_0_seedTab (i : ℕ) : Mass := ML129077.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_16_0_0.cutWeight 0) i k = p_17_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_17_17_16_0_0.cutWeight 0) p_17_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_17_16_0_0_seedLimit_eq : p_17_17_16_0_0.seedLimit = 2277441937 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_17_16_0_0.cutWeight 0) p_17_17_16_0_0.history p_17_17_16_0_0_seedTab p_17_17_16_0_0_seedRun]; decide +kernel
private def p_17_17_16_0_0_pointTab (i : ℕ) : Mass := ML129078.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_16_0_0.cutWeight 2) i k = p_17_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_17_17_16_0_0.cutWeight 2) p_17_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_17_16_0_0_pointLimit_eq : p_17_17_16_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_17_16_0_0.cutWeight 2) (fun _ => p_17_17_16_0_0.initialMass) p_17_17_16_0_0_pointTab p_17_17_16_0_0_pointRun]; decide +kernel
theorem p_17_17_16_0_0_valid : p_17_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_17_16_0_0 W129016 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_17_16_0_0
section Prof_pk8_5_5_0_0
def pk8_5_5_0_0 : Profile := ⟨HS129052, ML129096, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk8_5_5_0_0_seedTab (i : ℕ) : Mass := ML129013.getD i (fun _ => 0)
private theorem pk8_5_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_5_5_0_0.cutWeight 0) i k = pk8_5_5_0_0_seedTab i k := running_eq_table_fast 25 (pk8_5_5_0_0.cutWeight 0) pk8_5_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk8_5_5_0_0_seedLimit_eq : pk8_5_5_0_0.seedLimit = 2667262234 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk8_5_5_0_0.cutWeight 0) pk8_5_5_0_0.history pk8_5_5_0_0_seedTab pk8_5_5_0_0_seedRun]; decide +kernel
private def pk8_5_5_0_0_pointTab (i : ℕ) : Mass := ML129014.getD i (fun _ => 0)
private theorem pk8_5_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_5_5_0_0.cutWeight 2) i k = pk8_5_5_0_0_pointTab i k := running_eq_table_fast 25 (pk8_5_5_0_0.cutWeight 2) pk8_5_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk8_5_5_0_0_pointLimit_eq : pk8_5_5_0_0.pointLimit = 1778775453504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk8_5_5_0_0.cutWeight 2) (fun _ => pk8_5_5_0_0.initialMass) pk8_5_5_0_0_pointTab pk8_5_5_0_0_pointRun]; decide +kernel
theorem pk8_5_5_0_0_valid : pk8_5_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk8_5_5_0_0 W129006 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk8_5_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk8_5_5_0_0
section Prof_pk4_11_9_8_0
def pk4_11_9_8_0 : Profile := ⟨HS129053, ML129097, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk4_11_9_8_0_seedTab (i : ℕ) : Mass := ML129051.getD i (fun _ => 0)
private theorem pk4_11_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_11_9_8_0.cutWeight 0) i k = pk4_11_9_8_0_seedTab i k := running_eq_table_fast 25 (pk4_11_9_8_0.cutWeight 0) pk4_11_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk4_11_9_8_0_seedLimit_eq : pk4_11_9_8_0.seedLimit = 1895524856 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk4_11_9_8_0.cutWeight 0) pk4_11_9_8_0.history pk4_11_9_8_0_seedTab pk4_11_9_8_0_seedRun]; decide +kernel
private def pk4_11_9_8_0_pointTab (i : ℕ) : Mass := ML129052.getD i (fun _ => 0)
private theorem pk4_11_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_11_9_8_0.cutWeight 2) i k = pk4_11_9_8_0_pointTab i k := running_eq_table_fast 25 (pk4_11_9_8_0.cutWeight 2) pk4_11_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk4_11_9_8_0_pointLimit_eq : pk4_11_9_8_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk4_11_9_8_0.cutWeight 2) (fun _ => pk4_11_9_8_0.initialMass) pk4_11_9_8_0_pointTab pk4_11_9_8_0_pointRun]; decide +kernel
theorem pk4_11_9_8_0_valid : pk4_11_9_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk4_11_9_8_0 W129013 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk4_11_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk4_11_9_8_0
section Prof_pk8_7_5_4_0
def pk8_7_5_4_0 : Profile := ⟨HS129054, ML129098, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk8_7_5_4_0_seedTab (i : ℕ) : Mass := ML129058.getD i (fun _ => 0)
private theorem pk8_7_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_7_5_4_0.cutWeight 0) i k = pk8_7_5_4_0_seedTab i k := running_eq_table_fast 25 (pk8_7_5_4_0.cutWeight 0) pk8_7_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk8_7_5_4_0_seedLimit_eq : pk8_7_5_4_0.seedLimit = 2184970494 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk8_7_5_4_0.cutWeight 0) pk8_7_5_4_0.history pk8_7_5_4_0_seedTab pk8_7_5_4_0_seedRun]; decide +kernel
private def pk8_7_5_4_0_pointTab (i : ℕ) : Mass := ML129059.getD i (fun _ => 0)
private theorem pk8_7_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_7_5_4_0.cutWeight 2) i k = pk8_7_5_4_0_pointTab i k := running_eq_table_fast 25 (pk8_7_5_4_0.cutWeight 2) pk8_7_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk8_7_5_4_0_pointLimit_eq : pk8_7_5_4_0.pointLimit = 1778775453504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk8_7_5_4_0.cutWeight 2) (fun _ => pk8_7_5_4_0.initialMass) pk8_7_5_4_0_pointTab pk8_7_5_4_0_pointRun]; decide +kernel
theorem pk8_7_5_4_0_valid : pk8_7_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk8_7_5_4_0 W129006 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk8_7_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk8_7_5_4_0
section Prof_pk9_6_4_4_0
def pk9_6_4_4_0 : Profile := ⟨HS129055, ML129099, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk9_6_4_4_0_seedTab (i : ℕ) : Mass := ML129058.getD i (fun _ => 0)
private theorem pk9_6_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_6_4_4_0.cutWeight 0) i k = pk9_6_4_4_0_seedTab i k := running_eq_table_fast 25 (pk9_6_4_4_0.cutWeight 0) pk9_6_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk9_6_4_4_0_seedLimit_eq : pk9_6_4_4_0.seedLimit = 2239900964 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk9_6_4_4_0.cutWeight 0) pk9_6_4_4_0.history pk9_6_4_4_0_seedTab pk9_6_4_4_0_seedRun]; decide +kernel
private def pk9_6_4_4_0_pointTab (i : ℕ) : Mass := ML129059.getD i (fun _ => 0)
private theorem pk9_6_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_6_4_4_0.cutWeight 2) i k = pk9_6_4_4_0_pointTab i k := running_eq_table_fast 25 (pk9_6_4_4_0.cutWeight 2) pk9_6_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk9_6_4_4_0_pointLimit_eq : pk9_6_4_4_0.pointLimit = 1936108183872 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk9_6_4_4_0.cutWeight 2) (fun _ => pk9_6_4_4_0.initialMass) pk9_6_4_4_0_pointTab pk9_6_4_4_0_pointRun]; decide +kernel
theorem pk9_6_4_4_0_valid : pk9_6_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk9_6_4_4_0 W129006 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk9_6_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk9_6_4_4_0
section Prof_pk8_7_5_5_0
def pk8_7_5_5_0 : Profile := ⟨HS129056, ML129100, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk8_7_5_5_0_seedTab (i : ℕ) : Mass := ML129058.getD i (fun _ => 0)
private theorem pk8_7_5_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_7_5_5_0.cutWeight 0) i k = pk8_7_5_5_0_seedTab i k := running_eq_table_fast 25 (pk8_7_5_5_0.cutWeight 0) pk8_7_5_5_0_seedTab (by decide) (by decide +kernel)
theorem pk8_7_5_5_0_seedLimit_eq : pk8_7_5_5_0.seedLimit = 2159005174 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk8_7_5_5_0.cutWeight 0) pk8_7_5_5_0.history pk8_7_5_5_0_seedTab pk8_7_5_5_0_seedRun]; decide +kernel
private def pk8_7_5_5_0_pointTab (i : ℕ) : Mass := ML129059.getD i (fun _ => 0)
private theorem pk8_7_5_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_7_5_5_0.cutWeight 2) i k = pk8_7_5_5_0_pointTab i k := running_eq_table_fast 25 (pk8_7_5_5_0.cutWeight 2) pk8_7_5_5_0_pointTab (by decide) (by decide +kernel)
theorem pk8_7_5_5_0_pointLimit_eq : pk8_7_5_5_0.pointLimit = 1675181728896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk8_7_5_5_0.cutWeight 2) (fun _ => pk8_7_5_5_0.initialMass) pk8_7_5_5_0_pointTab pk8_7_5_5_0_pointRun]; decide +kernel
theorem pk8_7_5_5_0_valid : pk8_7_5_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk8_7_5_5_0 W129006 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk8_7_5_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk8_7_5_5_0
section Prof_pk8_5_1_0_0
def pk8_5_1_0_0 : Profile := ⟨HS129057, ML129101, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk8_5_1_0_0_seedTab (i : ℕ) : Mass := ML129013.getD i (fun _ => 0)
private theorem pk8_5_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_5_1_0_0.cutWeight 0) i k = pk8_5_1_0_0_seedTab i k := running_eq_table_fast 25 (pk8_5_1_0_0.cutWeight 0) pk8_5_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk8_5_1_0_0_seedLimit_eq : pk8_5_1_0_0.seedLimit = 2720270450 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk8_5_1_0_0.cutWeight 0) pk8_5_1_0_0.history pk8_5_1_0_0_seedTab pk8_5_1_0_0_seedRun]; decide +kernel
private def pk8_5_1_0_0_pointTab (i : ℕ) : Mass := ML129014.getD i (fun _ => 0)
private theorem pk8_5_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_5_1_0_0.cutWeight 2) i k = pk8_5_1_0_0_pointTab i k := running_eq_table_fast 25 (pk8_5_1_0_0.cutWeight 2) pk8_5_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk8_5_1_0_0_pointLimit_eq : pk8_5_1_0_0.pointLimit = 1778775453504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk8_5_1_0_0.cutWeight 2) (fun _ => pk8_5_1_0_0.initialMass) pk8_5_1_0_0_pointTab pk8_5_1_0_0_pointRun]; decide +kernel
theorem pk8_5_1_0_0_valid : pk8_5_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk8_5_1_0_0 W129012 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk8_5_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk8_5_1_0_0
section Prof_pk4_2_0_0_0
def pk4_2_0_0_0 : Profile := ⟨HS129058, ML129102, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk4_2_0_0_0_seedTab (i : ℕ) : Mass := ML129070.getD i (fun _ => 0)
private theorem pk4_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_2_0_0_0.cutWeight 0) i k = pk4_2_0_0_0_seedTab i k := running_eq_table_fast 25 (pk4_2_0_0_0.cutWeight 0) pk4_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk4_2_0_0_0_seedLimit_eq : pk4_2_0_0_0.seedLimit = 2155697374 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk4_2_0_0_0.cutWeight 0) pk4_2_0_0_0.history pk4_2_0_0_0_seedTab pk4_2_0_0_0_seedRun]; decide +kernel
private def pk4_2_0_0_0_pointTab (i : ℕ) : Mass := ML129071.getD i (fun _ => 0)
private theorem pk4_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_2_0_0_0.cutWeight 2) i k = pk4_2_0_0_0_pointTab i k := running_eq_table_fast 25 (pk4_2_0_0_0.cutWeight 2) pk4_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk4_2_0_0_0_pointLimit_eq : pk4_2_0_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk4_2_0_0_0.cutWeight 2) (fun _ => pk4_2_0_0_0.initialMass) pk4_2_0_0_0_pointTab pk4_2_0_0_0_pointRun]; decide +kernel
theorem pk4_2_0_0_0_valid : pk4_2_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk4_2_0_0_0 W129015 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk4_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk4_2_0_0_0
section Prof_p_25_25_25_0_0
def p_25_25_25_0_0 : Profile := ⟨HS129059, ML129103, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_25_25_25_0_0_seedTab (i : ℕ) : Mass := ML129104.getD i (fun _ => 0)
private theorem p_25_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_25_0_0.cutWeight 0) i k = p_25_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_25_0_0.cutWeight 0) p_25_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_25_0_0_seedLimit_eq : p_25_25_25_0_0.seedLimit = (45173277193 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_25_0_0.cutWeight 0) p_25_25_25_0_0.history p_25_25_25_0_0_seedTab p_25_25_25_0_0_seedRun]; decide +kernel
private def p_25_25_25_0_0_pointTab (i : ℕ) : Mass := ML129105.getD i (fun _ => 0)
private theorem p_25_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_25_0_0.cutWeight 2) i k = p_25_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_25_0_0.cutWeight 2) p_25_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_25_0_0_pointLimit_eq : p_25_25_25_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_25_0_0.cutWeight 2) (fun _ => p_25_25_25_0_0.initialMass) p_25_25_25_0_0_pointTab p_25_25_25_0_0_pointRun]; decide +kernel
theorem p_25_25_25_0_0_valid : p_25_25_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_25_0_0 W129019 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_25_0_0
section Prof_pk1_24_24_24_0
def pk1_24_24_24_0 : Profile := ⟨HS129060, ML129106, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_24_24_24_0_seedTab (i : ℕ) : Mass := ML129104.getD i (fun _ => 0)
private theorem pk1_24_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_24_24_24_0.cutWeight 0) i k = pk1_24_24_24_0_seedTab i k := running_eq_table_fast 25 (pk1_24_24_24_0.cutWeight 0) pk1_24_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_24_24_24_0_seedLimit_eq : pk1_24_24_24_0.seedLimit = (47843533033 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_24_24_24_0.cutWeight 0) pk1_24_24_24_0.history pk1_24_24_24_0_seedTab pk1_24_24_24_0_seedRun]; decide +kernel
private def pk1_24_24_24_0_pointTab (i : ℕ) : Mass := ML129105.getD i (fun _ => 0)
private theorem pk1_24_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_24_24_24_0.cutWeight 2) i k = pk1_24_24_24_0_pointTab i k := running_eq_table_fast 25 (pk1_24_24_24_0.cutWeight 2) pk1_24_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_24_24_24_0_pointLimit_eq : pk1_24_24_24_0.pointLimit = 1222815911304 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_24_24_24_0.cutWeight 2) (fun _ => pk1_24_24_24_0.initialMass) pk1_24_24_24_0_pointTab pk1_24_24_24_0_pointRun]; decide +kernel
theorem pk1_24_24_24_0_valid : pk1_24_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_24_24_24_0 W129019 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_24_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_24_24_24_0
section Prof_pk8_17_17_17_0
def pk8_17_17_17_0 : Profile := ⟨HS129061, ML129107, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk8_17_17_17_0_seedTab (i : ℕ) : Mass := ML129108.getD i (fun _ => 0)
private theorem pk8_17_17_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_17_17_17_0.cutWeight 0) i k = pk8_17_17_17_0_seedTab i k := running_eq_table_fast 25 (pk8_17_17_17_0.cutWeight 0) pk8_17_17_17_0_seedTab (by decide) (by decide +kernel)
theorem pk8_17_17_17_0_seedLimit_eq : pk8_17_17_17_0.seedLimit = 2842641506 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk8_17_17_17_0.cutWeight 0) pk8_17_17_17_0.history pk8_17_17_17_0_seedTab pk8_17_17_17_0_seedRun]; decide +kernel
private def pk8_17_17_17_0_pointTab (i : ℕ) : Mass := ML129109.getD i (fun _ => 0)
private theorem pk8_17_17_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_17_17_17_0.cutWeight 2) i k = pk8_17_17_17_0_pointTab i k := running_eq_table_fast 25 (pk8_17_17_17_0.cutWeight 2) pk8_17_17_17_0_pointTab (by decide) (by decide +kernel)
theorem pk8_17_17_17_0_pointLimit_eq : pk8_17_17_17_0.pointLimit = 1031516751896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk8_17_17_17_0.cutWeight 2) (fun _ => pk8_17_17_17_0.initialMass) pk8_17_17_17_0_pointTab pk8_17_17_17_0_pointRun]; decide +kernel
theorem pk8_17_17_17_0_valid : pk8_17_17_17_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk8_17_17_17_0 W129003 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk8_17_17_17_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk8_17_17_17_0
section Prof_pk9_16_16_16_0
def pk9_16_16_16_0 : Profile := ⟨HS129062, ML129110, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk9_16_16_16_0_seedTab (i : ℕ) : Mass := ML129108.getD i (fun _ => 0)
private theorem pk9_16_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_16_16_16_0.cutWeight 0) i k = pk9_16_16_16_0_seedTab i k := running_eq_table_fast 25 (pk9_16_16_16_0.cutWeight 0) pk9_16_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk9_16_16_16_0_seedLimit_eq : pk9_16_16_16_0.seedLimit = 2969796546 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk9_16_16_16_0.cutWeight 0) pk9_16_16_16_0.history pk9_16_16_16_0_seedTab pk9_16_16_16_0_seedRun]; decide +kernel
private def pk9_16_16_16_0_pointTab (i : ℕ) : Mass := ML129109.getD i (fun _ => 0)
private theorem pk9_16_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_16_16_16_0.cutWeight 2) i k = pk9_16_16_16_0_pointTab i k := running_eq_table_fast 25 (pk9_16_16_16_0.cutWeight 2) pk9_16_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk9_16_16_16_0_pointLimit_eq : pk9_16_16_16_0.pointLimit = 1314077280072 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk9_16_16_16_0.cutWeight 2) (fun _ => pk9_16_16_16_0.initialMass) pk9_16_16_16_0_pointTab pk9_16_16_16_0_pointRun]; decide +kernel
theorem pk9_16_16_16_0_valid : pk9_16_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk9_16_16_16_0 W129003 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk9_16_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk9_16_16_16_0
section Prof_pk4_3_0_0_0
def pk4_3_0_0_0 : Profile := ⟨HS129063, ML129111, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk4_3_0_0_0_seedTab (i : ℕ) : Mass := ML129070.getD i (fun _ => 0)
private theorem pk4_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_3_0_0_0.cutWeight 0) i k = pk4_3_0_0_0_seedTab i k := running_eq_table_fast 25 (pk4_3_0_0_0.cutWeight 0) pk4_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk4_3_0_0_0_seedLimit_eq : pk4_3_0_0_0.seedLimit = 2114709914 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk4_3_0_0_0.cutWeight 0) pk4_3_0_0_0.history pk4_3_0_0_0_seedTab pk4_3_0_0_0_seedRun]; decide +kernel
private def pk4_3_0_0_0_pointTab (i : ℕ) : Mass := ML129071.getD i (fun _ => 0)
private theorem pk4_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_3_0_0_0.cutWeight 2) i k = pk4_3_0_0_0_pointTab i k := running_eq_table_fast 25 (pk4_3_0_0_0.cutWeight 2) pk4_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk4_3_0_0_0_pointLimit_eq : pk4_3_0_0_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk4_3_0_0_0.cutWeight 2) (fun _ => pk4_3_0_0_0.initialMass) pk4_3_0_0_0_pointTab pk4_3_0_0_0_pointRun]; decide +kernel
theorem pk4_3_0_0_0_valid : pk4_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk4_3_0_0_0 W129015 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk4_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk4_3_0_0_0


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
private def vx2:Vec:=![643487892871,80859221157,694637776,393372705]
private def vx3:Vec:=![2981228529212,165167114814,21658692952,641556946]
private def vx4:Vec:=![2200799020758,130226925892,16743437451,534985017]
private def vx5:Vec:=![2200798952906,130226949843,16208620054,534985041]
private def vx6:Vec:=![2981228529212,165167337995,21658692954,641556946]
private def vx7:Vec:=![1614577591110,113673906740,15386827350,562667710]
private def vx8:Vec:=![2094334906200,131217741005,15954822158,562668777]
private def vx9:Vec:=![2094335024000,131217782355,15954821628,562668982]
private def vx10:Vec:=![2200799045002,130226976489,16988349610,534984840]
private def vx11:Vec:=![935473581459,110172410125,694643326,393372705]
private def vx12:Vec:=![1614577608278,113673908189,15954821594,562667710]
private def vx13:Vec:=![23136688578751,0,0,0]
private def vx14:Vec:=![2454321494000,131217782355,18031607080,555996936]
private def rt0:Nat×Nat:=(170456489,1530393)
private def rt1:Nat×Nat:=(202924386,1261313)
private def rt2:Nat×Nat:=(250671290,991514)
private def rt3:Nat×Nat:=(146945252,1799051)
private def rt4:Nat×Nat:=(129133709,2067441)
private def rt5:Nat×Nat:=(86442744,3161050)
private def rt6:Nat×Nat:=(327800896,720331)
private def rt7:Nat×Nat:=(329541245,717053)
private def rt8:Nat×Nat:=(115173309,2335649)
private def rt9:Nat×Nat:=(105315254,2570844)
private def rt10:Nat×Nat:=(123198242,2181473)
private def rt11:Nat×Nat:=(90837000,3005528)
private def rt12:Nat×Nat:=(103936890,2603729)
private def rt13:Nat×Nat:=(234059709,1085379)
private def rt14:Nat×Nat:=(95834784,2838743)
private def rt15:Nat×Nat:=(101301026,2680186)
private def rt16:Nat×Nat:=(235923778,1074846)
private def rt17:Nat×Nat:=(261406101,953771)
private def rt18:Nat×Nat:=(94698056,2871715)
private def rt19:Nat×Nat:=(93410852,2916326)
private def rt20:Nat×Nat:=(52610033,5281656)
private def rt21:Nat×Nat:=(122764142,2189813)
private def rt22:Nat×Nat:=(132073982,2023136)
private def rt23:Nat×Nat:=(244244503,1027829)
private def rt24:Nat×Nat:=(92227808,2957327)
private def rt25:Nat×Nat:=(144618621,1834109)
private def rt26:Nat×Nat:=(473490122,445920)
private def rt27:Nat×Nat:=(80009040,3426238)
private def rt28:Nat×Nat:=(235893982,1075015)
private def rt29:Nat×Nat:=(244771954,1024849)
private def rt30:Nat×Nat:=(129574098,2060805)
private def rt31:Nat×Nat:=(80404011,3407490)
private def rt32:Nat×Nat:=(94204032,2888837)
private def rt33:Nat×Nat:=(66755472,4136398)
private def rt34:Nat×Nat:=(55343022,5013976)
private def rt35:Nat×Nat:=(124459941,2157234)
private def rt36:Nat×Nat:=(125000259,2146853)
private def rt37:Nat×Nat:=(126533399,2117398)
private def rt38:Nat×Nat:=(136846035,1951229)
private def rt39:Nat×Nat:=(125297189,2141148)
private def rt40:Nat×Nat:=(126677223,2114635)
private def rt41:Nat×Nat:=(124250639,2161255)
private def rt42:Nat×Nat:=(138307928,1929201)
private def rt43:Nat×Nat:=(90120330,3030366)
private def rt44:Nat×Nat:=(110957952,2436220)
private def rt45:Nat×Nat:=(119253892,2257253)
private def rt46:Nat×Nat:=(116075611,2318314)
private def rt47:Nat×Nat:=(84835880,3226626)
private def rt48:Nat×Nat:=(143331600,1853503)
private def rt49:Nat×Nat:=(142077508,1872400)
private def rt50:Nat×Nat:=(156503456,1689831)
private def rt51:Nat×Nat:=(129704208,2058844)
private def rt52:Nat×Nat:=(135856678,1966137)
private def rt53:Nat×Nat:=(235233969,1078744)
private def rt54:Nat×Nat:=(145470540,1821272)
private def rt55:Nat×Nat:=(142647101,1863817)
private def rt56:Nat×Nat:=(90307416,3023882)
private def rt57:Nat×Nat:=(121917924,2206071)
private def rt58:Nat×Nat:=(132411168,2018055)
private def rt59:Nat×Nat:=(121854508,2207289)
private def rt60:Nat×Nat:=(149523924,1769585)
private def rt61:Nat×Nat:=(142077437,1872401)
private def rt62:Nat×Nat:=(139341378,1913629)
private def rt63:Nat×Nat:=(105776182,2559847)
private def rt64:Nat×Nat:=(134134760,1992083)
private def rt65:Nat×Nat:=(98599991,2758534)
private def rt66:Nat×Nat:=(75540385,3638343)
private def rt67:Nat×Nat:=(261880385,952103)
private def rt68:Nat×Nat:=(70394272,3913863)
private def rt69:Nat×Nat:=(103836563,2606639)
private def rt70:Nat×Nat:=(103098748,2628041)
private def rt71:Nat×Nat:=(107628802,2515647)
private def rt72:Nat×Nat:=(129282974,2065192)
private def rt73:Nat×Nat:=(158659646,1665193)
private def rt74:Nat×Nat:=(161159753,1636625)
private def rt75:Nat×Nat:=(109028623,2482250)
private def rt76:Nat×Nat:=(111335100,2427222)
private def rt77:Nat×Nat:=(93629165,2908760)
private def rt78:Nat×Nat:=(108190930,2502236)
private def rt79:Nat×Nat:=(115963591,2320466)
private def rt80:Nat×Nat:=(121621941,2211757)
private def rt81:Nat×Nat:=(110732831,2441591)
private def rt82:Nat×Nat:=(120813394,2227291)
private def rt83:Nat×Nat:=(120679666,2229861)
private def rt84:Nat×Nat:=(108221089,2501516)
private def rt85:Nat×Nat:=(136295091,1959531)
private def rt86:Nat×Nat:=(109536363,2470136)
private def rt87:Nat×Nat:=(86967603,3139630)
private def rt88:Nat×Nat:=(82272379,3331242)
private def rt89:Nat×Nat:=(182137383,1433587)
private def rt90:Nat×Nat:=(101509419,2674142)
private def rt91:Nat×Nat:=(102072511,2657808)
private def rt92:Nat×Nat:=(104380193,2593153)
private def rt93:Nat×Nat:=(74603474,3683946)
private def rt94:Nat×Nat:=(134744782,1982891)
private def rt95:Nat×Nat:=(130775883,2042696)
private def rt96:Nat×Nat:=(136589848,1955089)
private def rt97:Nat×Nat:=(101091662,2686259)
private def rt98:Nat×Nat:=(90139598,3029698)
private def rt99:Nat×Nat:=(85133761,3214469)
private def rt100:Nat×Nat:=(110205231,2454178)
private def rt101:Nat×Nat:=(97152036,2800534)
private def rt102:Nat×Nat:=(98359007,2765524)
private def rt103:Nat×Nat:=(93586901,2910225)
private def rt104:Nat×Nat:=(100714904,2697188)
private def rt105:Nat×Nat:=(93968489,2897000)
private def rt106:Nat×Nat:=(90851733,3005018)
private def rt107:Nat×Nat:=(92739868,2939580)
private def rt108:Nat×Nat:=(98097403,2773112)
private def rt109:Nat×Nat:=(93777485,2903620)
private def rt110:Nat×Nat:=(124978388,2147273)
private def rt111:Nat×Nat:=(50134267,5549324)
private def rt112:Nat×Nat:=(69394720,3972019)
private def rt113:Nat×Nat:=(96011658,2833612)
private def rt114:Nat×Nat:=(124477965,2156887)
private def rt115:Nat×Nat:=(167462783,1564601)
private def rt116:Nat×Nat:=(145083022,1827112)
private def rt117:Nat×Nat:=(143660527,1848546)
private def rt118:Nat×Nat:=(97323629,2795557)
private def rt119:Nat×Nat:=(133695581,1998701)
private def rt120:Nat×Nat:=(72802861,3782300)
private def rt121:Nat×Nat:=(119386861,2254698)
private def rt122:Nat×Nat:=(130765920,2042846)
private def rt123:Nat×Nat:=(130028105,2053964)
private def rt124:Nat×Nat:=(134558159,1985704)
private def rt125:Nat×Nat:=(156212332,1693158)
private def rt126:Nat×Nat:=(127263974,2103362)
private def rt127:Nat×Nat:=(134187230,1991293)
private def rt128:Nat×Nat:=(246161909,1016995)
private def rt129:Nat×Nat:=(249184580,999915)
private def rt130:Nat×Nat:=(166040642,1580852)
private def rt131:Nat×Nat:=(145001048,1828347)
private def rt132:Nat×Nat:=(245482831,1020832)
private def rt133:Nat×Nat:=(246757961,1013626)
private def rt134:Nat×Nat:=(253472452,981665)
private def rt135:Nat×Nat:=(244482474,1026484)
private def rt136:Nat×Nat:=(249487549,998203)
private def rt137:Nat×Nat:=(249465005,998330)
private def rt138:Nat×Nat:=(138062986,1932892)
private def rt139:Nat×Nat:=(235923033,1074850)
private def rt140:Nat×Nat:=(76494921,3593036)
private def rt141:Nat×Nat:=(237001415,1068757)
private def rt142:Nat×Nat:=(237148974,1067923)
private def rt143:Nat×Nat:=(240827348,1047138)
private def rt144:Nat×Nat:=(236446899,1071890)
private def rt145:Nat×Nat:=(237877489,1063807)
private def rt146:Nat×Nat:=(237173564,1067784)
private def rt147:Nat×Nat:=(236006863,1074377)
private def rt148:Nat×Nat:=(235898586,1074989)
private def rt149:Nat×Nat:=(236494254,1071623)
private def rt150:Nat×Nat:=(144785782,1831591)
private def rt151:Nat×Nat:=(237459992,1066166)
private def rt152:Nat×Nat:=(237550132,1065656)
private def rt153:Nat×Nat:=(241244963,1044778)
private def rt154:Nat×Nat:=(236603117,1071008)
private def rt155:Nat×Nat:=(239445841,1054944)
private def rt156:Nat×Nat:=(238570880,1059889)
private def rt157:Nat×Nat:=(237794046,1064278)
private def rt158:Nat×Nat:=(235963234,1074623)
private def rt159:Nat×Nat:=(237029831,1068596)
private def rt160:Nat×Nat:=(237164383,1067836)
private def rt161:Nat×Nat:=(241785522,1041724)
private def rt162:Nat×Nat:=(236430806,1071981)
private def rt163:Nat×Nat:=(239007793,1057420)
private def rt164:Nat×Nat:=(237553576,1065637)
private def rt165:Nat×Nat:=(235960866,1074637)
private def rt166:Nat×Nat:=(262802512,948861)
private def rt167:Nat×Nat:=(261522881,953360)
private def rt168:Nat×Nat:=(261409210,953760)
private def rt169:Nat×Nat:=(129955419,2055059)
private def rt170:Nat×Nat:=(136028540,1963547)
private def rt171:Nat×Nat:=(142950813,1859240)
private def rt172:Nat×Nat:=(129882776,2056154)
private def rt173:Nat×Nat:=(135978843,1964296)
private def rt174:Nat×Nat:=(136195674,1961029)
private def rt175:Nat×Nat:=(147564445,1791976)
private def rt176:Nat×Nat:=(266212802,936871)
private def rt177:Nat×Nat:=(262115245,951278)
private def rt178:Nat×Nat:=(265388455,939769)
private def rt179:Nat×Nat:=(153293222,1726514)
private def rt180:Nat×Nat:=(139989369,1903864)
private def rt181:Nat×Nat:=(120600774,2231376)
private def rt182:Nat×Nat:=(320280657,746772)
private def rt183:Nat×Nat:=(319159888,750712)
private def rt184:Nat×Nat:=(324072326,733440)
private def rt185:Nat×Nat:=(330870164,714550)
private def rt186:Nat×Nat:=(143589300,1849620)
private def rt187:Nat×Nat:=(79052565,3471637)
private def rt188:Nat×Nat:=(86201979,3170875)
private def rt189:Nat×Nat:=(96630871,2815651)
private def rt190:Nat×Nat:=(146149355,1811044)
private def rt191:Nat×Nat:=(94643894,2873592)
private def rt192:Nat×Nat:=(95149437,2858622)
private def rt193:Nat×Nat:=(98231651,2769218)
private def rt194:Nat×Nat:=(111350367,2426857)
private def rt195:Nat×Nat:=(96155185,2829449)
private def rt196:Nat×Nat:=(107659996,2514903)
private def rt197:Nat×Nat:=(103741401,2609400)
private def rt198:Nat×Nat:=(114012193,2363351)
private def rt199:Nat×Nat:=(136775965,1952285)
private def rt200:Nat×Nat:=(91758146,2973604)
private def rt201:Nat×Nat:=(118687504,2268134)
private def rt202:Nat×Nat:=(105857356,2557911)
private def rt203:Nat×Nat:=(148385094,1782598)
private def rt204:Nat×Nat:=(146949696,1799000)
private def rt205:Nat×Nat:=(141478980,1881419)
private def rt206:Nat×Nat:=(146949766,1798999)
private def rt207:Nat×Nat:=(92225368,2957411)
private def rt208:Nat×Nat:=(108652255,2491229)
private def rt209:Nat×Nat:=(148334674,1783174)
private def rt210:Nat×Nat:=(136871022,1950853)
private def rt211:Nat×Nat:=(134239718,1990502)
private def rt212:Nat×Nat:=(135122309,1977203)
private def rt213:Nat×Nat:=(137592614,1939979)
private def rt214:Nat×Nat:=(135883716,1965730)
private def rt215:Nat×Nat:=(140441065,1897058)
private def rt216:Nat×Nat:=(140441136,1897057)
private def rt217:Nat×Nat:=(143869703,1845394)
private def rt218:Nat×Nat:=(263480067,946479)
private def rt219:Nat×Nat:=(144866191,1830379)
private def rt220:Nat×Nat:=(128653162,2076673)
private def rt221:Nat×Nat:=(135137622,1976972)
private def rt222:Nat×Nat:=(94992052,2863188)
private def rt223:Nat×Nat:=(110144657,2455623)
private def rt224:Nat×Nat:=(111651473,2419674)
private def rt225:Nat×Nat:=(94597081,2875215)
private def rt226:Nat×Nat:=(112784731,2392636)
private def rt227:Nat×Nat:=(113847807,2367273)
private def rt228:Nat×Nat:=(130199718,2051378)
private def rt229:Nat×Nat:=(118351385,2274592)
private def rt230:Nat×Nat:=(118639336,2269060)
private def rt231:Nat×Nat:=(129454218,2062611)
private def rt232:Nat×Nat:=(118261199,2276324)
private def rt233:Nat×Nat:=(129504482,2061854)
private def rt234:Nat×Nat:=(118679244,2268293)
private def rt235:Nat×Nat:=(125730622,2132821)
private def rt236:Nat×Nat:=(149683767,1767759)
private def rt237:Nat×Nat:=(113396066,2378051)
private def rt238:Nat×Nat:=(115692929,2325666)
private def rt239:Nat×Nat:=(122925039,2186722)
private def rt240:Nat×Nat:=(108539228,2493926)
private def rt241:Nat×Nat:=(112122899,2408426)
private def rt242:Nat×Nat:=(114452358,2352850)
private def rt243:Nat×Nat:=(123393927,2177714)
private def rt244:Nat×Nat:=(109375959,2473963)
private def rt245:Nat×Nat:=(119188780,2258504)
private def rt246:Nat×Nat:=(115369501,2331880)
private def rt247:Nat×Nat:=(112578436,2397558)
private def rt248:Nat×Nat:=(254500300,978051)
private def rt249:Nat×Nat:=(139838535,1906137)
private def rt250:Nat×Nat:=(102698809,2639642)
private def rt251:Nat×Nat:=(97345913,2794910)
private def rt252:Nat×Nat:=(98707841,2755406)
private def rt253:Nat×Nat:=(107011295,2530380)
private def rt254:Nat×Nat:=(142352990,1868249)
private def rt255:Nat×Nat:=(101417317,2676813)
private def rt256:Nat×Nat:=(136230064,1960511)
private def rt257:Nat×Nat:=(136230135,1960510)
private def rt258:Nat×Nat:=(71771340,3838644)
private def rt259:Nat×Nat:=(99365923,2736317)
private def rt260:Nat×Nat:=(92277217,2955615)
private def rt261:Nat×Nat:=(94654907,2873211)
private def rt262:Nat×Nat:=(101309885,2679929)
private def rt263:Nat×Nat:=(134598454,1985096)
private def rt264:Nat×Nat:=(96706131,2813468)
private def rt265:Nat×Nat:=(70416548,3912646)
private def rt266:Nat×Nat:=(98487424,2761799)
private def rt267:Nat×Nat:=(92017873,2964603)
private def rt268:Nat×Nat:=(92255978,2956351)
private def rt269:Nat×Nat:=(92537911,2946580)
private def rt270:Nat×Nat:=(95936943,2835780)
private def rt271:Nat×Nat:=(141887898,1875257)
private def rt272:Nat×Nat:=(128282213,2083800)
private def rt273:Nat×Nat:=(94591906,2875394)
private def rt274:Nat×Nat:=(72714288,3787138)
private def rt275:Nat×Nat:=(89431648,3054234)
private def rt276:Nat×Nat:=(90396002,3020812)
private def rt277:Nat×Nat:=(94348144,2883842)
private def rt278:Nat×Nat:=(136054140,1963162)
private def rt279:Nat×Nat:=(93204572,2923475)
private def rt280:Nat×Nat:=(96295356,2825383)
private def rt281:Nat×Nat:=(156778406,1686690)
private def rt282:Nat×Nat:=(75056115,3661329)
private def rt283:Nat×Nat:=(88046586,3102236)
private def rt284:Nat×Nat:=(89824118,3040632)
private def rt285:Nat×Nat:=(146432860,1806772)
private def rt286:Nat×Nat:=(93050043,2928831)
private def rt287:Nat×Nat:=(145081092,1827141)
private def rt288:Nat×Nat:=(144758519,1832001)
private def rt289:Nat×Nat:=(74761624,3675307)
private def rt290:Nat×Nat:=(81937195,3344921)
private def rt291:Nat×Nat:=(158903985,1662401)
private def rt292:Nat×Nat:=(93570719,2910786)
private def rt293:Nat×Nat:=(94656570,2873153)
private def rt294:Nat×Nat:=(103798622,2607740)
private def rt295:Nat×Nat:=(139165457,1916279)
private def rt296:Nat×Nat:=(97343939,2794968)
private def rt297:Nat×Nat:=(117492768,2291088)
private def rt298:Nat×Nat:=(106952758,2531776)
private def rt299:Nat×Nat:=(133296020,2004722)
private def rt300:Nat×Nat:=(144203887,1840359)
private def rt301:Nat×Nat:=(88388888,3090373)
private def rt302:Nat×Nat:=(90009733,3034199)
private def rt303:Nat×Nat:=(102705350,2639452)
private def rt304:Nat×Nat:=(145677165,1818159)
private def rt305:Nat×Nat:=(94359701,2883442)
private def rt306:Nat×Nat:=(112215926,2406207)
private def rt307:Nat×Nat:=(94169884,2890020)
private def rt308:Nat×Nat:=(99981771,2718453)
private def rt309:Nat×Nat:=(177338742,1473356)
private def rt310:Nat×Nat:=(92111336,2961363)
private def rt311:Nat×Nat:=(94016557,2895334)
private def rt312:Nat×Nat:=(101058011,2687235)
private def rt313:Nat×Nat:=(137207251,1945786)
private def rt314:Nat×Nat:=(95842316,2838524)
private def rt315:Nat×Nat:=(95538318,2847342)
private def rt316:Nat×Nat:=(105176274,2574160)
private def rt317:Nat×Nat:=(71870486,3833229)
private def rt318:Nat×Nat:=(99965821,2718916)
private def rt319:Nat×Nat:=(91876327,2969508)
private def rt320:Nat×Nat:=(93865763,2900560)
private def rt321:Nat×Nat:=(99377418,2735983)
private def rt322:Nat×Nat:=(96899276,2807866)
private def rt323:Nat×Nat:=(154847651,1708752)
private def rt324:Nat×Nat:=(53521368,5192396)
private def rt325:Nat×Nat:=(72781821,3783449)
private def rt326:Nat×Nat:=(100277258,2709882)
private def rt327:Nat×Nat:=(96794804,2810896)
private def rt328:Nat×Nat:=(98198374,2770183)
private def rt329:Nat×Nat:=(106906355,2532883)
private def rt330:Nat×Nat:=(144034383,1842913)
private def rt331:Nat×Nat:=(101135262,2684995)
private def rt332:Nat×Nat:=(92281537,2955465)
private def rt333:Nat×Nat:=(94921236,2865242)
private def rt334:Nat×Nat:=(97070514,2802899)
private def rt335:Nat×Nat:=(130954451,2040005)
private def rt336:Nat×Nat:=(136712013,1953249)
private def rt337:Nat×Nat:=(97432105,2792410)
private def rt338:Nat×Nat:=(99452197,2733814)
private def rt339:Nat×Nat:=(106746724,2536692)
private def rt340:Nat×Nat:=(144783342,1831627)
private def rt341:Nat×Nat:=(101611519,2671180)
private def rt342:Nat×Nat:=(103762544,2608786)
private def rt343:Nat×Nat:=(114757302,2345574)
private def rt344:Nat×Nat:=(242477030,1037816)
private def rt345:Nat×Nat:=(175314452,1490132)
private def rt346:Nat×Nat:=(119154725,2259158)
private def rt347:Nat×Nat:=(135581613,1970282)
private def rt348:Nat×Nat:=(175264032,1490550)
private def rt349:Nat×Nat:=(130626597,2044945)
private def rt350:Nat×Nat:=(113658067,2371800)
private def rt351:Nat×Nat:=(121600226,2212175)
private def rt352:Nat×Nat:=(247008273,1012212)
private def rt353:Nat×Nat:=(120025119,2242436)
private def rt354:Nat×Nat:=(60836826,4551572)
private def rt355:Nat×Nat:=(99764179,2724765)
private def rt356:Nat×Nat:=(64657282,4274447)
private def rt357:Nat×Nat:=(110997158,2435284)
private def rt358:Nat×Nat:=(106029211,2553810)
private def rt359:Nat×Nat:=(103327192,2621414)
private def rt360:Nat×Nat:=(125984562,2127942)
private def rt361:Nat×Nat:=(66025093,4181887)
private def rt362:Nat×Nat:=(111381069,2426125)
private def rt363:Nat×Nat:=(108272236,2500296)
private def rt364:Nat×Nat:=(102638660,2641386)
private def rt365:Nat×Nat:=(103684575,2611048)
private def rt366:Nat×Nat:=(325193094,729500)
private def rt367:Nat×Nat:=(126796246,2112348)
private def rt368:Nat×Nat:=(144281992,1839182)
private def rt369:Nat×Nat:=(48790017,5709005)
private def rt370:Nat×Nat:=(138403599,1927759)
private def rt371:Nat×Nat:=(137729558,1937916)
private def rt372:Nat×Nat:=(138403670,1927758)
private def rt373:Nat×Nat:=(142981483,1858778)
private def rt374:Nat×Nat:=(142981554,1858777)
private def rt375:Nat×Nat:=(145425029,1821958)
private def rt376:Nat×Nat:=(139848342,1905989)
private def rt377:Nat×Nat:=(145425100,1821957)
private def rt378:Nat×Nat:=(147203884,1796096)
private def rt379:Nat×Nat:=(139801597,1906694)
private def rt380:Nat×Nat:=(147203955,1796095)
private def rt381:Nat×Nat:=(132786713,2012396)
private def rt382:Nat×Nat:=(143780598,1846737)
private def rt383:Nat×Nat:=(140088605,1902369)
private def rt384:Nat×Nat:=(143780669,1846736)
private def rt385:Nat×Nat:=(180764007,1444969)
private def rt386:Nat×Nat:=(139859300,1905824)
private def rt387:Nat×Nat:=(92811299,2937105)
private def rt388:Nat×Nat:=(152197996,1739029)
private def rt389:Nat×Nat:=(146907655,1799618)
private def rt390:Nat×Nat:=(141460535,1881696)
private def rt391:Nat×Nat:=(146907726,1799617)
private def rt392:Nat×Nat:=(67426639,4094596)
private def rt393:Nat×Nat:=(130636311,2044799)
private def rt394:Nat×Nat:=(136494362,1956528)
private def rt395:Nat×Nat:=(152895165,1731063)
private def rt396:Nat×Nat:=(248675046,1002794)
private def rt397:Nat×Nat:=(133445060,2002476)
private def rt398:Nat×Nat:=(138415924,1927574)
private def rt399:Nat×Nat:=(288686360,857855)
private def rt400:Nat×Nat:=(118351361,2274592)
private def rt401:Nat×Nat:=(167112317,1568606)
private def rt402:Nat×Nat:=(145734218,1817299)
private def rt403:Nat×Nat:=(237649808,1065093)
private def rt404:Nat×Nat:=(108136828,2503527)
private def rt405:Nat×Nat:=(243052032,1034567)
private def rt406:Nat×Nat:=(219745677,1166262)
private def rt407:Nat×Nat:=(157564952,1677702)
private def rt408:Nat×Nat:=(154836130,1708884)
private def rt409:Nat×Nat:=(178484709,1463859)
private def rt410:Nat×Nat:=(159118676,1659948)
private def rt411:Nat×Nat:=(144932659,1829377)
private def rt412:Nat×Nat:=(151303234,1749253)
private def rt413:Nat×Nat:=(171811079,1519167)
private def rt414:Nat×Nat:=(178410417,1464474)
private def rt415:Nat×Nat:=(145599361,1819331)
private def rt416:Nat×Nat:=(144864323,1830407)
private def rt417:Nat×Nat:=(141742060,1877454)
private def rt418:Nat×Nat:=(144375846,1837768)
private def rt419:Nat×Nat:=(141012795,1888443)
private def rt420:Nat×Nat:=(142620191,1864222)
private def rt421:Nat×Nat:=(145715698,1817578)
private def rt422:Nat×Nat:=(144786342,1831582)
private def rt423:Nat×Nat:=(143013106,1858302)
private def rt424:Nat×Nat:=(145820687,1815996)
private def rt425:Nat×Nat:=(144858168,1830500)
private def rt426:Nat×Nat:=(143169846,1855940)
private def rt427:Nat×Nat:=(146118588,1811507)
private def rt428:Nat×Nat:=(143614593,1849238)
private def rt429:Nat×Nat:=(148122416,1785600)
private def rt430:Nat×Nat:=(146606174,1804160)
private def rt431:Nat×Nat:=(145878382,1815127)
private def rt432:Nat×Nat:=(144897640,1829905)
private def rt433:Nat×Nat:=(143255982,1854642)
private def rt434:Nat×Nat:=(146146534,1811086)
private def rt435:Nat×Nat:=(143656315,1848610)
private def rt436:Nat×Nat:=(145675029,1818191)
private def rt437:Nat×Nat:=(142952390,1859217)
private def rt438:Nat×Nat:=(103013218,2630522)
private def rt439:Nat×Nat:=(130572948,2045754)
private def rt440:Nat×Nat:=(136451013,1957181)
private def rt441:Nat×Nat:=(329978355,716230)

namespace pk1_4_0_0_0_v
private def lg : Ledger := ⟨vx1,![1001688429104,105414315327,1181115295,345725720],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,14108249082,2964312698,213495728],
vx0,
![3818910231913,40359039085,25092729621,0],
vx0,
![0,42596597388,13268585025,0],
![0,126855880215,0,706526354],
![0,0,1700986397,0],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,1526243272],
![0,0,171839895990,0],
vx0,
![26303909617180,868980259788,0,0],
vx0,
![16769411498910,198279808452,0,0],
![22142733992091,147779081074,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3622665750907,137372648858,26615283056,314987077]
  | some i => match i.val with
    | 1 => ![339162340583,51041087985,8669967154,546763012]
    | 3 => ![805804793802,58026367414,12098327616,310017478]
    | 4 => ![1486498354423,51596688630,19235937769,385046874]
    | 5 => vx5
    | 7 => vx5
    | 9 => ![2358496859906,130329835365,21978362638,497494790]
    | 10 => vx5
    | 12 => ![2391493650907,130491863888,19892750554,490463078]
    | 13 => ![2200798952906,130226949843,16578821642,534985041]
    | 15 => ![2592669752407,131017546312,20716072082,450408450]
    | 16 => ![3448928317906,136988119274,25338856656,332549132]
    | 17 => vx5
    | 18 => ![2457138801067,130051292284,19035223506,476473524]
    | 23 => ![3208057956906,134265440360,23569212630,359214600]
    | 24 => ![2952291146906,132042896294,21690126935,392898252]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(197021595,1310233),rt3,rt0,rt3,(134946289,1979855),(99505820,2732259),rt3,(79107325,3469038),rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt1,rt0,rt0,rt4,(245535105,1020536),(98363599,2765391),rt6,(245057255,1023236),rt186,rt48] [rt34,rt34,rt34,rt34,rt34,rt34,(56705182,4893732),(56705182,4893732),(212966855,1204567),(212966855,1204567),rt1,rt187,rt187,rt187,(218208617,1174948),rt187,rt187,rt187,rt1,rt187,rt187,rt249,rt249,rt186,rt48],
quote90 11937 58025571617 8107613532 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,rt1,rt1,(201203627,1275574),rt0,(134135725,1992069),(203046899,1260621),(100270044,2710092),rt0,rt1,rt0,rt3,rt3,rt1,rt3,rt2,rt0,rt0,rt0,rt2,(107259478,2524458),rt2,(248795925,1002111),(144978488,1828687),rt368] [rt93,rt93,rt93,rt93,rt93,rt93,(71874919,3832986),(71874919,3832986),(232227308,1095734),rt1,(237943128,1063436),rt188,rt188,rt188,(237943128,1063436),rt188,rt188,rt188,(237943128,1063436),rt188,rt188,(141912501,1874886),(141912501,1874886),(144978488,1828687),rt368],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt1,rt2,rt0,rt1,rt0,(206232797,1242619),rt1,(144329366,1838468),rt1,rt0,rt1,rt3,rt3,rt0,rt0,rt4,rt1,rt0,rt0,(245943626,1018228),(120235949,2238385),rt6,(256579578,970741),(147004905,1798369),(145668333,1818292)] [rt250,rt250,rt250,rt250,rt250,rt250,(103457265,2617641),(103457265,2617641),rt2,rt0,rt2,rt189,rt189,rt189,rt2,rt189,rt189,rt189,rt2,rt189,rt189,(144937806,1829300),(144937806,1829300),(147004905,1798369),(145668333,1818292)],
quote90 11937 130226130031 4538424688 137361116 1943468 0 0 0 0 0 0 [rt0,rt1,rt4,rt4,rt87,rt3,rt0,rt229,rt8,rt3,rt0,rt0,rt3,rt0,rt8,rt3,rt0,rt8,rt4,rt3,rt343,rt2,rt1,rt186,rt116] [rt11,rt11,rt11,rt11,rt11,rt11,rt47,rt47,rt3,rt0,rt0,rt24,rt24,rt24,rt2,rt24,rt24,rt24,rt3,rt24,rt24,rt117,rt117,rt186,rt116],
quote90 11937 130226130031 4821422952 137361116 1943468 0 0 0 0 0 0 [rt3,rt1,rt3,rt3,rt0,(163723373,1607331),rt1,rt229,rt0,rt1,rt3,rt2,rt0,rt2,rt1,rt3,rt0,rt0,rt0,(226249607,1129511),rt343,(365047511,650175),(251990229,986876),rt190,rt116] [rt11,rt11,rt11,rt11,rt11,rt11,rt47,rt47,(248460833,1004004),(248460833,1004004),(254576210,977784),rt24,rt24,rt24,rt1,rt24,rt24,rt24,rt1,rt24,rt24,rt117,rt117,rt190,rt116],
quote90 11937 130329033222 4405693706 186257240 1399443 0 0 0 0 0 0 [rt1,rt2,rt3,rt0,rt0,rt1,rt8,(153967080,1718814),rt0,rt6,rt0,rt2,rt0,rt2,rt2,rt3,rt2,rt3,rt2,(226325270,1129084),(117763592,2285884),rt2,rt2,(146618820,1803970),(145404199,1822272)] [rt251,rt251,rt251,rt251,rt251,rt251,(99741892,2725411),(99741892,2725411),(254969746,976401),rt2,rt2,rt191,rt191,rt191,rt2,rt191,rt191,rt191,(261245327,954336),rt191,rt191,(144361406,1837985),(144361406,1837985),(146618820,1803970),(145404199,1822272)],
quote90 11937 130226130031 4939639164 137361116 1943468 0 0 0 0 0 0 [rt4,rt0,rt3,rt0,rt1,rt3,rt3,rt229,rt0,rt3,rt0,rt8,rt3,rt3,rt1,rt0,rt3,rt3,rt0,rt0,rt343,rt0,rt1,rt190,rt116] [rt11,rt11,rt11,rt11,rt11,rt11,rt47,rt47,rt1,rt3,rt3,rt24,rt24,rt24,rt3,rt24,rt24,rt24,rt3,rt24,rt24,rt117,rt117,rt190,rt116],
quote90 11937 130491062733 4192061175 168582559 1551806 0 0 0 0 0 0 [rt0,rt1,rt0,rt4,rt3,(200936810,1277785),rt3,(141092930,1887236),rt1,rt0,(315558610,763374),rt0,rt2,rt0,rt3,rt0,rt0,rt2,rt1,(226444409,1128411),(118392629,2273799),rt2,(256007820,972751),(146717051,1802490),(145471402,1821259)] [rt252,rt252,rt252,rt252,rt252,rt252,(101137341,2684934),(101137341,2684934),rt0,rt1,rt2,rt192,rt192,rt192,rt0,rt192,rt192,rt192,rt2,rt192,rt192,(144508059,1835775),(144508059,1835775),(146717051,1802490),(145471402,1821259)],
quote90 11937 130226130031 5051130818 140498418 1896194 0 0 0 0 0 0 [rt1,rt4,rt8,rt4,rt4,rt115,rt8,(120636580,2230688),rt12,rt1,rt4,rt4,rt0,rt8,rt0,rt18,rt4,rt0,rt1,(226249607,1129511),rt343,rt1,rt0,rt190,rt116] [rt11,rt11,rt11,rt11,rt11,rt11,(86473940,3159777),(86473940,3159777),rt12,rt3,rt12,rt24,rt24,rt24,rt18,rt24,rt24,rt24,rt12,rt24,rt24,rt117,rt117,rt190,rt116],
quote90 11937 131016745385 4099820873 170456489 1530393 0 0 0 0 0 0 [rt4,rt0,rt12,rt8,rt0,rt0,rt1,(146175163,1810655),rt0,rt0,rt1,rt0,rt12,rt0,rt8,rt0,rt4,rt4,rt12,rt3,(122227769,2200118),rt2,rt1,(147315950,1794815),(145881129,1815086)] [rt253,rt253,rt253,rt253,rt253,rt253,(104780358,2583606),(104780358,2583606),rt1,rt0,rt0,rt193,rt193,rt193,rt0,rt193,rt193,rt193,rt3,rt193,rt193,(145402175,1822303),(145402175,1822303),(147315950,1794815),(145881129,1815086)],
quote90 11937 136987327873 879623702 214736002 1194570 0 0 0 0 0 0 [rt2,rt6,rt1,rt1,rt2,rt2,rt1,(174710870,1495134),rt3,rt1,rt1,rt0,rt0,rt1,rt0,rt2,rt0,rt3,rt0,rt1,(138551137,1925536),rt6,(261946867,951870),(149865021,1765687),(147625037,1791283)] [rt254,rt254,rt254,rt254,rt254,rt254,(125235157,2142340),(125235157,2142340),rt1,rt2,rt1,rt194,rt194,rt194,rt2,rt194,rt194,rt194,(302501975,809280),rt194,rt194,(149207768,1773198),(149207768,1773198),(149865021,1765687),(147625037,1791283)],
quote90 11937 130226130031 4882305065 137361116 1943468 0 0 0 0 0 0 [rt1,rt0,rt0,rt4,rt18,(163723373,1607331),rt1,rt229,rt4,rt4,rt8,rt3,rt3,rt0,rt0,rt3,rt0,rt3,rt3,rt1,rt343,rt3,(251990229,986876),rt190,rt116] [rt11,rt11,rt11,rt11,rt11,rt11,rt47,rt47,rt8,rt8,rt1,rt24,rt24,rt24,rt0,rt24,rt24,rt24,rt4,rt24,rt24,rt117,rt117,rt190,rt116],
quote90 11937 130050488176 4855972534 161315381 1634847 0 0 0 0 0 0 [rt0,rt1,rt3,rt3,rt4,(192274921,1349571),rt0,(135799553,1966998),rt2,rt2,rt0,rt2,rt3,rt1,rt2,rt1,rt0,rt1,rt1,rt1,(119644063,2249757),rt2,(255072676,976039),(146912476,1799545),(145605099,1819245)] [rt255,rt255,rt255,rt255,rt255,rt255,(97342974,2794996),(97342974,2794996),rt2,rt0,rt2,rt195,rt195,rt195,rt2,rt195,rt195,rt195,rt2,rt195,rt195,(144799815,1831379),(144799815,1831379),(146912476,1799545),(145605099,1819245)],
quote90 11937 134264651447 1671147769 199739017 1287712 0 0 0 0 0 0 [rt6,rt1,rt0,rt0,rt2,rt1,rt0,(163787140,1606602),rt1,rt0,rt1,rt3,rt0,rt0,rt1,rt1,rt1,rt0,rt4,rt1,(133959280,1994728),rt2,(260017048,958655),(149147953,1773881),(147134466,1796889)] [rt58,rt58,rt58,rt58,rt58,rt58,(117404872,2292776),(117404872,2292776),rt2,rt1,rt1,rt196,rt196,rt196,rt1,rt196,rt196,rt196,rt1,rt196,rt196,(148137233,1785431),(148137233,1785431),(149147953,1773881),(147134466,1796889)],
quote90 11937 132041874773 421913757 183814564 1419687 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt2,(219092129,1169955),rt1,(152187847,1739145),rt2,rt3,rt0,rt1,rt3,rt0,rt4,rt2,rt0,rt0,rt0,rt1,(129083446,2068406),rt2,(257967881,965859),(148386538,1782582),(146613556,1804049)] [rt59,rt59,rt59,rt59,rt59,rt59,(109090335,2480778),(109090335,2480778),(258102138,965387),rt1,(257102070,968904),rt197,rt197,rt197,(286357154,866044),rt197,rt197,rt197,rt2,rt197,rt197,(147000492,1798420),(147000492,1798420),(148386538,1782582),(146613556,1804049)],
quote90 11937 137371834963 4782992581 225553174 1133447 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt3,rt1,rt0,(182590044,1429835),rt3,rt0,rt1,rt3,rt0,rt2,rt1,rt0,rt1,rt0,rt3,rt1,(141863196,1875629),rt6,(263338826,946975),(150382235,1759777),(147978881,1787240)] [rt60,rt60,rt60,rt60,rt60,rt60,(126340980,2121095),(126340980,2121095),rt2,rt1,rt2,rt198,rt198,rt198,rt2,rt198,rt198,rt198,rt2,rt198,rt198,(149979935,1764374),(149979935,1764374),(150382235,1759777),(147978881,1787240)]]
private theorem success : checkAll pk1_4_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨43245445715468752,61716441426406072,57072437386209592,69301108411345520,51905109427871992,65625795566446240,63832792096510432,71311153549283288⟩,⟨43245444342856920,58318260139680672,52647798678960688,64256762288726176,49044326293126936,61521353984798152,57581816708630528,66594992213243448⟩,⟨28917469249107944,46006982936376840,49329320361021464,56657932400298072,41942641590869080,53525201813903856,52752306252293168,59112309583795408⟩,⟨28917465168353088,44238064280974848,49329316280266608,55899352687407568,41942637510114224,52326301148659432,52752302171538312,58453989368727168⟩,⟨25920112128906004,42067718400042216,47473689110644216,53902322731010328,39127024702904608,50116068047666968,51328742651103936,56789436477280368⟩,⟨25836130726363476,41450887246118752,43162971683117960,51535399833638088,37626237151953424,49201480829258272,48237780513561872,55009378836708504⟩,⟨23206268160809248,38544997762544664,43162967381471360,49977297916535952,36719301586799920,46393312982972912,47847406301881128,53459043713793096⟩,⟨23206267873762312,38544997475497728,40668379691841656,48548260110240104,35593215180920432,45739286427556960,45974058489315088,52240196504130832⟩,⟨17600131782709710,36081415725081440,38173787420820816,46922073253093448,30663922982882064,43969621681051520,43231645799479536,50390431713232200⟩,⟨17600131424231694,33999017175913652,38173787062342800,45936350547317112,30663922624404048,42470387666441728,43231645441001520,49583807589824304⟩,⟨17600131277810350,33999017029492308,38173786915921456,45936350400895768,30663922477982704,42470387520020384,43231645294580176,49583807443402960⟩,⟨16279940562942238,31968674411896776,38173782534248456,44975266730606896,30492715478816724,41008630323618912,43231640912907176,48797344890923328⟩,⟨16279938324653782,31968672173608320,34524806634075628,37424158847417544,29439915098611644,40339001721499192,40620804598453416,47151688413475440⟩,⟨16279937885320486,21243529874142864,27071500930739008,31960417180454300,24175923949695204,31744170756471428,32517669387805652,37406585637520944⟩,⟨3435885500,6888950338663419,11235580325958542,18124527228736460,14226217919633626,21190113458995996,25461794809706668,32425690349069036⟩]
private theorem credit : claim92 pk1_4_0_0_0 mn introIndices startCap (flat92 72507197507643968) qs92 = true := by decide +kernel
private theorem amount : price pk1_4_0_0_0 lg 72507197507643968 ≤ 135611350636178458 := by decide +kernel
theorem cert : Cert pk1_4_0_0_0 vx1 135611350636178458 := approve _ lg mn tickets _ success 72507197507643968 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_4_0_0_0 135611350636178458 ≤ 139976003873561258 := by decide +kernel
end pk1_4_0_0_0_v
namespace pk2_9_8_8_0_v
private def lg : Ledger := ⟨vx1,![1382448424409,149318783889,3837587259,586396785],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![837718457296,10057103055,6086034826,0],
![0,0,24070410105,0],
vx0,
![0,90997697105,0,765005155],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,54658245620,20190340885,1584692556],
![64597670102492,897488703259,150346047817,0],
vx0,
![0,385757166042,0,1268],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791111212,168025949338,29283778082,465743142]
  | some i => match i.val with
    | 1 => ![339162335075,51041087759,8669967047,546762869]
    | 3 => ![807376620075,56765299641,12071549809,298137281]
    | 4 => ![1471964133803,52578385776,19235937873,354778694]
    | 5 => vx3
    | 7 => vx3
    | 9 => ![3230147853212,175760661472,26897674614,589101442]
    | 10 => vx3
    | 12 => ![3207196058212,182168415430,29681582600,593938294]
    | 13 => vx3
    | 15 => ![3293010661556,178790812859,28214141477,578088914]
    | 16 => ![4615963548740,191080534243,33535063227,417165542]
    | 17 => vx3
    | 18 => ![3348116986212,170497070252,24324140586,568537250]
    | 23 => ![4030791111212,181252785413,29283778082,465743142]
    | 24 => ![4021734797668,181101371757,29217984122,466734420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(201734693,1271173),rt1,(189508344,1372499),rt3,(126338870,2121135),(156344382,1691649),(77207073,3559234),rt2,rt6,(219917484,1165292),rt2,rt0,rt2,rt2,rt1,rt1,rt3,rt0,(100385834,2706733),rt369,rt1,(232497599,1094206),rt256,rt199] [rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt88,rt88,rt88,rt27,rt27,rt27,rt88,rt27,rt27,rt27,rt88,rt27,rt27,rt257,rt257,rt256,rt199],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt4,rt1,rt0,(241047473,1045894),rt3,(160698289,1641898),rt4,(98204496,2770006),rt0,rt0,rt1,rt3,rt4,rt1,rt4,rt1,rt0,rt1,rt1,(108389557,2497497),(57715865,4804513),rt2,(236207068,1073245),rt370,rt371] [rt68,rt68,rt68,rt68,rt68,rt68,rt68,rt68,rt118,rt118,rt118,rt77,rt77,rt77,rt118,rt77,rt77,rt77,rt118,rt77,(94646225,2873512),rt372,rt372,rt370,rt371],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt1,rt1,rt1,rt2,(316075642,761556),(233065848,1090995),rt2,(142429115,1867102),rt0,rt3,rt2,rt1,rt1,rt0,rt1,rt0,rt1,rt2,rt2,(125246942,2142114),(70385291,3914354),rt1,(244019923,1029098),rt373,(139083097,1917520)] [rt200,rt200,rt200,rt200,rt200,rt200,rt200,rt200,rt201,rt201,rt201,rt78,rt78,rt78,rt201,rt78,rt78,rt78,rt201,rt78,(115422373,2330864),rt374,rt374,rt373,(139083097,1917520)],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt18,rt0,rt0,rt2,rt3,rt1,rt3,rt119,rt4,rt0,rt1,rt3,rt3,rt3,rt3,rt12,rt4,rt87,rt18,rt57,rt120,rt1,rt1,rt61,rt62] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt21,rt21,rt21,rt9,rt9,rt9,rt21,rt9,rt9,rt9,rt21,rt9,rt121,rt49,rt49,rt61,rt62],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt1,rt2,rt3,rt1,(296694375,829699),(218774610,1171750),rt1,rt119,rt1,rt0,rt2,rt2,rt0,rt1,rt0,rt4,rt2,rt0,rt0,rt57,rt120,rt1,rt344,rt61,rt62] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt21,rt21,rt21,rt9,rt9,rt9,rt21,rt9,rt9,rt9,rt21,rt9,rt121,rt49,rt49,rt61,rt62],
quote90 11937 175759869970 2748972219 227946321 1119924 0 0 0 0 0 0 [rt4,rt6,rt0,rt2,rt6,rt2,rt1,(166034974,1580917),rt3,rt1,rt2,rt1,rt3,rt2,rt1,rt0,rt2,rt0,rt2,(134244940,1990423),(77548159,3543044),rt2,(248190206,1005533),rt375,rt376] [rt69,rt69,rt69,rt69,rt69,rt69,rt69,rt69,rt122,rt122,rt122,rt79,rt79,rt79,rt122,rt79,rt79,rt79,rt122,rt79,(127168508,2105196),rt377,rt377,rt375,rt376],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt87,rt1,rt8,rt4,rt1,rt1,rt4,rt119,rt0,rt8,rt1,rt4,rt3,rt0,rt0,rt1,rt3,rt0,rt1,rt57,rt120,rt0,rt344,rt61,rt62] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt21,rt21,rt21,rt9,rt9,rt9,rt21,rt9,rt9,rt9,rt21,rt9,rt121,rt49,rt49,rt61,rt62],
quote90 11937 182167633840 2228154046 251538765 988464 0 0 0 0 0 0 [rt0,rt1,rt6,rt1,rt0,rt2,rt2,(183219594,1424618),rt0,rt0,rt3,rt1,rt2,rt0,rt0,rt0,rt0,rt2,rt2,(140795312,1891720),(77110612,3563812),rt1,rt2,rt378,rt379] [rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt123,rt123,rt123,rt80,rt80,rt80,rt123,rt80,rt80,rt80,rt123,rt80,(126450991,2118981),rt380,rt380,rt378,rt379],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt1,rt4,rt1,rt3,rt0,rt0,rt8,rt119,rt12,rt1,rt0,rt87,rt3,rt12,rt3,rt12,rt0,rt0,rt0,rt57,rt120,rt4,rt0,rt61,rt62] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt21,rt21,rt21,rt9,rt9,rt9,rt21,rt9,rt9,rt9,rt21,rt9,rt121,rt49,rt49,rt61,rt62],
quote90 11937 178790001464 2258811063 170456489 1530393 0 0 0 0 0 0 [rt3,rt0,rt4,rt1,rt1,rt1,rt0,rt0,rt1,rt4,rt1,rt1,rt18,rt1,rt4,rt1,rt4,rt8,rt18,(137342509,1943748),(78746550,3486162),rt1,(249625829,997421),(146266222,1809283),(139976372,1904060)] [rt202,rt202,rt202,rt202,rt202,rt202,rt202,rt202,rt381,rt4,rt381,rt230,rt230,rt230,rt381,rt230,rt230,rt230,rt381,rt230,rt4,(146266293,1809282),(146266293,1809282),(146266222,1809283),(139976372,1904060)],
quote90 0 191079731218 0 250671290 991514 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt1,rt1,rt1,(207006508,1238247),rt1,rt1,rt0,rt3,rt0,rt4,rt1,rt1,rt0,rt3,rt0,(149862324,1765718),(103966790,2603016),rt1,rt2,(149666172,1767960),(142670777,1863460)] [rt203,rt203,rt203,rt203,rt203,rt203,rt203,rt203,rt345,rt345,rt345,rt231,rt231,rt231,rt345,rt231,rt231,rt231,rt345,rt231,(170491496,1530103),(149666243,1767959),(149666243,1767959),(149666172,1767960),(142670777,1863460)],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,rt3,rt1,rt0,rt119,rt12,rt0,rt0,rt0,rt1,rt3,rt0,rt8,rt3,rt3,rt1,rt57,rt120,rt0,rt1,rt61,rt62] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt21,rt21,rt21,rt9,rt9,rt9,rt21,rt9,rt9,rt9,rt21,rt9,rt121,rt49,rt49,rt61,rt62],
quote90 11937 170496264022 3513179525 206136713 1243161 0 0 0 0 0 0 [rt3,rt1,rt0,rt6,rt1,(245698327,1019614),(304051711,803831),(150148964,1762443),rt0,rt2,rt2,rt1,rt0,rt2,rt1,rt6,rt0,rt0,rt0,(128189566,2085580),(79797072,3436299),rt2,rt1,rt382,rt383] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt124,rt124,rt124,rt81,rt81,rt81,rt124,rt81,rt81,rt81,rt124,rt81,(130856422,2041482),rt384,rt384,rt382,rt383],
quote90 0 181251999933 0 248167535 1005662 0 0 0 0 0 0 [rt2,rt6,rt6,rt1,rt2,rt1,rt2,rt385,rt1,rt0,rt0,rt1,rt0,rt4,rt1,rt0,rt0,rt0,rt3,rt386,rt387,rt1,rt2,rt204,rt205] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt50,rt50,rt50,rt82,rt82,rt82,rt50,rt82,rt82,rt82,rt50,rt82,rt388,rt206,rt206,rt204,rt205],
quote90 0 181100560833 0 247609959 1008812 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt2,rt2,rt2,(180357871,1448335),rt0,rt0,rt1,rt3,rt1,rt0,rt0,rt3,rt1,rt0,rt3,(139704491,1908157),(92638653,2943088),rt1,rt2,rt389,rt390] [rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt125,rt125,rt125,rt83,rt83,rt83,rt125,rt83,rt83,rt83,rt125,rt83,(151914881,1742264),rt391,rt391,rt389,rt390],
quote90 11937 168025147989 2038788656 202924386 1261313 0 0 0 0 0 0 [rt6,rt6,rt1,rt2,rt2,rt2,rt2,rt385,rt3,rt4,rt2,rt1,rt2,rt1,rt3,rt4,rt0,rt2,rt3,rt386,rt387,rt1,rt2,rt204,rt205] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt50,rt50,rt50,rt84,rt84,rt84,rt50,rt84,rt84,rt84,rt50,rt84,rt388,rt206,rt206,rt204,rt205]]
private theorem success : checkAll pk2_9_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨48789665213194960,67260660924132296,62616656883935800,74845327909071712,57449328925598192,71170015064172456,69377011594236640,76855373047009504⟩,⟨48789664917377440,63862480714201200,58192019253481208,69800982863246696,54588546867647472,67065574559318672,63126037283151048,72139212787763968⟩,⟨34792208325721912,45690160717760184,54873540930637696,62202152969914280,42396125995540400,57128751577814800,58296526821909408,64656530153411648⟩,⟨24846711091382256,44562124715831936,54017968552334224,61443575004499960,42396123662261728,55603793263212984,58296524488630736,63998211685819592⟩,⟨21086001442964216,41866531459180728,51366033579189240,58822229852657256,38875959530413368,52712584762905984,56291337410523496,62055591719587632⟩,⟨21086000253092192,40934809390497488,45310025962072208,55431088984089920,36854372194240304,51480077515792472,51956188521611576,59646545939028224⟩,⟨17725403031811844,37240970248960656,45310023498572688,53547570307972768,35641418042960160,47872306297109760,51444942784301328,57856316152231536⟩,⟨17725401659775676,37240968876924488,41861944568191416,51509243928560088,34148415419994968,46986360254394496,48835537798647008,56183391079993056⟩,⟨10802843318672188,33839579111248904,38413864219764408,49227234546278800,28204609605808060,44609175675671056,45224009132577080,53697020085625504⟩,⟨10802842314520188,31243889567088260,38413863215612408,48008825618012504,28204608601656060,42760772860830264,45224008128425080,52742313621975088⟩,⟨10802842187211572,31243889439779644,38413863088303792,48008825490703888,28204608474347444,42760772733521648,45224008001116464,52742313494666472⟩,⟨8792987880930891,28713090615598264,38413860590630840,46820875267019496,27950630865954280,40958578470427128,45224005503443512,51811473173982560⟩,⟨8792984441398891,28713087176066264,33477045032815516,38919066699298680,26531542760864992,40051501856463360,41688212864464704,49543413488924104⟩,⟨2309988028,15822568235236930,23603420547364780,30237552494040020,19436119184194468,28932650698143136,30816694963430356,37056738946676848⟩,⟨2186480704,7248146114862269,10297896729378814,17546040657760378,12633812784290290,19964419830061168,22931707327188400,30262314372959276⟩]
private theorem credit : claim92 pk2_9_8_8_0 mn introIndices startCap (flat92 78051415957870496) qs92 = true := by decide +kernel
private theorem amount : price pk2_9_8_8_0 lg 78051415957870496 ≤ 129319765795372014 := by decide +kernel
theorem cert : Cert pk2_9_8_8_0 vx1 129319765795372014 := approve _ lg mn tickets _ success 78051415957870496 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_9_8_8_0 129319765795372014 ≤ 133258715101919246 := by decide +kernel
end pk2_9_8_8_0_v
namespace pk2_9_9_8_0_v
private def lg : Ledger := ⟨vx1,![1382448424409,149318783889,3837587259,586396785],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![837718457296,10057103055,30156444930,0],
![0,90997697105,0,0],
vx0,
![0,0,0,765005155],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,952146948879,20141486574,1584693823],
![64597670102492,0,150394902127,0],
vx0,
![0,199971378404,0,0],
![0,185785787639,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791111212,168025949338,29283778084,465743143]
  | some i => match i.val with
    | 1 => ![339162335075,51041087759,8669967047,546762869]
    | 3 => ![807376620075,56765299641,12071549547,298137281]
    | 4 => ![1486498354443,51596681600,19235937874,385046874]
    | 5 => vx6
    | 7 => vx6
    | 9 => ![3230147853212,175760661472,26897674616,589101442]
    | 10 => vx6
    | 12 => ![3207196058212,182168415430,29681582600,593938294]
    | 13 => ![2981228503148,165167114814,21658692954,641556946]
    | 15 => ![3379954408212,178362568352,28028097458,563018782]
    | 16 => ![4614395184212,191144117393,33559793359,416882278]
    | 17 => vx6
    | 18 => ![3348116986212,170497070252,24324140709,568537250]
    | 23 => ![4030791111212,181252785413,29283778084,465743143]
    | 24 => ![4021734797668,181101371757,29217984124,466734420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt0,rt3,rt4,(171336316,1523101),(126338870,2121135),(156344382,1691649),(77207073,3559234),rt2,rt2,rt1,rt1,rt1,rt2,rt2,rt0,rt0,rt1,rt0,(100385834,2706733),rt369,rt1,(232497599,1094206),rt256,rt199] [rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt88,rt88,rt88,rt27,rt27,rt27,rt88,rt27,rt27,rt27,rt88,rt27,rt27,rt257,rt257,rt256,rt199],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt3,rt1,rt0,(241047473,1045894),rt1,(160698289,1641898),rt0,(98204496,2770006),rt1,rt0,rt1,rt0,rt1,rt1,rt0,rt1,rt0,rt3,rt0,(108389557,2497497),(57715865,4804513),rt2,rt1,rt370,rt371] [rt68,rt68,rt68,rt68,rt68,rt68,rt68,rt68,rt118,rt118,rt118,rt77,rt77,rt77,rt118,rt77,rt77,rt77,rt118,rt77,(94646225,2873512),rt372,rt372,rt370,rt371],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt2,rt1,rt6,rt2,rt1,(233065848,1090995),rt1,(142429115,1867102),rt3,rt3,rt2,rt3,rt2,rt0,rt3,rt0,rt0,rt2,rt1,(125246942,2142114),(70662368,3899219),rt1,(244019923,1029098),rt373,(139112698,1917074)] [rt207,rt207,rt207,rt207,rt207,rt207,rt207,rt207,rt346,rt346,rt346,rt78,rt78,rt78,rt346,rt78,rt78,rt78,rt346,rt78,(115876741,2322135),rt374,rt374,rt373,(139112698,1917074)],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt12,rt0,rt0,rt3,rt0,rt1,rt0,rt119,rt12,rt0,rt2,rt0,rt8,rt0,rt8,rt4,rt4,rt8,rt8,rt57,rt120,rt6,rt344,rt61,rt62] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt21,rt21,rt21,rt9,rt9,rt9,rt21,rt9,rt9,rt9,rt21,rt9,rt121,rt49,rt49,rt61,rt62],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt3,rt1,rt0,rt2,rt2,rt1,rt1,rt119,rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt3,rt1,rt1,rt0,rt57,rt120,rt1,rt1,rt61,rt62] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt21,rt21,rt21,rt9,rt9,rt9,rt21,rt9,rt9,rt9,rt21,rt9,rt121,rt49,rt49,rt61,rt62],
quote90 11937 175759869970 2748972219 227946321 1119924 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt2,rt2,rt1,(166034974,1580917),rt0,rt2,rt2,rt6,rt1,rt1,rt0,rt0,rt2,rt1,rt6,(134244940,1990423),(77548159,3543044),rt6,(248190206,1005533),rt375,rt376] [rt69,rt69,rt69,rt69,rt69,rt69,rt69,rt69,rt122,rt122,rt122,rt79,rt79,rt79,rt122,rt79,rt79,rt79,rt122,rt79,(127168508,2105196),rt377,rt377,rt375,rt376],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt4,rt1,rt8,rt0,rt0,(218774610,1171750),rt3,rt119,rt3,rt8,rt0,rt12,rt4,rt3,rt1,rt3,rt3,rt4,rt1,rt57,rt120,rt2,rt344,rt61,rt62] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt21,rt21,rt21,rt9,rt9,rt9,rt21,rt9,rt9,rt9,rt21,rt9,rt121,rt49,rt49,rt61,rt62],
quote90 11937 182167633840 2228154046 251538765 988464 0 0 0 0 0 0 [rt1,rt2,rt6,rt1,rt3,rt1,rt6,(183219594,1424618),rt8,rt1,rt0,rt3,rt1,rt2,rt3,rt0,rt0,rt1,rt0,(140795312,1891720),(77110612,3563812),rt2,rt1,rt378,rt379] [rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt123,rt123,rt123,rt80,rt80,rt80,rt123,rt80,rt80,rt80,rt123,rt80,(126450991,2118981),rt380,rt380,rt378,rt379],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt1,rt0,rt0,rt119,rt4,rt3,rt0,rt4,rt1,rt3,rt1,rt12,rt0,rt0,rt4,rt57,rt120,rt0,rt3,(139493157,1911341),rt199] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt21,rt21,rt21,rt9,rt9,rt9,rt21,rt9,rt9,rt9,rt21,rt9,rt121,rt49,rt49,(139493157,1911341),rt199],
quote90 11937 178361781974 2275313105 237526178 1065792 0 0 0 0 0 0 [rt3,rt1,rt8,rt1,rt0,rt0,rt4,rt3,rt4,rt3,rt0,rt1,rt4,rt3,rt4,rt0,rt8,rt12,rt12,(136904759,1950344),rt31,rt2,(249422946,998568),(146147344,1811074),(140153447,1901392)] [rt208,rt208,rt208,rt208,rt208,rt208,rt208,rt208,rt347,rt347,rt347,rt232,rt232,rt232,rt347,rt232,rt232,rt232,rt347,rt232,(131851720,2026485),(146147415,1811073),(146147415,1811073),(146147344,1811074),(140153447,1901392)],
quote90 0 191143315617 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt0,rt1,rt1,rt6,rt6,(207159163,1237384),rt3,rt3,rt1,rt3,rt2,rt1,rt1,rt3,rt0,rt1,rt0,(149920513,1765053),rt12,rt1,(255455329,974693),(149681974,1767779),(142667583,1863508)] [rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt348,rt348,rt348,rt233,rt233,rt233,rt348,rt233,rt233,rt233,rt348,rt233,(170442463,1530553),(149682045,1767778),(149682045,1767778),(149681974,1767779),(142667583,1863508)],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt0,rt0,rt3,rt3,rt0,rt1,rt0,rt119,rt4,rt1,rt0,rt3,rt3,rt0,rt0,rt8,rt0,rt3,rt0,rt57,rt120,rt3,rt344,rt61,rt62] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt21,rt21,rt21,rt9,rt9,rt9,rt21,rt9,rt9,rt9,rt21,rt9,rt121,rt49,rt49,rt61,rt62],
quote90 11937 170496264022 3513179525 206136713 1243161 0 0 0 0 0 0 [rt1,rt2,rt3,rt2,rt1,(245698327,1019614),rt0,(150148964,1762443),rt1,rt2,rt2,rt1,rt1,rt1,rt2,rt6,rt4,rt4,rt0,(128189566,2085580),(79797072,3436299),rt1,(245383735,1021392),rt382,rt383] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt124,rt124,rt124,rt81,rt81,rt81,rt124,rt81,rt81,rt81,rt124,rt81,(130856422,2041482),rt384,rt384,rt382,rt383],
quote90 0 181251999933 0 248167535 1005662 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt1,rt2,rt2,rt385,rt3,rt3,rt4,rt1,rt0,rt0,rt0,rt3,rt3,rt0,rt1,rt386,rt387,rt2,rt1,rt204,rt205] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt50,rt50,rt50,rt82,rt82,rt82,rt50,rt82,rt82,rt82,rt50,rt82,rt388,rt206,rt206,rt204,rt205],
quote90 0 181100560833 0 202924386 1261313 0 0 0 0 0 0 [rt1,rt6,rt2,rt6,rt2,rt1,rt2,(180357871,1448335),rt3,rt4,rt2,rt0,rt3,rt0,rt1,rt1,rt0,rt3,rt0,(139704491,1908157),(92638653,2943088),rt2,rt2,rt389,rt390] [rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt125,rt125,rt125,rt83,rt83,rt83,rt125,rt83,rt83,rt83,rt125,rt83,(151914881,1742264),rt391,rt391,rt389,rt390],
quote90 11937 168025147989 1149191088 202924386 1261313 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt0,rt2,rt2,rt385,rt1,rt1,rt2,rt0,rt2,rt0,rt3,rt1,rt3,rt1,rt0,rt386,rt387,rt1,rt2,rt204,rt205] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt50,rt50,rt50,rt84,rt84,rt84,rt50,rt84,rt84,rt84,rt50,rt84,rt388,rt206,rt206,rt204,rt205]]
private theorem success : checkAll pk2_9_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨46782797766819920,65253793477757256,60609789437560760,72838460462696672,55442461479223152,69163147617797424,67370144147861608,74848505600634464⟩,⟨46782797558858336,61855613355682096,56185151894962104,67794115504727592,52581679509128368,65058707200799576,61119169924631936,70132345429244864⟩,⟨32785341106998372,43683293499036640,52866673711914160,60195285751190760,40389258776816856,55121884359091256,56289659603185856,62649662934688112⟩,⟨22839827053512620,42555240677962296,52011084514464576,59436690966630344,40389239624392088,53596909225343344,56289640450761088,61991327647949952⟩,⟨19079099521332892,39859629537549400,49359131657557904,56815327931025952,36869057608782040,50705682841274656,54284435488892160,60048689797956304⟩,⟨19079098330806188,38927907468211464,43303124039786208,53424187061803936,34847470271954296,49473175593506456,49949286599325568,57639644016742216⟩,⟨15718483462763128,35234050679911940,43303103929523984,51540650738924072,33634498473911452,45865386728061040,49438023215252624,55849396583182840⟩,⟨15718482090726984,35234049307875796,39855024999142728,49502324359511408,32141495850946276,44979440685345808,46828618229598320,54176471510944384⟩,⟨8795923923868364,31832659716445076,36406944824960568,47220315151474976,26197690211004232,42602256280867224,43217089737773240,51690100690821680⟩,⟨8795923662634228,29236970915202300,36406944563726432,46001906966126544,26197689949770096,40753854208944304,43217089476539104,50735394970089120⟩,⟨8795923467557220,29236970720125292,36406944368649424,46001906771049536,26197689754693088,40753854013867296,43217089281462096,50735394775012112⟩,⟨6786051058787671,26706153793455048,36406923768487608,44813938444876280,25943694043811060,38951641648283912,43217068681300280,49804536351839344⟩,⟨6786047575031023,26706150309698400,31470108166447640,36912129832930592,24524605894497124,38044564990095496,39681275998096824,47536476622556248⟩,⟨2065283892,13266859636078016,21596483680757600,28230615627432752,17429182317587286,26925713831535960,28809758096823168,35049802080069636⟩,⟨1941720160,7081462106014726,9358295487038588,16439755651333154,11733160679293354,18897083960977232,21091454224611784,28255377506295656⟩]
private theorem credit : claim92 pk2_9_9_8_0 mn introIndices startCap (flat92 76044548511495456) qs92 = true := by decide +kernel
private theorem amount : price pk2_9_9_8_0 lg 76044548511495456 ≤ 127312898348756693 := by decide +kernel
theorem cert : Cert pk2_9_9_8_0 vx1 127312898348756693 := approve _ lg mn tickets _ success 76044548511495456 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_9_9_8_0 127312898348756693 ≤ 131102879552469346 := by decide +kernel
end pk2_9_9_8_0_v
namespace p_17_17_16_0_0_v
private def lg : Ledger := ⟨vx1,vx11,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,35506415989,5873841432,101452476],
vx0,
![5689969825942,57943324992,43151801881,0],
![0,140375759088,0,0],
vx0,
![0,0,0,416858460],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,4210920086,118409598819,2742138881],
![2930579928460,487532067141,0,0],
![0,47425634549,22368604378,0],
![32017891965978,510800742951,0,0],
![23136688578751,155164050286,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341260,128957960068,18031607080,477074654]
  | some i => match i.val with
    | 1 => ![339162344146,51041092931,8669967171,546762873]
    | 3 => ![803402485630,56914981751,12139245382,289906737]
    | 4 => ![1471964133801,52578385776,19235937748,354778694]
    | 5 => ![2094334906201,131217764112,15954821628,562667710]
    | 7 => ![2094334906201,131217764112,15954821624,562667710]
    | 9 => ![2235692552401,131172605391,22896174944,526100280]
    | 10 => ![2094334906201,131217764112,15954821628,562667710]
    | 12 => ![2293299143869,147272687616,17454598477,511432368]
    | 13 => ![2094334906201,131217764112,16578821825,562667710]
    | 15 => ![2454535946857,154933522440,20667996725,477036910]
    | 16 => ![3350924657260,164352426336,24618835860,351428731]
    | 17 => ![2094334906201,131217764112,15954821624,562667710]
    | 18 => ![2342996314621,133877810052,17829210721,500798114]
    | 23 => ![2454321341260,148648334256,18031607221,477073974]
    | 24 => ![2454321341260,148648334256,18031607221,477073974]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292156,1390866),(151042049,1752238),(183619750,1421302),(141887982,1875256),(128282290,2083798),(94591962,2875392),rt4,(94064465,2893674),rt3,rt3,rt3,rt0,rt2,rt1,rt4,rt3,rt0,rt2,rt6,(137388786,1943051),(148710727,1778877),(196480095,1314721),(121356921,2216849),rt126,rt127] [rt20,rt20,rt20,rt20,rt20,rt20,rt392,rt392,rt1,rt2,(250764109,991187),rt234,rt234,rt234,rt2,rt234,rt234,rt234,rt1,rt234,(119515396,2252229),(112971090,2388190),(112971090,2388190),rt126,rt127],
quote90 11937 56914198522 8129257193 238024358 1062977 183927906 1418748 155631287 1699798 107426896 2520464 [rt0,(206998152,1238294),rt0,(194452805,1331522),rt0,(129635177,2059885),(233846580,1086584),(115479764,2329762),rt1,rt3,rt1,rt0,rt3,rt1,rt1,rt2,rt2,rt3,rt3,(145551793,1820048),(157560814,1677749),(204979859,1249698),(126606843,2115987),(128646011,2076810),(135132729,1977046)] [rt258,rt258,rt258,rt258,rt258,rt258,(82777428,3310631),(82777428,3310631),rt2,rt1,rt1,rt235,rt235,rt235,rt0,rt235,rt235,rt235,rt0,rt235,(126628007,2115581),(115187881,2335369),(117858240,2284066),(128646011,2076810),(135132729,1977046)],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt1,rt1,rt3,rt1,(201318939,1274618),rt3,(159286507,1658030),rt3,rt1,rt1,rt0,rt2,rt3,rt0,rt0,rt0,rt6,rt2,(162249893,1624168),(170306001,1532113),(217220541,1180531),(134167362,1991592),rt393,rt394] [rt259,rt259,rt259,rt259,rt259,rt259,(104269056,2595804),(104269056,2595804),rt6,rt1,rt2,rt210,rt210,rt210,(287179234,863154),rt210,rt210,rt210,rt2,rt210,rt210,(119722509,2248250),(124896323,2148850),rt393,rt394],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt8,rt1,rt12,rt18,rt18,rt74,rt1,rt94,rt8,rt0,rt0,rt0,rt8,rt3,rt4,rt4,rt3,rt8,rt4,rt395,rt3,(211487948,1212924),rt349,rt51,rt52] [rt5,rt5,rt5,rt5,rt5,rt5,rt32,rt32,rt0,rt3,rt0,rt22,rt22,rt22,rt0,rt22,rt22,rt22,rt4,rt22,rt22,rt350,rt351,rt51,rt52],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt1,rt0,rt0,rt4,rt4,rt3,rt3,rt94,rt0,rt1,rt1,rt2,rt0,rt2,rt0,rt1,rt1,rt1,rt0,rt395,(164337136,1600318),(211487948,1212924),rt349,rt51,rt52] [rt5,rt5,rt5,rt5,rt5,rt5,rt32,rt32,rt2,rt1,(277114210,898542),rt22,rt22,rt22,(277114210,898542),rt22,rt22,rt22,(277114210,898542),rt22,rt22,rt350,rt351,rt51,rt52],
quote90 11937 131171807461 4374960348 194035310 1334982 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,rt3,rt0,rt3,(177592642,1471252),rt0,rt2,rt2,rt1,rt0,rt2,rt2,rt0,rt2,rt0,rt1,(169227761,1544433),(167031921,1569525),(214076062,1198299),(132225159,2020858),(130125028,2052503),(136144575,1961799)] [rt260,rt260,rt260,rt260,rt260,rt260,(98748123,2754237),(98748123,2754237),rt6,rt2,(281658302,882565),rt211,rt211,rt211,(281658302,882565),rt211,rt211,rt211,(281658302,882565),rt211,rt211,(113644348,2372127),(123088327,2183585),(130125028,2052503),(136144575,1961799)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt4,rt0,rt0,rt0,rt3,rt74,rt1,rt94,rt0,rt4,rt3,rt4,rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt395,(164337136,1600318),rt1,rt349,rt51,rt52] [rt5,rt5,rt5,rt5,rt5,rt5,rt32,rt32,rt2,rt2,rt0,rt22,rt22,rt22,rt2,rt22,rt22,rt22,rt2,rt22,rt22,rt350,rt351,rt51,rt52],
quote90 11937 147271854826 3554326965 147920254 1787910 0 0 0 0 0 0 [rt0,rt1,rt0,rt3,rt0,(176309012,1481890),rt4,(144002663,1843391),rt4,rt0,rt0,rt3,rt6,rt3,rt0,rt1,rt4,rt2,rt3,(156424051,1690739),(168130111,1556976),rt1,(132876611,2011042),(130296522,2049919),(136261900,1960031)] [rt261,rt261,rt261,rt261,rt261,rt261,(100599951,2700522),(100599951,2700522),rt1,rt6,(283510130,876054),rt212,rt212,rt212,(283510130,876054),rt212,rt212,rt212,(283510130,876054),rt212,rt212,(118140411,2278645),(123694764,2171934),(130296522,2049919),(136261900,1960031)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt8,rt8,rt4,rt115,rt4,(138596634,1924851),rt8,rt3,rt4,rt4,rt3,rt18,rt3,rt0,rt1,rt3,rt3,(154363401,1714285),(164337136,1600318),rt0,rt349,rt51,rt52] [rt5,rt5,rt5,rt5,rt5,rt5,rt32,rt32,rt0,rt1,rt3,rt22,rt22,rt22,rt0,rt22,rt22,rt22,rt1,rt22,rt22,rt350,rt351,rt51,rt52],
quote90 11937 154932690357 3178186198 175152444 1491475 0 0 0 0 0 0 [rt87,rt12,rt12,rt12,rt0,rt1,rt0,rt3,rt1,rt0,rt2,rt2,rt8,rt0,rt8,rt3,rt8,rt4,rt12,(163984989,1604341),rt3,rt0,(134699980,1983567),(130776522,2042686),(136590285,1955083)] [rt262,rt262,rt262,rt262,rt262,rt262,(105783082,2559683),(105783082,2559683),rt0,rt0,rt4,rt213,rt213,rt213,rt3,rt213,rt213,rt213,rt0,rt213,rt213,(120193701,2239197),(125392136,2139324),(130776522,2042686),(136590285,1955083)],
quote90 0 164351605848 0 208634130 1229050 0 0 0 0 0 0 [rt2,rt2,rt4,rt4,rt2,rt396,rt0,(188226350,1383124),rt4,rt3,rt1,rt3,rt2,rt0,rt0,rt0,rt0,rt1,rt3,(173281081,1506984),(188292255,1382578),(234494826,1082921),(144836911,1830820),rt397,rt398] [rt42,rt42,rt42,rt42,rt42,rt42,rt263,rt263,rt2,rt6,rt2,rt236,rt236,rt236,rt0,rt236,rt236,rt236,(317508632,756518),rt236,(151326160,1748991),(122718199,2190696),(134828600,1981628),rt397,rt398],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt0,rt8,rt18,rt3,rt0,rt94,rt3,rt0,rt3,rt0,rt1,rt3,rt0,rt3,rt0,rt1,rt3,rt395,rt3,rt3,rt349,rt51,rt52] [rt5,rt5,rt5,rt5,rt5,rt5,rt32,rt32,rt1,rt4,rt2,rt22,rt22,rt22,rt1,rt22,rt22,rt22,rt2,rt22,rt22,rt350,rt351,rt51,rt52],
quote90 11937 133876990744 4728933287 151094935 1751633 0 0 0 0 0 0 [rt0,rt0,rt4,rt0,rt1,(180092976,1450530),rt2,(146315085,1808547),rt1,rt1,rt1,rt3,rt0,rt2,rt1,rt2,rt2,rt0,rt4,(157305492,1680667),(169077515,1546150),(216040684,1187198),(133438617,2002573),(130444470,2047690),(136363116,1958506)] [rt264,rt264,rt264,rt264,rt264,rt264,(102197517,2654182),(102197517,2654182),rt2,rt2,(285107695,870437),rt214,rt214,rt214,rt2,rt214,rt214,rt214,(285107695,870437),rt214,rt214,(114466676,2352508),(124217935,2161883),(130444470,2047690),(136363116,1958506)],
quote90 11937 148647460558 878411767 152810159 1732034 0 0 0 0 0 0 [rt2,rt1,rt1,rt0,rt352,rt89,rt0,rt175,rt0,rt1,rt0,rt0,rt3,rt0,rt0,rt0,rt0,rt0,rt3,(157781719,1675225),(171199773,1524233),(218078934,1175681),(134697552,1983603),rt95,rt96] [rt15,rt15,rt15,rt15,rt15,rt15,rt63,rt63,rt6,rt2,rt1,rt85,rt85,rt85,rt2,rt85,rt85,rt85,rt399,rt85,(137589325,1940029),(118509107,2271562),(125389877,2139368),rt95,rt96],
quote90 0 148647460558 0 152810159 1732034 0 0 0 0 0 0 [rt1,rt1,rt2,(273206114,912283),rt1,rt89,rt2,rt175,rt3,rt0,rt2,rt0,rt4,rt0,rt0,rt0,rt0,rt0,rt0,(157781719,1675225),(171199773,1524233),(218078934,1175681),(134697552,1983603),rt95,rt96] [rt15,rt15,rt15,rt15,rt15,rt15,rt63,rt63,rt2,rt6,rt399,rt85,rt85,rt85,rt399,rt85,rt85,rt85,rt399,rt85,(137589325,1940029),(118509107,2271562),(125389877,2139368),rt95,rt96],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,rt3,rt89,rt1,rt175,rt0,rt3,rt2,rt0,rt1,rt0,rt0,rt4,rt1,rt2,rt2,(157781719,1675225),(171199773,1524233),(218078934,1175681),(134697552,1983603),rt95,rt96] [rt15,rt15,rt15,rt15,rt15,rt15,rt63,rt63,rt1,rt1,rt1,rt22,rt22,rt22,rt2,rt22,rt22,rt22,rt2,rt22,(137589325,1940029),(112971090,2388190),(125389877,2139368),rt95,rt96]]
private theorem success : checkAll p_17_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28499044820091120,46970040531028448,42326036490831960,54554707515967880,37158708532494360,50879394671068616,49086391201132800,56564752653905656⟩,⟨28499044559120504,43571860355944256,37901398895224272,49510362504989760,34297926509390528,46774954201061736,42835416924894104,51848592429507040⟩,⟨14810419811505140,31942739143856072,34582920583498528,41911532622775136,29024432058310172,38898194038729000,38005906474770240,44365909806272480⟩,⟨14810415450446964,30169389448396656,34582916222440352,41152952629581312,27374080365139908,37876168700750280,38005902113712064,43707589310900912⟩,⟨11876254521141514,28063790172416884,32785411510982064,39217089998606016,24622918129609924,35690834766013284,36605291007097160,42072233126369392⟩,⟨11390893454992968,27577170682752080,28603577813289784,36986427733644016,23174431328923440,34824122853380436,33571855459308988,40363050765831960⟩,⟨9223177762468436,24564921687002272,28603573234365104,35426386061917988,22268000759696416,32033725994986384,33189675676844372,38816688659994192⟩,⟨9223177528758244,24564921453292080,26181023566667832,34068702781343328,21180931942883892,31411325402277516,31354179202505520,37643808483840136⟩,⟨3562034474663207,22292218177924988,23758468918266772,32513713239584488,16289505790267048,29714539721145500,28672604728582632,35859024623304972⟩,⟨3562034262313487,20181774731404932,23758468705917052,31527206624832772,16289505577917328,28201859629260180,28672604516232912,35049286958028788⟩,⟨3562034041312947,20181774510404392,23758468484916512,31527206403832232,16289505356916788,28201859408259640,28672604295232372,35049286737028248⟩,⟨2479691288707586,18124087657529548,23758463785357756,30565357961931532,16174417220840870,26726991826153672,28672599595673616,34259788020866192⟩,⟨2479687105646458,18124083474468420,20211997519521600,28337237269733264,15159988894658758,26089735482453720,26117152609600700,32670057873707328⟩,⟨2479686868009758,8841440087755971,13119073116334842,19693939387414164,10087867941417136,17656505113640108,18288201378126272,23860525304718564⟩,⟨9857343468,5236303199647375,6451068966302108,11687362308606012,7175469672730583,12462540020442234,13626528781689222,18913599129400872⟩]
private theorem credit : claim92 p_17_17_16_0_0 mn introIndices startCap (flat92 57760797028890320) qs92 = true := by decide +kernel
private theorem amount : price p_17_17_16_0_0 lg 57760797028890320 ≤ 116657630817815956 := by decide +kernel
theorem cert : Cert p_17_17_16_0_0 vx1 116657630817815956 := approve _ lg mn tickets _ success 57760797028890320 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_17_17_16_0_0 116657630817815956 ≤ 120438168794183331 := by decide +kernel
end p_17_17_16_0_0_v
namespace pk8_5_5_0_0_v
private def lg : Ledger := ⟨vx1,vx11,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,3460194909,3218107252,186388025],
vx0,
![53680377496738,1455865899534,32758382009,0],
![0,0,336901774223,0],
vx0,
![0,0,0,945096874],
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
![0,0,0,846316127],
vx0,
![15420802691001,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341261,128957894781,18031607080,477074607]
  | some i => match i.val with
    | 1 => ![339162323400,51041092931,8669966993,546762873]
    | 3 => ![770578671803,58151267124,12698369893,303079093]
    | 4 => ![1450679774802,54016007586,19235937726,324504299]
    | 5 => ![2094334893392,131217912537,15954821628,562667710]
    | 7 => ![2094334893392,131217912537,15954821602,562667710]
    | 9 => ![2229409051272,134263720149,22298404520,527700144]
    | 10 => ![2094334893392,131217912537,15954821628,562667710]
    | 12 => ![2235177925472,139726992429,22372094633,526231288]
    | 13 => ![2094334893392,131217912537,16578821642,562667710]
    | 15 => ![2242008655322,134486049185,22450297990,524492050]
    | 16 => ![3350924657261,169841479425,24618835635,429341985]
    | 17 => ![2094334893392,131217912537,15954821602,562667710]
    | 18 => ![2324360515261,129977436657,18973850532,504769650]
    | 23 => ![2454321341261,151422408357,18031607284,477074485]
    | 24 => ![2449248853262,151325728893,17994340288,478154912]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292156,1390866),(151042049,1752238),(183619750,1421302),(141887982,1875256),(128282290,2083798),(94591962,2875392),rt3,(77671044,3537211),rt6,rt3,rt2,rt0,rt4,rt0,rt0,rt0,rt0,rt3,rt0,rt1,rt1,rt6,rt6,(163600408,1608736),rt48] [rt20,rt20,rt20,rt20,rt20,rt20,(55675653,4984613),(55675653,4984613),rt3,rt3,rt1,rt23,rt23,rt23,rt1,rt23,rt23,rt23,rt2,rt23,rt23,rt23,rt23,(163600408,1608736),rt48],
quote90 11937 58150482914 8105180922 248987580 1001028 192399487 1348539 159210448 1658899 112374899 2402414 [rt1,(216016286,1187336),rt0,rt1,rt0,(135282898,1974783),(207638957,1234673),(102537727,2644314),rt1,rt1,rt3,rt3,rt0,rt0,rt0,rt2,rt0,rt4,rt1,rt2,rt2,rt6,(421233574,544347),(164884729,1594060),(144210248,1840263)] [rt265,rt265,rt265,rt265,rt265,rt265,(73500444,3744196),(73500444,3744196),rt0,rt4,rt3,rt128,rt128,rt128,rt1,rt128,rt128,rt128,rt1,rt128,rt128,rt128,rt128,(164884729,1594060),(144210248,1840263)],
quote90 11937 54015223549 8061614933 216278745 1185853 216278745 1185853 171511913 1521646 94698056 2871715 [rt1,rt2,rt1,rt1,rt0,(201318939,1274618),rt1,(142893086,1860110),rt2,rt0,rt2,rt4,rt4,rt0,rt3,rt1,rt0,rt3,rt3,rt1,rt2,rt6,rt6,(166909382,1570925),(145595383,1819391)] [rt266,rt266,rt266,rt266,rt266,rt266,(102427736,2647504),(102427736,2647504),rt1,rt1,rt4,rt129,rt129,rt129,rt0,rt129,rt129,rt129,rt1,rt129,rt129,rt129,rt129,(166909382,1570925),(145595383,1819391)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt4,rt0,rt18,rt4,rt4,rt74,rt1,rt400,rt3,rt1,rt1,rt0,rt4,rt0,rt4,rt3,rt3,rt4,rt8,rt3,rt2,rt2,rt2,rt130,rt131] [rt5,rt5,rt5,rt5,rt5,rt5,rt47,rt47,rt0,rt3,rt1,rt29,rt29,rt23,rt0,rt23,rt23,rt29,rt0,rt29,rt29,rt29,rt1,rt130,rt131],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt1,rt1,rt0,rt0,rt4,rt1,rt400,rt0,rt3,rt0,rt2,rt0,rt1,rt3,rt0,rt1,rt0,rt1,rt2,rt2,rt6,rt2,rt130,rt131] [rt5,rt5,rt5,rt5,rt5,rt5,rt47,rt47,rt1,rt0,rt6,rt29,rt29,rt29,rt1,rt29,rt29,rt29,rt2,rt29,rt29,rt29,rt29,rt130,rt131],
quote90 11937 134262765099 4262242725 188969458 1376965 0 0 0 0 0 0 [rt1,rt6,rt1,rt0,rt0,rt3,rt3,(157509280,1678338),rt4,rt1,rt0,rt2,rt1,rt6,rt2,rt4,rt2,rt0,rt2,rt2,rt6,rt6,rt2,(166442756,1576257),(145276148,1824202)] [rt267,rt267,rt267,rt267,rt267,rt267,(112904831,2389771),(112904831,2389771),rt1,rt2,rt2,rt132,rt132,rt132,rt1,rt132,rt132,rt132,rt1,rt132,rt132,rt132,rt132,(166442756,1576257),(145276148,1824202)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt8,rt0,rt0,rt3,rt0,rt74,rt3,rt400,rt1,rt8,rt0,rt8,rt1,rt3,rt0,rt1,rt1,rt0,rt1,rt2,rt1,rt2,rt2,rt130,rt131] [rt5,rt5,rt5,rt5,rt5,rt5,rt47,rt47,rt1,rt4,rt12,rt29,rt23,rt29,rt8,rt29,rt29,rt29,rt4,rt29,rt29,rt23,rt29,rt130,rt131],
quote90 11937 139726202554 3841090579 189593951 1371790 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt0,(225980692,1131031),rt1,(157964157,1673140),rt1,rt4,rt2,rt1,rt1,rt3,rt0,rt1,rt1,rt2,rt0,rt6,rt1,rt6,rt6,(166459930,1576061),(145287897,1824025)] [rt268,rt268,rt268,rt268,rt268,rt268,(113230893,2381992),(113230893,2381992),rt6,rt2,rt2,rt133,rt133,rt133,rt2,rt133,rt133,rt133,rt1,rt133,rt133,rt133,rt133,(166459930,1576061),(145287897,1824025)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt4,rt0,rt18,rt12,rt3,rt115,rt8,(122203213,2200590),rt4,rt1,rt4,rt0,rt0,rt8,rt1,rt8,rt12,rt4,rt1,rt0,rt1,rt1,rt2,rt130,rt131] [rt5,rt5,rt5,rt5,rt5,rt5,(87596942,3117819),(87596942,3117819),rt12,rt3,rt3,rt29,rt29,rt23,rt0,rt23,rt23,rt29,rt0,rt29,rt23,rt23,rt29,rt130,rt131],
quote90 11937 134485255611 3966156939 190256691 1366297 0 0 0 0 0 0 [rt4,rt4,rt4,rt8,rt0,rt4,rt1,(158446894,1667624),rt0,rt0,rt0,rt3,rt3,rt0,rt3,rt0,rt3,rt12,rt3,rt1,rt6,rt2,rt1,(166480265,1575828),(145301809,1823815)] [rt269,rt269,rt269,rt269,rt269,rt269,(113576926,2373736),(113576926,2373736),rt0,rt0,rt0,rt23,rt23,rt23,rt1,rt23,rt23,rt23,rt0,rt23,rt23,rt23,(195644503,1321646),(166480265,1575828),(145301809,1823815)],
quote90 0 169840596381 0 202924386 1261313 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt2,rt396,rt0,(171832929,1518986),rt2,rt2,rt1,rt0,rt0,rt0,rt1,rt6,rt0,rt4,rt3,rt2,rt2,rt6,rt6,(169781494,1538106),(147560294,1792023)] [rt42,rt42,rt42,rt42,rt42,rt42,(123172225,2181973),(123172225,2181973),rt3,rt2,rt4,rt134,rt134,rt134,rt0,rt134,rt134,rt134,rt1,rt134,rt134,rt134,rt134,(169781494,1538106),(147560294,1792023)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt1,rt1,rt8,rt8,rt4,rt0,rt400,rt8,rt3,rt12,rt1,rt3,rt1,rt1,rt8,rt3,rt4,rt3,rt1,rt2,rt2,rt2,rt130,rt131] [rt5,rt5,rt5,rt5,rt5,rt5,rt47,rt47,rt3,rt0,rt3,rt29,rt29,rt29,rt3,rt23,rt23,rt23,rt3,rt29,rt23,rt29,rt29,rt130,rt131],
quote90 11937 129976622551 4858424860 160795273 1640790 0 0 0 0 0 0 [rt3,rt0,rt4,rt0,rt1,(191654994,1354709),rt2,(136987342,1949100),rt6,rt6,rt3,rt1,rt0,rt2,rt2,rt1,rt1,rt3,rt4,rt1,rt1,rt26,rt6,(166725425,1573027),(145469532,1821288)] [rt270,rt270,rt270,rt270,rt270,rt270,(98194415,2770298),(98194415,2770298),rt1,rt6,rt1,rt135,rt135,rt135,rt1,rt135,rt135,rt135,rt2,rt135,rt135,rt135,rt135,(166725425,1573027),(145469532,1821288)],
quote90 11937 151421428675 725519215 152810159 1732034 0 0 0 0 0 0 [rt1,(290832319,850310),rt0,rt1,rt352,rt89,rt1,(131171024,2036742),rt1,rt0,rt3,rt1,rt4,rt0,rt1,rt6,rt3,rt1,rt1,rt1,rt2,rt6,(426292019,534819),rt401,rt402] [rt15,rt15,rt15,rt15,rt15,rt15,(94025196,2895035),(94025196,2895035),rt0,rt3,rt3,rt136,rt136,rt136,rt0,rt136,rt136,rt136,rt2,rt136,rt136,rt136,rt136,rt401,rt402],
quote90 0 151324835034 0 152494338 1735643 0 0 0 0 0 0 [rt2,(290231242,852423),rt2,rt1,rt1,(181760951,1436706),rt2,(130940982,2040208),rt2,rt0,rt3,rt2,rt1,rt1,rt0,rt0,rt1,rt4,rt0,rt2,rt2,rt2,rt6,(167097216,1568779),(145723887,1817455)] [rt97,rt97,rt97,rt97,rt97,rt97,(93860299,2900750),(93860299,2900750),rt2,rt6,rt1,rt137,rt137,rt137,rt2,rt137,rt137,rt137,rt1,rt137,rt137,rt137,rt137,(167097216,1568779),(145723887,1817455)],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt3,rt2,rt0,rt3,rt3,rt89,rt0,(131171024,2036742),rt2,rt3,rt1,rt1,rt3,rt0,rt0,rt1,rt1,rt1,rt0,rt2,rt2,rt26,rt6,rt401,rt402] [rt15,rt15,rt15,rt15,rt15,rt15,(92852752,2935668),(92852752,2935668),rt0,rt0,rt0,rt23,rt23,rt23,rt0,rt23,rt23,rt23,rt1,rt23,rt23,rt23,rt23,rt401,rt402]]
private theorem success : checkAll pk8_5_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28495932591064560,46966928302001888,42322924261805400,54551595286941320,37155596303467800,50876282442042056,49083278972106240,56561640424879096⟩,⟨28495931850649160,43568747647472920,37898286186752928,49507249796518416,34294813800919184,46771841492590392,42832304216422760,51845479721035696⟩,⟨20526127713887052,31279331631849168,34579807474033628,41908419513310232,28704985607204256,38931604739747112,38002793365305336,44362796696807576⟩,⟨14807291237436150,30166265235385848,34579792009429548,41149828416570504,27370956152129104,37873044487739472,38002777900701256,43704465097890104⟩,⟨11873118512232306,28060654163507676,32782275502072856,39213953989696808,24619782120700716,35687698757104092,36602154998187960,42069097117460184⟩,⟨11387746488332816,27574023716091916,28600430846629632,36983280766983864,23171284362263288,34820975886720292,33568708492648836,40359903799171808⟩,⟨9220019144938206,24561763069472048,28600414616834872,35423227444387756,22264842142166184,32030567377456160,33186517059314140,38813530042463952⟩,⟨9220017758785086,24561761683318928,26177863796694672,34065543011370176,21177772172910732,31408165632304364,31351019432532328,37640648713866976⟩,⟨3558861543329531,22289045246591328,23755295986933096,32510540308250816,16286332858933374,29711366789811832,28669431797248928,35855851691971288⟩,⟨3558861309217923,20178601778309376,23755295752821488,31524033671737208,16286332624821766,28198686676164628,28669431563137320,35046114004933220⟩,⟨3558861111629703,20178601580721156,23755295555233268,31524033474148988,16286332427233546,28198686478576408,28669431365549100,35046113807345000⟩,⟨2476506421299537,18120902790121516,23755278917949712,30562173094523488,16171232353432820,26723806958745640,28669414728265544,34256603153458140⟩,⟨2476502009487857,18120898378309836,20208812423363004,28334052173574656,15156803798500156,26086550386295136,26113967513442080,32666872777548728⟩,⟨2476501764308105,9898382003377884,11260722054916270,19690754283712512,10084682837715484,17653320009938462,18285016274424612,23857340201016912⟩,⟨6573314772,5236299915618679,6451065682273412,11687359024577316,7175466388701887,12462536736413538,13626525497660526,18913595845372176⟩]
private theorem credit : claim92 pk8_5_5_0_0 mn introIndices startCap (flat92 57757684245627760) qs92 = true := by decide +kernel
private theorem amount : price pk8_5_5_0_0 lg 57757684245627760 ≤ 132748529907032100 := by decide +kernel
theorem cert : Cert pk8_5_5_0_0 vx1 132748529907032100 := approve _ lg mn tickets _ success 57757684245627760 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk8_5_5_0_0 132748529907032100 ≤ 136795268974958706 := by decide +kernel
end pk8_5_5_0_0_v
namespace pk4_11_9_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1576678988834,142802288090,30003350071,945225846],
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
![0,953025968211,9115462700,1513853163],
![64597670102492,0,164716970344,0],
vx0,
![0,343130658779,0,1672],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153209674,114030066583,17927272170,480101402]
  | some i => match i.val with
    | 1 => ![339162328557,51041091099,8669966999,546762873]
    | 3 => ![714669792803,60411764944,13650727041,280738669]
    | 4 => ![603370894803,54961492473,11187855155,342906949]
    | 5 => vx12
    | 7 => ![1614577608278,113673908189,15954821621,562667710]
    | 9 => ![1670404340022,120075122946,19939316557,543654462]
    | 10 => vx12
    | 12 => ![1688416562294,120536352678,20216358545,537705346]
    | 13 => ![1614577608278,113673908189,16578821842,562667710]
    | 15 => ![1762234656838,122499688992,21351737875,513324686]
    | 16 => ![2541219260026,128230498078,24217656440,385315612]
    | 17 => vx12
    | 18 => ![1740875027726,116505802141,17795484173,520379360]
    | 23 => ![1798604816674,117494480598,18389314116,502918984]
    | 24 => ![1683267548794,113786307004,16041437780,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt3,rt0,rt271,rt272,rt273,rt0,rt0,rt0,rt2,rt0,rt2,rt1,rt6,rt2,rt3,rt0,rt0,rt1,(92630435,2943373),rt369,rt0,(232497599,1094206),rt256,rt199] [rt20,rt20,rt20,rt20,rt20,rt20,rt27,rt27,(137023728,1948552),(137023728,1948552),rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt257,rt257,rt256,rt199],
quote90 11937 60410981488 8061158382 238700601 1059155 206829142 1239249 147659008 1790895 120802839 2227494 [rt0,(231376797,1100539),rt3,(217353957,1179777),(196511801,1314458),(144902612,1829830),rt2,rt0,rt0,rt0,rt1,rt0,rt1,rt3,rt1,rt2,rt1,rt1,rt1,(104349871,2593876),(55948537,4960525),rt2,(237929180,1063515),(139412658,1912554),(137540746,1940761)] [rt274,rt274,rt274,rt274,rt274,rt274,rt98,rt98,(157127983,1682695),(157127983,1682695),rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt98,(91748045,2973954),(139412729,1912553),(139412729,1912553),(139412658,1912554),(137540746,1940761)],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt403,rt3,rt3,(180037718,1450988),(162773832,1618181),rt353,rt3,rt1,rt0,rt0,(215906370,1187957),rt0,rt6,rt3,rt0,rt1,rt8,rt2,rt0,(98554878,2759842),(53826782,5162483),rt1,rt1,(137838938,1936268),(137314068,1944177)] [rt33,rt33,rt33,rt33,rt33,rt33,rt99,rt99,(151169167,1750785),(151169167,1750785),rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt99,(88268653,3094540),(137839009,1936267),(137839009,1936267),(137838938,1936268),(137314068,1944177)],
quote90 11937 113673112260 5126234290 135210282 1975877 0 0 0 0 0 0 [rt12,rt3,rt3,rt4,rt8,rt3,rt0,rt3,rt18,rt1,rt4,rt4,rt3,rt1,rt8,rt87,rt3,rt8,rt18,rt404,rt354,rt2,(239684313,1053597),rt215,rt138] [rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt3,rt4,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt355,rt216,rt216,rt215,rt138],
quote90 11937 113673112260 5374504535 135210282 1975877 0 0 0 0 0 0 [rt1,rt3,rt0,rt0,rt4,rt3,rt3,rt0,rt3,rt0,(236897755,1069343),rt2,rt0,rt6,rt0,rt3,rt1,rt3,rt0,rt404,rt354,rt2,rt1,rt215,rt138] [rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,(170856439,1527078),(170856439,1527078),rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt355,rt216,rt216,rt215,rt138],
quote90 11937 120074313960 4779651462 168977188 1547297 0 0 0 0 0 0 [rt1,rt3,rt0,rt1,rt4,(201407176,1273887),rt3,rt0,rt0,rt2,rt1,rt2,rt0,rt2,rt1,rt1,rt1,rt4,rt2,(117512110,2290716),(61901084,4468606),rt6,rt1,(142987068,1858694),(138176686,1931178)] [rt275,rt275,rt275,rt275,rt275,rt275,rt90,rt90,(173845342,1502308),(173845342,1502308),rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,(142987139,1858693),(142987139,1858693),(142987068,1858694),(138176686,1931178)],
quote90 11937 113673112260 5478213892 135210282 1975877 0 0 0 0 0 0 [rt12,rt0,rt0,rt0,rt1,rt8,rt3,rt1,rt0,rt8,rt0,rt4,rt3,rt0,rt1,rt0,rt3,rt3,rt1,rt404,rt354,rt0,(239684313,1053597),rt215,rt138] [rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt3,rt0,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt355,rt216,rt216,rt215,rt138],
quote90 11937 120535566025 4570408084 171324998 1523195 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt1,rt3,rt4,rt2,rt1,rt4,rt3,rt0,rt2,rt0,rt0,rt1,rt4,rt2,rt0,(118163973,2278192),(62244462,4444417),rt2,(244331572,1027337),(143164092,1856027),(138213371,1930626)] [rt276,rt276,rt276,rt276,rt276,rt276,rt91,rt91,(174809696,1494315),(174809696,1494315),rt91,rt91,rt91,rt91,rt91,rt91,rt91,rt91,rt91,rt91,rt91,(143164163,1856026),(143164163,1856026),(143164092,1856027),(138213371,1930626)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt8,rt3,rt4,rt4,rt115,rt8,rt8,rt18,rt3,rt0,rt18,rt0,rt12,rt0,rt12,rt8,rt0,rt2,(109605064,2468497),rt354,rt2,rt0,(140839787,1891050),rt138] [rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt0,(170856439,1527078),rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt355,(140839858,1891049),(140839858,1891049),(140839787,1891050),rt138],
quote90 11937 122498886951 4428068563 180946855 1443453 0 0 0 0 0 0 [rt4,rt12,rt4,rt4,rt3,rt4,rt4,rt3,rt0,rt0,rt12,rt0,rt3,rt0,rt8,rt1,rt8,rt3,rt18,(120835453,2226868),(63651700,4345285),rt1,(245569717,1020341),(143889574,1845095),(138363713,1928360)] [rt277,rt277,rt277,rt277,rt277,rt277,rt92,rt92,rt3,rt3,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,(143889645,1845094),(143889645,1845094),(143889574,1845095),(138363713,1928360)],
quote90 11937 128229709025 1401974820 205234301 1248261 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt4,rt1,rt1,rt3,rt1,rt1,rt0,rt0,rt1,(127578791,2097314),(78501948,3497772),rt2,(248695038,1002681),(145720832,1817501),(139950240,1904454)] [rt278,rt278,rt278,rt278,rt278,rt278,rt100,rt100,rt1,(220467835,1162182),rt100,rt100,rt100,rt100,rt100,rt100,rt100,rt100,rt100,rt100,(128732594,2075147),(145720902,1817500),(145720902,1817500),(145720832,1817501),(139950240,1904454)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt4,rt3,rt3,rt18,rt3,rt3,rt0,rt4,rt1,rt1,rt1,rt1,rt3,rt0,rt3,rt3,rt3,rt0,rt404,rt354,rt3,rt1,rt215,rt138] [rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt3,rt0,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt355,rt216,rt216,rt215,rt138],
quote90 11937 116505003801 5305680355 150809115 1754899 0 0 0 0 0 0 [rt0,rt0,rt3,rt2,rt3,(179752302,1453353),rt1,rt0,rt6,rt6,(246385705,1015730),rt0,rt3,rt2,rt2,rt0,rt3,rt0,rt3,(112467798,2400198),(63244509,4373969),rt0,(241691579,1042255),(141617207,1879336),(138320211,1929016)] [rt279,rt279,rt279,rt279,rt279,rt279,rt101,rt101,(177618267,1471039),rt0,rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt101,(103712454,2610239),(141617278,1879335),(141617278,1879335),(141617207,1879336),(138320211,1929016)],
quote90 11937 117493683299 2595511719 155841573 1697395 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,rt1,rt3,rt1,rt1,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt3,rt1,rt3,rt3,(113865045,2366862),(64345044,4296443),rt1,(242339158,1038595),(141996651,1873618),(138437787,1927244)] [rt280,rt280,rt280,rt280,rt280,rt280,rt102,rt102,(180709051,1445424),(180709051,1445424),rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,(105517183,2566026),(141996722,1873617),(141996722,1873617),(141996651,1873618),(138437787,1927244)],
quote90 11937 113785499860 1611338205 135944316 1964816 0 0 0 0 0 0 [rt2,(258732812,963170),rt2,rt405,rt406,(162034662,1626627),rt4,rt4,rt0,rt1,rt3,rt1,rt3,rt0,rt0,rt1,rt0,rt0,rt3,(108340630,2498664),(62146303,4451332),rt2,rt1,(140496411,1896224),(138202884,1930784)] [rt43,rt43,rt43,rt43,rt43,rt43,rt103,rt103,(174534025,1496600),(174534025,1496600),rt103,rt103,rt103,rt103,rt103,rt103,rt103,rt103,rt103,rt103,(101911545,2662477),(140496482,1896223),(140496482,1896223),(140496411,1896224),(138202884,1930784)],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt3,rt3,rt0,rt0,rt3,(181083492,1442321),rt0,rt1,rt0,rt0,(247065024,1011891),rt1,rt2,rt1,rt3,rt3,rt1,rt1,rt3,(112777887,2392799),(65918712,4188513),rt2,rt1,(141701417,1878067),(138605910,1924711)] [rt104,rt104,rt104,rt104,rt104,rt104,rt105,rt105,(185128599,1408797),(185128599,1408797),rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,(108097785,2504458),(141701488,1878066),(141701488,1878066),(141701417,1878067),(138605910,1924711)]]
private theorem success : checkAll pk4_11_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22103917617517916,40574913328455248,35930909288258768,48159580313394688,30763581329921164,44484267468495424,42691263998559616,50169625451332464⟩,⟨22103916376225980,37176732173049744,31506270712329760,43115234322095248,27902798326496008,40379826018167232,36440288741999584,45453464246612512⟩,⟨20002666735121016,27698003843227840,28187792498091944,35516404537368504,25872589690631460,33532632778455748,31610778389363648,37970781720865904⟩,⟨12788613685905272,26901467434760984,28187790983271232,34757827390412148,23281140872594784,32739749610684804,31610776874542936,37312464071731800⟩,⟨10229352465071866,25102364498893604,26787864161374256,33120668848767624,21287270607220284,30880444134913088,30408664541281188,35821177422689764⟩,⟨8904962114859747,25102364382296256,23476161705516368,31517007862195412,20030688883560556,30223844059677108,28003905645558508,34456209877361832⟩,⟨7868418293278242,22088048013600636,23476160108563416,30020615612766316,18929426712259568,27846997536935748,27655616053217700,33006610256151432⟩,⟨7868418110103662,22088047830426056,21525192198478192,29029044479696028,18007675827503208,27367084893483244,26144871368761256,32083940649459968⟩,⟨2799485542618190,20702658620340968,19574222572568304,27850953745220192,14011403753646782,26026287354900156,23878199319167208,30647083076838288⟩,⟨2799485344414434,18685399483802252,19574222374364548,26918364119111996,14011403555443026,24672497455146724,23878199120963452,29884391751009620⟩,⟨2799485176641566,18685399316029384,19574222206591680,26918363951339128,14011403387670158,24672497287373856,23878198953190584,29884391583236752⟩,⟨2212145563541673,16718570238631444,19574220594070328,26009087646610952,13937947804260960,23352550715841568,23878197340669232,29140766121281112⟩,⟨2212143829939257,16718568505029028,16680539688713134,24460666345011952,13069368126901560,22861143020964328,21811046783422060,27900847340468888⟩,⟨2212143434256541,10077895963148886,10893180949520866,17076931948803030,8726478012433922,15623052191619400,15345897334887030,20502019946713096⟩,⟨12132934092,4922492591779588,5373623413128359,10296103871973854,6137873822017922,11110837478162106,11511485102212190,16484448758356372⟩]
private theorem credit : claim92 pk4_11_9_8_0 mn introIndices startCap (flat92 51365668962855056) qs92 = true := by decide +kernel
private theorem amount : price pk4_11_9_8_0 lg 51365668962855056 ≤ 96541792880736010 := by decide +kernel
theorem cert : Cert pk4_11_9_8_0 vx1 96541792880736010 := approve _ lg mn tickets _ success 51365668962855056 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk4_11_9_8_0 96541792880736010 ≤ 100383973014039600 := by decide +kernel
end pk4_11_9_8_0_v
namespace pk8_7_5_4_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1491518034,2187915859,289993608],
vx0,
![3435179649802,61778328713,30549099758,0],
vx0,
![48245604885524,1375689068334,324202050809,0],
![0,0,0,911312243],
vx0,
vx0,
vx0,
![0,0,0,910435757],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![17712381341001,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153209673,114030046303,17927271768,480101275]
  | some i => match i.val with
    | 1 => ![339162323400,51041091099,8669966999,546762885]
    | 3 => ![758410241777,58609578080,12905646039,266528067]
    | 4 => ![603370934033,54961492473,11187855120,342906949]
    | 5 => ![1614577591110,113673951043,15386827296,562668973]
    | 7 => ![1614577591110,113673951043,15573434269,562667710]
    | 9 => ![1644534278154,123470074884,22626141031,552198818]
    | 10 => ![1614577591110,113673951043,15386827296,562667710]
    | 12 => ![1677734950734,120561438260,21115473269,541233306]
    | 13 => ![1614577591110,113673951043,16578821647,562668973]
    | 15 => ![1768770308646,120027618696,20787221603,511166080]
    | 16 => ![2505369155604,134683885963,23876006136,446869928]
    | 17 => ![1614577591110,113673951043,15954821628,562667710]
    | 18 => ![1737988902673,115915311319,17972763607,521332728]
    | 23 => ![1841650786673,122044994359,17550817378,491019862]
    | 24 => ![1683267589674,119028812059,16041437659,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(151041960,1752239),rt4,rt271,rt272,rt273,(144406462,1837306),(71311804,3863745),rt3,rt2,rt1,rt0,rt2,rt1,rt2,rt0,rt1,rt3,rt2,rt2,rt3,rt26,rt2,rt281,rt48] [rt20,rt20,rt20,rt20,rt20,rt20,(51117280,5443045),(51117280,5443045),rt0,rt0,rt2,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt1,rt13,rt13,rt13,rt13,rt281,rt48],
quote90 11937 58608793311 8096255463 253051822 983144 195540038 1322511 156696328 1687628 114209203 2358651 [rt0,rt0,rt1,(206064853,1243568),(186305214,1399046),(137376542,1943235),(197352450,1307491),(97457971,2791660),rt3,rt0,rt1,rt2,rt4,rt6,rt1,rt3,rt0,rt3,rt3,rt1,rt1,rt6,rt2,(158026502,1672428),(144185465,1840636)] [rt282,rt282,rt282,rt282,rt282,rt282,(69859223,3943089),(69859223,3943089),rt2,rt2,rt2,rt139,rt139,rt139,rt1,rt139,rt139,rt139,rt2,rt139,rt139,rt139,rt139,(158026502,1672428),(144185465,1840636)],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt403,rt3,rt1,rt0,rt4,rt353,rt4,(86854323,3144253),rt2,rt0,rt1,rt6,rt1,rt2,rt1,rt0,rt1,rt4,rt0,rt0,rt0,rt6,rt2,rt407,rt217] [rt33,rt33,rt33,rt33,rt33,rt33,(62258378,4443437),(62258378,4443437),rt2,rt2,rt1,rt53,rt53,rt53,rt2,rt53,rt53,rt53,rt2,rt53,rt53,rt53,rt53,rt407,rt217],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt12,rt12,rt12,rt12,rt3,(155422436,1702184),rt1,(108486017,2495196),rt8,rt1,rt1,rt3,rt8,rt3,rt3,rt12,rt4,rt4,rt8,rt0,rt0,rt2,rt4,rt408,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt140,rt140,rt0,rt3,rt0,rt16,rt16,rt16,rt3,rt16,rt16,rt13,rt3,rt16,rt13,rt16,rt409,rt408,rt25],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt4,rt0,rt4,rt0,rt0,rt3,(222016831,1153429),(109637912,2467713),rt3,rt4,rt0,rt6,rt0,rt0,rt0,rt3,rt3,rt0,rt1,rt2,rt0,rt6,rt2,rt73,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt140,rt140,rt2,rt2,rt1,rt16,rt16,rt16,rt2,rt16,rt16,rt16,rt6,rt16,rt16,rt16,rt16,rt73,rt25],
quote90 11937 123469292162 4655847153 191746887 1353947 0 0 0 0 0 0 [rt4,rt3,rt0,rt1,rt0,rt1,rt3,(153173139,1727886),rt0,rt1,rt0,rt0,rt1,rt0,rt2,rt0,rt1,rt3,rt1,rt1,rt6,rt6,rt6,(158748827,1664174),(144679632,1833190)] [rt283,rt283,rt283,rt283,rt283,rt283,(109796644,2463926),(109796644,2463926),rt0,rt0,rt1,rt141,rt141,rt141,rt2,rt141,rt141,rt141,rt0,rt141,rt141,rt141,rt141,(158748827,1664174),(144679632,1833190)],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt18,rt1,rt4,rt0,rt0,rt8,rt0,(108486017,2495196),rt0,rt18,rt0,rt4,rt3,rt0,rt3,rt4,rt0,rt3,rt0,rt1,rt0,rt6,rt2,rt73,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt140,rt140,rt0,rt1,rt4,rt16,rt16,rt13,rt8,rt16,rt16,rt16,rt8,rt13,rt13,rt16,rt409,rt73,rt25],
quote90 11937 120560656120 4569454565 178944618 1460047 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt1,rt1,rt0,(143848029,1845721),rt3,rt1,rt1,rt0,rt1,rt0,rt3,rt3,rt0,rt2,rt0,rt0,rt2,rt6,(412273119,561224),(158847665,1663045),(144747251,1832171)] [rt284,rt284,rt284,rt284,rt284,rt284,(103112274,2627648),(103112274,2627648),rt0,rt0,rt4,rt142,rt142,rt142,rt1,rt142,rt142,rt142,rt0,rt142,rt142,rt142,rt142,(158847665,1663045),(144747251,1832171)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt8,rt8,rt18,rt18,rt3,rt8,(115844007,2322764),rt4,rt0,rt12,rt3,rt3,rt12,rt0,rt12,rt8,rt0,rt0,rt3,rt2,rt6,rt2,rt408,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt140,rt140,rt3,rt8,rt1,rt16,rt13,rt13,rt2,rt16,rt16,rt13,rt1,rt13,rt16,rt16,rt16,rt408,rt25],
quote90 11937 120026824584 4523332973 176162824 1483101 0 0 0 0 0 0 [rt4,rt8,rt12,rt8,rt0,rt1,rt4,rt8,rt1,rt1,rt3,rt3,rt3,rt3,rt4,rt3,rt4,rt4,rt8,rt1,rt1,rt4,rt6,rt410,rt411] [rt18,rt18,rt18,rt18,rt18,rt18,(101659833,2669779),(101659833,2669779),rt3,rt0,rt1,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt409,rt410,rt411],
quote90 11937 134683009309 1017065557 202338964 1266165 0 0 0 0 0 0 [rt2,rt0,rt3,rt3,rt0,rt0,rt0,(160888355,1639726),rt1,rt1,rt1,rt1,rt0,rt2,rt4,rt0,rt0,rt0,rt0,rt1,rt0,rt6,rt1,(161311522,1634891),rt285] [rt64,rt64,rt64,rt64,rt64,rt64,(115327021,2332696),(115327021,2332696),(287769665,861078),rt2,rt2,rt143,rt143,rt143,rt6,rt143,rt143,rt143,rt2,rt143,rt143,rt143,rt143,(161311522,1634891),rt285],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt0,rt0,rt8,rt4,rt74,rt4,(111992155,2411546),rt3,rt3,rt4,rt1,rt1,rt3,rt3,rt4,rt0,rt3,rt3,rt3,rt6,rt1,rt6,rt73,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt140,rt140,rt0,rt0,rt0,rt16,rt16,rt13,rt3,rt16,rt16,rt16,rt3,rt13,rt16,rt16,rt16,rt73,rt25],
quote90 11937 115914485891 5325285451 152311485 1737732 0 0 0 0 0 0 [rt0,rt0,rt3,rt2,rt0,rt0,rt1,(124448587,2157452),rt0,rt1,rt1,rt0,rt1,rt3,rt1,rt3,rt1,rt0,rt2,rt2,rt3,rt2,rt6,(159027040,1660995),(144869968,1830322)] [rt286,rt286,rt286,rt286,rt286,rt286,(89206479,3062037),(89206479,3062037),rt1,rt1,rt1,rt144,rt144,rt144,rt2,rt144,rt144,rt144,rt1,rt144,rt144,rt144,rt144,(159027040,1660995),(144869968,1830322)],
quote90 11937 122044006261 2344711976 148735670 1778592 0 0 0 0 0 0 [rt2,rt0,rt1,rt3,rt1,rt3,rt1,(121843980,2207492),rt3,rt1,rt3,rt2,rt1,rt2,rt0,rt1,rt0,rt0,rt1,rt2,rt0,rt6,rt2,(159335640,1657469),rt287] [rt65,rt65,rt65,rt65,rt65,rt65,(87339460,3126743),(87339460,3126743),rt1,rt1,rt2,rt145,rt145,rt145,rt2,rt145,rt145,rt145,rt2,rt145,rt145,rt145,rt145,(159335640,1657469),rt287],
quote90 11937 119027961048 1269785649 135944316 1964816 0 0 0 0 0 0 [rt1,rt1,rt1,rt405,rt406,rt3,rt0,(112526821,2398789),rt3,rt6,rt0,rt0,rt3,rt0,rt4,rt3,rt3,rt3,rt4,rt2,rt0,rt6,rt2,(158864135,1662856),rt288] [rt43,rt43,rt43,rt43,rt43,rt43,(80660789,3397011),(80660789,3397011),rt2,rt2,rt2,rt146,rt146,rt146,rt2,rt146,rt146,rt146,rt2,rt146,rt146,rt146,rt146,(158864135,1662856),rt288],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt0,rt4,rt0,(124167773,2162847),rt1,rt3,rt3,rt1,rt3,rt2,rt3,rt3,rt0,rt4,rt4,rt2,rt1,rt6,rt2,(159453238,1656125),(145161545,1825929)] [rt104,rt104,rt104,rt104,rt104,rt104,rt31,rt31,rt2,rt1,rt2,rt147,rt147,rt147,rt2,rt147,rt147,rt147,rt1,rt147,rt147,rt147,rt147,(159453238,1656125),(145161545,1825929)]]
private theorem success : checkAll pk8_7_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22087300907942760,40558296618880088,35914292578683600,48142963603819520,30746964620345996,44467650758920256,42674647288984440,50153008741757296⟩,⟨22087300744349980,37160116541173744,31489655080453752,43098618690219232,27886182694620004,40363210386291216,36423673110123584,45436848614736512⟩,⟨12962931926593996,28504524924465636,28171176802009456,35499788841286064,25855973994548976,33516017082373252,31594162693281164,37954166024783408⟩,⟨12962925080196940,26895826873025728,28171169955612400,34741206362753356,23264519844935956,32723128583025968,31594155846884108,37295843044072960⟩,⟨10348982187205340,25094590258559360,26788597320998380,33107123664255860,21278424668494364,30867275989026024,30392040208000720,35804867288263236⟩,⟨8890758066331808,25094589773050696,23500673808731104,31504616497607896,20036442082839220,30211288488691608,27993334477561276,34440901719577684⟩,⟨8061493744495864,22079073616382020,23500668933806036,30015088655918760,18926288447744372,27837859557357004,27647740320418504,32992865208705108⟩,⟨8061493100996576,22079072972882732,21570771391642976,29023086132477380,18020888245641044,27357960085443136,26141992626068952,32071371964928148⟩,⟨2786910109920644,20694019344601860,19640865845814236,27846167401302956,13998828320949236,26017648079161048,23884124362101376,30636533676441540⟩,⟨2786910001634656,18676316787337708,19640865737528248,26921626272680216,13998828212663248,24663414758682184,23884124253815388,29875698715835536⟩,⟨2786909824187900,18676316609890952,19640865560081492,26921626095233460,13998828035216492,24663414581235428,23884124076368632,29875698538388780⟩,⟨2203449154908989,16709051745831182,19640860583775432,26020193624099060,13929251395628276,23343032223041308,23884119100062572,29133879581070700⟩,⟨2203444186024829,16709046776947022,16734620376746866,24468331675503588,13060668482987132,22851621292882324,21818276985104112,27894629555452400⟩,⟨2203443832761855,10039773115179356,10922149547195076,17089259162943400,8717778410939237,15613867083895310,15357999757474640,20504490135480992⟩,⟨10806427050,4922491265272546,5373622086621317,10296102545466812,6137872495510880,11110836151655064,11511483775705148,16484447431849330⟩]
private theorem credit : claim92 pk8_7_5_4_0 mn introIndices startCap (flat92 51349052226343936) qs92 = true := by decide +kernel
private theorem amount : price pk8_7_5_4_0 lg 51349052226343936 ≤ 119568268570974734 := by decide +kernel
theorem cert : Cert pk8_7_5_4_0 vx1 119568268570974734 := approve _ lg mn tickets _ success 51349052226343936 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk8_7_5_4_0 119568268570974734 ≤ 123615315403954614 := by decide +kernel
end pk8_7_5_4_0_v
namespace pk9_6_4_4_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1975168618,2713249731,235108990],
vx0,
![3285640736005,53281301845,28212279306,0],
![1140370906027,51821793749,326013537388,0],
![0,1331880650870,0,0],
![47254772893295,0,0,1073651352],
vx0,
vx0,
vx0,
vx0,
![0,0,0,893842644],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![17712381341001,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2489703080238,121687360050,23726710464,356842695]
  | some i => match i.val with
    | 1 => ![339162323400,51041091099,8669967039,546762951]
    | 3 => ![752909854801,58816751674,12999341726,264292701]
    | 4 => ![886935178801,69061264916,19684368421,202024043]
    | 5 => ![1696653576672,113546429466,16169004856,534985080]
    | 7 => ![1696653576672,113546429466,16169004856,534984794]
    | 9 => ![1747714139672,124197310040,22971321664,518120718]
    | 10 => ![1696653576672,113546429466,16169004861,534984794]
    | 12 => ![1767995433138,122331679980,21768020209,511422044]
    | 13 => ![1696653576672,113546429466,16578821642,534985080]
    | 15 => ![1938750793043,120252673249,20697668636,464178530]
    | 16 => ![2599332526672,136473154902,24771470261,351005245]
    | 17 => ![1696653576672,113546429466,16169004861,534984794]
    | 18 => ![1818190315672,116584808526,18368491008,497505114]
    | 23 => ![2194530031672,128764583070,20913731621,407814474]
    | 24 => ![1997663696573,125015924754,19037609826,450656938]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt3,rt0,rt271,rt272,rt273,(150973135,1753025),(74554605,3686615),rt0,rt2,rt3,rt0,rt2,rt3,rt6,rt0,rt1,rt0,rt2,rt1,rt0,rt6,rt2,rt281,rt48] [rt20,rt20,rt20,rt20,rt20,rt20,(53441767,5200193),(53441767,5200193),rt0,rt4,rt2,rt13,rt13,rt13,rt6,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt13,rt281,rt48],
quote90 11937 58815964622 8092220863 251472860 988695 196959670 1310746 155559864 1700614 115038369 2338869 [rt0,rt1,rt0,(207484484,1235546),(187588717,1388408),(138322963,1928974),(205090319,1249074),(101279141,2680821),rt0,rt1,rt1,rt6,rt0,rt1,rt0,rt1,rt3,rt0,rt0,rt2,rt3,rt6,rt2,(158010127,1672615),(144174263,1840805)] [rt289,rt289,rt289,rt289,rt289,rt289,(72598292,3793474),(72598292,3793474),rt2,rt1,rt2,rt148,rt148,rt148,rt2,rt148,rt148,rt148,rt1,rt148,rt148,rt148,rt148,(158010127,1672615),(144174263,1840805)],
quote90 11937 69060481417 7736794361 259337733 961043 250671290 991514 183251043 1424357 149921407 1765043 [rt1,rt0,rt3,rt0,rt1,rt1,rt3,(142544738,1865359),rt3,rt3,rt3,rt6,rt0,rt2,rt0,rt1,rt3,rt3,rt1,rt6,rt0,rt26,rt2,(158409119,1668056),(144447227,1836692)] [rt290,rt290,rt290,rt290,rt290,rt290,(102178056,2654747),(102178056,2654747),rt2,rt2,rt2,rt149,rt149,rt149,rt2,rt149,rt149,rt149,rt2,rt149,rt149,rt149,rt149,(158409119,1668056),(144447227,1836692)],
quote90 11937 113545450892 5130767637 137025394 1948526 0 0 0 0 0 0 [rt1,rt8,rt8,rt8,rt4,rt4,rt1,rt12,rt4,rt0,rt3,rt1,rt8,rt4,rt3,rt8,rt8,rt4,rt12,rt0,rt2,rt2,rt1,rt412,rt150] [rt11,rt11,rt11,rt11,rt11,rt11,rt31,rt31,rt1,rt4,rt3,rt28,rt13,rt28,rt3,rt28,rt13,rt28,rt1,rt28,rt28,rt28,rt28,rt412,rt150],
quote90 11937 113545450892 5378770050 137025394 1948526 0 0 0 0 0 0 [rt0,rt0,rt3,rt0,rt3,rt3,rt0,(116557075,2309064),rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt3,rt2,rt0,rt1,rt2,rt0,rt6,rt1,rt291,rt150] [rt11,rt11,rt11,rt11,rt11,rt11,rt31,rt31,rt1,rt6,rt0,rt28,rt28,rt28,rt2,rt28,rt28,rt28,rt1,rt28,rt28,rt28,rt28,rt291,rt150],
quote90 11937 124196519502 4629327431 194672147 1329704 0 0 0 0 0 0 [rt2,rt1,rt1,rt2,rt3,(232033490,1096829),rt3,(158546685,1666484),rt0,rt3,rt0,rt3,rt0,rt3,rt2,rt0,rt1,rt0,rt2,rt1,rt2,rt6,(414296945,557412),(159055991,1660664),(144889775,1830024)] [rt292,rt292,rt292,rt292,rt292,rt292,(112519844,2398956),(112519844,2398956),rt0,rt1,rt0,rt151,rt151,rt151,rt1,rt151,rt151,rt151,rt0,rt151,rt151,rt151,rt151,(159055991,1660664),(144889775,1830024)],
quote90 11937 113545450892 5482367526 137025394 1948526 0 0 0 0 0 0 [rt3,rt0,rt1,rt3,rt3,(163323220,1611903),rt1,(116557075,2309064),rt3,rt4,rt1,rt4,rt3,rt1,rt3,rt0,rt1,rt0,rt0,rt1,rt1,rt2,rt1,rt291,rt150] [rt11,rt11,rt11,rt11,rt11,rt11,rt31,rt31,rt3,rt1,rt4,rt28,rt13,rt13,rt4,rt28,rt13,rt28,rt8,rt13,rt28,rt28,rt28,rt291,rt150],
quote90 11937 122330886503 4502179047 184474676 1414216 0 0 0 0 0 0 [rt4,rt1,rt1,rt3,rt1,rt0,rt0,(151118898,1751360),rt4,rt0,rt2,rt0,rt2,rt0,rt0,rt4,rt0,rt2,rt0,rt1,rt2,rt6,rt6,(159116369,1659974),(144931081,1829401)] [rt293,rt293,rt293,rt293,rt293,rt293,(108324136,2499058),(108324136,2499058),rt3,rt2,rt0,rt152,rt152,rt152,rt0,rt152,rt152,rt152,rt0,rt152,rt152,rt152,rt152,(159116369,1659974),(144931081,1829401)],
quote90 11937 113545450892 5580072009 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt8,rt4,rt8,rt115,rt18,rt12,rt4,rt0,rt18,rt12,rt1,rt8,rt4,rt4,rt12,rt1,rt3,rt1,rt2,rt1,rt6,rt412,rt150] [rt11,rt11,rt11,rt11,rt11,rt11,rt31,rt31,rt12,rt8,rt3,rt28,rt28,rt13,rt1,rt28,rt28,rt28,rt3,rt13,rt28,rt13,rt28,rt412,rt150],
quote90 11937 120251879021 4514660183 175403901 1489391 0 0 0 0 0 0 [rt18,rt18,rt8,rt4,rt3,rt0,rt0,rt4,rt1,rt1,rt1,rt1,rt8,rt4,rt12,rt0,rt12,rt3,rt8,rt0,rt2,rt3,rt2,(159624706,1654166),(145278851,1824161)] [rt294,rt294,rt294,rt294,rt294,rt294,(103588067,2613847),(103588067,2613847),(247946267,1006912),rt3,rt1,rt13,rt13,rt13,rt1,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt1,(159624706,1654166),(145278851,1824161)],
quote90 11937 136472327226 910341089 209927643 1221740 0 0 0 0 0 0 [rt2,rt0,rt3,rt0,rt3,rt0,rt1,(169658713,1539509),rt3,rt0,rt0,rt2,rt1,rt2,rt3,rt0,rt1,rt4,rt0,rt2,rt0,rt6,rt1,(161591249,1631694),(146624232,1803888)] [rt295,rt295,rt295,rt295,rt295,rt295,(121613738,2211915),(121613738,2211915),rt1,rt1,rt2,rt153,rt153,rt153,rt2,rt153,rt153,rt153,rt0,rt153,rt153,rt153,rt153,(161591249,1631694),(146624232,1803888)],
quote90 11937 113545450892 5432123420 137025394 1948526 0 0 0 0 0 0 [rt3,rt4,rt4,rt4,rt8,(163323220,1611903),rt0,(116557075,2309064),rt4,rt4,rt18,rt3,rt4,rt3,rt0,rt12,rt1,rt3,rt0,rt0,rt6,rt2,rt2,rt291,rt150] [rt11,rt11,rt11,rt11,rt11,rt11,rt31,rt31,rt1,rt3,rt0,rt13,rt13,rt13,rt3,rt28,rt28,rt28,rt1,rt13,rt28,rt28,rt1,rt291,rt150],
quote90 11937 116583816942 5303063772 155665107 1699411 0 0 0 0 0 0 [rt3,rt0,rt1,(278310417,894336),rt3,rt3,rt2,(130134150,2052366),rt0,rt2,rt0,rt1,rt3,rt3,rt2,rt3,rt3,rt4,rt6,rt2,rt0,rt6,rt6,(159265798,1658267),(145033311,1827861)] [rt296,rt296,rt296,rt296,rt296,rt296,(93281971,2920793),(93281971,2920793),rt0,rt3,rt6,rt154,rt154,rt154,rt2,rt154,rt154,rt154,rt2,rt154,rt154,rt154,rt154,(159265798,1658267),(145033311,1827861)],
quote90 11937 128763787284 1974338407 177234943 1474216 0 0 0 0 0 0 [rt2,rt3,rt0,rt1,rt0,rt3,rt0,(145845512,1815622),rt4,rt3,rt3,rt2,rt0,rt2,rt0,rt3,rt3,rt0,rt1,rt6,rt2,rt2,rt2,(160386157,1645465),(145799787,1816311)] [rt297,rt297,rt297,rt297,rt297,rt297,(104544098,2589242),(104544098,2589242),rt2,rt2,rt6,rt155,rt155,rt155,rt1,rt155,rt155,rt155,rt2,rt155,rt155,rt155,rt155,(160386157,1645465),(145799787,1816311)],
quote90 11937 125014917495 879728346 161335606 1634615 0 0 0 0 0 0 [rt1,(307058170,793261),rt1,rt1,rt2,rt4,rt0,(134264513,1990128),rt1,rt1,rt1,rt2,rt0,rt1,rt0,rt1,rt0,rt3,rt3,rt2,rt0,rt6,rt2,(159800089,1652161),(145398837,1822353)] [rt298,rt298,rt298,rt298,rt298,rt298,(96242674,2826911),(96242674,2826911),rt2,rt2,rt1,rt156,rt156,rt156,rt2,rt156,rt156,rt156,rt2,rt156,rt156,rt156,rt156,(159800089,1652161),(145398837,1822353)],
quote90 11937 121686488544 4493635924 201073747 1276650 0 0 0 0 0 0 [rt6,rt3,rt4,rt1,rt0,(239663680,1053714),rt3,(163209579,1613202),rt4,rt0,rt1,rt2,rt1,rt2,rt4,rt3,rt0,rt3,rt3,rt2,rt3,rt6,rt1,(161264884,1635424),(146400954,1807253)] [rt299,rt299,rt299,rt299,rt299,rt299,(106874919,2533633),(106874919,2533633),rt2,rt2,rt1,rt157,rt157,rt157,rt1,rt157,rt157,rt157,rt2,rt157,rt157,rt157,rt157,(161264884,1635424),(146400954,1807253)]]
private theorem success : checkAll pk9_6_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30082129878396904,48553125589334232,43909121549137744,56137792574273664,38741793590800144,52462479729374400,50669476259438584,58147837712211440⟩,⟨30082129137880704,45154944934704464,39484483473984472,51093447083749960,35881011088150724,48358038779821936,44418501503654304,53431677008267240⟩,⟨25421058197560128,35385499889122996,36166003803651024,43494615842927624,32608694829822996,41485186972180736,39588989694922728,45948993026424968⟩,⟨20230840518237308,34354076785178716,36165987822166760,42736024229307712,31035228759872896,40566376189996288,39588973713438464,45290660910627320⟩,⟨17619894580161230,32504417309327148,34717321599066708,41050950090599264,28995675039899384,38660470572223544,38364566992727032,43781345265848592⟩,⟨16339267536268268,32504414865646404,31297833751604872,39341641090664096,27702970271248396,37960916621395488,35900677930426676,42369039838808896⟩,⟨15225172816038412,29496086455425152,31297817512545920,37844683127071696,26578900935578400,35547616219496076,35546596754535276,40909840379404448⟩,⟨15225171731635844,29496085371022584,29288735841079912,36801107458713312,25632755841214168,35043320988087596,33997558871789512,39953023456988336⟩,⟨10196596682686940,27960958760223748,27279636177955112,35570673520553080,21667792704676844,33643761574376200,31682037177975820,38466069216185120⟩,⟨10196596201054520,25959340016333660,27279635696322692,34636471648205400,21667792223044424,32294356149679064,31682036696343400,37701670758416432⟩,⟨10196596014932348,25959339830211488,27279635510200520,34636471462083228,21667792036922252,32294355963556892,31682036510221228,37701670572294264⟩,⟨9416095265902122,24007745344737544,27279618830427800,33725608426363128,21547195595204492,30978669464296072,31682019830448508,36956365865788696⟩,⟨9416076758239154,24007726837074576,24302346395343888,29680271554995412,20648577063148756,30462286207036180,29571344131363312,35674574361374652⟩,⟨9416076470971958,15859379807801446,18347838253234796,23700507332053568,16155576653917716,23080056144541848,22940477511380092,27770131561769724⟩,⟨9129009964,6107069923876880,7692743481389745,13799804276256662,9777076962649116,15950952174047486,17469811315028896,23643686526427272⟩]
private theorem credit : claim92 pk9_6_4_4_0 mn introIndices startCap (flat92 59343881601601928) qs92 = true := by decide +kernel
private theorem amount : price pk9_6_4_4_0 lg 59343881601601928 ≤ 127576991962380066 := by decide +kernel
theorem cert : Cert pk9_6_4_4_0 vx1 127576991962380066 := approve _ lg mn tickets _ success 59343881601601928 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk9_6_4_4_0 127576991962380066 ≤ 131911930129956216 := by decide +kernel
end pk9_6_4_4_0_v
namespace pk8_7_5_5_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1847507250,2995889273,207426158],
vx0,
![4353894840530,54439285592,44291232760,0],
![0,43680756097,0,0],
![47326889694796,1338991366142,0,0],
![0,0,309651944392,944702320],
![0,0,0,891237431],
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
![17712381341000,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905250864,113832986971,16762258263,554984107]
  | some i => match i.val with
    | 1 => ![339162323400,51041091099,8669966999,546762873]
    | 3 => ![767455579013,58268899848,12751569610,270204070]
    | 4 => ![603370934033,54961492473,11187855120,347005711]
    | 5 => ![1614577591110,113673951043,15386827296,562668257]
    | 7 => ![1614577591110,113673951043,15573434266,562668257]
    | 9 => ![1650927728674,123303891436,21914637969,560733917]
    | 10 => ![1614577591110,113673951043,15386827296,562668257]
    | 12 => ![1681201877844,121154426292,20822146954,559121967]
    | 13 => ![1614577591110,113673951043,16578821642,562668257]
    | 15 => ![1918330747674,119549825382,19904350506,546497112]
    | 16 => ![2720958209064,138789350707,28582567689,503767917]
    | 17 => ![1614577591110,113673951043,15954821628,562668257]
    | 18 => ![1762450522674,115846373611,17394088881,554796307]
    | 23 => ![2095969146674,126887888383,19974453684,537039817]
    | 24 => ![1768770313636,120657083731,16856272857,554459832]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt4,(183619641,1421302),rt271,rt272,rt273,(154506129,1712654),(76299294,3602321),rt0,rt2,rt1,rt1,rt2,rt1,rt1,rt0,rt0,rt3,rt2,rt2,rt3,rt6,rt2,rt281,rt48] [rt20,rt20,rt20,rt20,rt20,rt20,(54692384,5077702),(54692384,5077702),rt3,rt3,rt2,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt13,rt281,rt48],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt1,(216874259,1182488),rt1,(203730361,1256759),(184194578,1416538),(135820214,1966686),(205526162,1246611),(101494372,2674578),rt0,rt4,rt1,rt2,rt3,rt2,rt3,rt3,rt4,rt1,rt0,rt2,rt0,rt6,rt1,(158053430,1672120),rt300] [rt66,rt66,rt66,rt66,rt66,rt66,(72752572,3785047),(72752572,3785047),rt1,rt2,rt2,rt158,rt158,rt158,rt0,rt158,rt158,rt158,rt1,rt158,rt158,rt158,rt158,(158053430,1672120),rt300],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt403,rt4,rt0,rt4,rt3,rt353,rt0,(91841813,2970704),rt1,rt1,rt0,rt6,rt0,rt2,rt4,rt0,rt4,rt0,rt0,rt2,rt3,rt26,rt1,rt407,rt217] [rt33,rt33,rt33,rt33,rt33,rt33,(65833482,4193821),(65833482,4193821),rt1,rt1,rt2,rt53,rt53,rt53,rt2,rt53,rt53,rt53,rt2,rt53,rt53,rt53,rt53,rt407,rt217],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt12,rt3,rt8,rt3,rt4,rt3,rt1,(113473507,2376203),rt12,rt0,rt3,rt1,rt12,rt0,rt4,rt8,rt8,rt87,rt4,rt4,rt0,rt2,rt0,rt73,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt31,rt31,rt0,rt0,rt0,rt13,rt16,rt16,rt3,rt13,rt16,rt13,rt0,rt13,rt16,rt13,rt16,rt73,rt25],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt3,(235961072,1074636),rt3,rt3,rt4,(114625402,2348721),rt1,rt0,rt0,rt2,rt3,rt3,rt0,rt1,rt0,rt0,rt0,rt2,rt3,rt26,rt0,rt73,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt31,rt31,rt1,rt2,rt2,rt16,rt16,rt16,rt1,rt16,rt16,rt16,rt1,rt16,rt16,rt16,rt16,rt73,rt25],
quote90 11937 123303107336 4661907398 185717200 1403919 0 0 0 0 0 0 [rt1,rt0,rt4,rt3,rt1,(221359917,1157141),rt1,(153768635,1721082),rt0,rt1,rt0,rt1,rt0,rt3,rt1,rt3,rt1,rt2,rt2,rt2,rt2,rt6,rt2,(158767860,1663957),(144692654,1832994)] [rt301,rt301,rt301,rt301,rt301,rt301,(110223504,2453742),(110223504,2453742),rt3,rt0,rt2,rt159,rt159,rt159,rt2,rt159,rt159,rt159,rt3,rt159,rt159,rt159,rt159,(158767860,1663957),(144692654,1832994)],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt8,rt0,rt0,rt0,rt0,rt8,rt3,(113473507,2376203),rt0,rt12,rt0,rt12,rt4,rt0,rt3,rt0,rt4,rt0,rt1,rt2,rt0,rt2,rt1,rt73,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt31,rt31,rt0,rt0,rt8,rt16,rt16,rt16,rt8,rt16,rt13,rt13,rt8,rt13,rt16,rt13,rt16,rt73,rt25],
quote90 11937 121153642297 4546918824 176458802 1480648 0 0 0 0 0 0 [rt0,rt1,rt1,rt0,rt3,rt3,rt1,(147024863,1798141),rt0,rt4,rt2,rt3,rt1,rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt2,rt6,rt2,(158857986,1662927),(144754312,1832065)] [rt302,rt302,rt302,rt302,rt302,rt302,(105389473,2569073),(105389473,2569073),rt3,rt0,rt0,rt160,rt160,rt160,rt3,rt160,rt160,rt160,rt3,rt160,rt160,rt160,rt160,(158857986,1662927),(144754312,1832065)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt4,rt18,rt8,rt8,rt4,rt115,rt4,rt12,rt3,rt3,rt12,rt8,rt3,rt8,rt0,rt8,rt12,rt0,rt1,rt0,rt0,rt1,rt0,rt73,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt31,rt31,rt4,rt12,rt3,rt16,rt16,rt16,rt3,rt16,rt13,rt16,rt0,rt16,rt16,rt16,rt1,rt73,rt25],
quote90 11937 119549030272 4541745451 168680866 1550683 0 0 0 0 0 0 [rt8,rt4,rt4,rt18,rt0,(201053984,1276814),rt1,rt12,rt3,rt1,rt3,rt1,rt12,rt0,rt4,rt0,rt4,rt8,rt87,rt1,rt2,rt3,rt1,(159563915,1654860),(145237263,1824788)] [rt303,rt303,rt303,rt303,rt303,rt303,(101328427,2679392),(101328427,2679392),rt0,rt0,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt409,(159563915,1654860),(145237263,1824788)],
quote90 11937 138788410878 772197502 202924386 1261313 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt1,rt1,rt1,(194928695,1327578),rt4,rt0,rt0,rt1,rt0,rt2,rt0,rt0,rt3,rt0,rt0,rt1,rt0,rt26,rt2,(161953328,1627557),(146871942,1800156)] [rt304,rt304,rt304,rt304,rt304,rt304,(139727618,1907809),(139727618,1907809),rt1,rt1,rt1,rt161,rt161,rt161,rt2,rt161,rt161,rt161,rt1,rt161,rt161,rt161,rt161,(161953328,1627557),(146871942,1800156)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt4,rt1,rt18,rt3,rt74,rt3,(116979645,2300946),rt3,rt1,rt12,rt3,rt0,rt0,rt3,rt12,rt3,rt1,rt3,rt1,rt1,rt2,rt2,rt73,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt31,rt31,rt0,rt1,rt3,rt13,rt16,rt16,rt0,rt13,rt13,rt16,rt1,rt16,rt13,rt16,rt16,rt73,rt25],
quote90 11937 115845532058 5327574707 147407462 1793769 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt1,rt0,rt1,(125864011,2130258),rt0,rt2,rt3,rt3,rt3,rt1,rt2,rt0,rt0,rt3,rt1,rt2,rt1,rt6,rt6,(159099862,1660163),(144919788,1829571)] [rt305,rt305,rt305,rt305,rt305,rt305,(90221075,3026874),(90221075,3026874),rt0,rt0,rt2,rt162,rt162,rt162,rt1,rt162,rt162,rt162,rt2,rt162,rt162,rt162,rt162,(159099862,1660163),(144919788,1829571)],
quote90 11937 126886920490 2077785506 169274960 1543894 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt3,rt3,rt1,(141792188,1876699),rt0,rt1,rt0,rt2,rt1,rt2,rt0,rt1,rt0,rt0,rt3,rt2,rt0,rt6,rt2,(160092743,1648817),(145599052,1819336)] [rt306,rt306,rt306,rt306,rt306,rt306,(101638618,2670394),(101638618,2670394),rt2,rt2,rt2,rt163,rt163,rt163,rt2,rt163,rt163,rt163,rt2,rt163,rt163,rt163,rt163,(160092743,1648817),(145599052,1819336)],
quote90 11937 120656166165 1163706157 142849699 1860764 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt1,rt3,rt1,(122544159,2194040),rt4,rt1,rt0,rt1,rt3,rt3,rt3,rt3,rt0,rt0,rt0,rt2,rt3,rt6,rt2,rt410,rt411] [rt18,rt18,rt18,rt18,rt18,rt18,(87841358,3109349),(87841358,3109349),rt2,rt6,rt2,rt164,rt164,rt164,rt6,rt164,rt164,rt164,rt0,rt164,rt164,rt164,rt164,rt410,rt411],
quote90 11937 113832021980 2733936166 142052965 1872770 0 0 0 0 0 0 [rt1,rt0,rt4,rt0,rt1,(169315678,1543429),rt3,(121963822,2205189),rt3,rt3,rt0,rt1,rt3,rt2,rt4,rt4,rt1,rt1,rt0,rt2,rt3,rt26,rt1,(159089308,1660283),(144912567,1829680)] [rt307,rt307,rt307,rt307,rt307,rt307,(81237097,3373492),(81237097,3373492),rt1,rt1,rt1,rt165,rt165,rt165,rt2,rt165,rt165,rt165,rt2,rt165,rt165,rt165,rt165,(159089308,1660283),(144912567,1829680)]]
private theorem success : checkAll pk8_7_5_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20216563032778812,38687558743716144,34043554703519656,46272225728655584,28876226745182052,42596912883756304,40803909413820496,48282270866593344⟩,⟨20216562043677716,35289377840501472,29618916379781488,41227879989546976,26015443993947744,38492471685618944,34552934409451316,43566109914064256⟩,⟨11092193225921758,26633786223793404,26300438101337208,33629050140613804,23985235293876716,31645278381701012,29723423992608920,36083427324111168⟩,⟨11092187631636862,25025089424465652,26300432507052312,32870468914193264,21393782396375872,30852391134465884,29723418398324024,35425105595512880⟩,⟨8478243742400374,23223851813754396,24917858876193404,31236385219450884,19407686223689396,28996537544221060,28521301763195748,33934128843458264⟩,⟨7020019796059172,23223851502777716,21629935538458144,29633878227334932,18165703812566264,28340550218418648,26122596207288312,32570163449304712⟩,⟨6190754409572722,20208334281458892,21629929598882904,28144349320995624,17055549112821236,25967120222433872,25777000985495368,31122125873781968⟩,⟨6190751445213982,20208331317100152,19700029735860392,27152344476694796,16150146589858454,25487218429660552,24271250970286364,30200630309145552⟩,⟨916170212144113,18472492692562356,17129027055040556,23349735459964188,12128088423172706,24112987391895056,22013384464324852,28765793778665012⟩,⟨916169135322745,16494314434848792,17129025978219188,22648809492447200,12128087346351338,22762575163668352,22013383387503484,28004957849523624⟩,⟨916167107754661,16494312407280708,17129023950651104,22648807464879116,12128085318783254,22762573136100268,22013381359935400,28004955821955544⟩,⟨332705484250665,14565583725379666,17129018020119952,21965399765919736,12058507724969950,21445916332948916,22013375429404248,27263135910412376⟩,⟨332698173206477,14565576414335478,14329625286430882,20732089781452200,11189922470168780,20936254754677376,19907956966545196,25881628875593012⟩,⟨332697933143859,8738347039317869,7902999208173780,14361813218957834,6847032511321240,13662883811127586,13344787437190606,18248662300113728⟩,⟨8430597876,4703341006350675,4451405191263643,9154737767016442,5109876519080969,9860411613947496,9561273279746736,14311808374613262⟩]
private theorem credit : claim92 pk8_7_5_5_0 mn introIndices startCap (flat92 49478314284903168) qs92 = true := by decide +kernel
private theorem amount : price pk8_7_5_5_0 lg 49478314284903168 ≤ 117673861345407801 := by decide +kernel
theorem cert : Cert pk8_7_5_5_0 vx1 117673861345407801 := approve _ lg mn tickets _ success 49478314284903168 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk8_7_5_5_0 117673861345407801 ≤ 121539098578603520 := by decide +kernel
end pk8_7_5_5_0_v
namespace pk8_5_1_0_0_v
private def lg : Ledger := ⟨vx1,![1001688429104,105414315327,1181115295,345725720],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![57512378846,14992182292,3560076706,166550781],
vx0,
![4674900910148,1523020649956,395689615678,0],
vx0,
![52743108910099,0,0,0],
![0,0,0,874938998],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,773344854],
vx0,
vx0,
vx0,
![11559443141001,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321401906,128957945464,18031607080,477074298]
  | some i => match i.val with
    | 1 => ![339162445103,51041087759,8669967027,546763013]
    | 3 => ![805804793802,56824507411,12098327596,321437171]
    | 4 => ![1420670046803,56042986808,19235937735,294221881]
    | 5 => ![2094334931906,131217767368,15612856060,562668843]
    | 7 => ![2094334962037,131217767368,15612856060,562667723]
    | 9 => ![2231673523906,132337024528,23160252814,527123424]
    | 10 => ![2094334962037,131217767368,15612856062,562667723]
    | 12 => ![2277833415906,147933454288,18760343506,515370262]
    | 13 => ![2094334825860,131217767368,16578821698,562668843]
    | 15 => ![2448433525126,130418361604,20390880472,478328640]
    | 16 => ![3324257525906,135611654980,24422915184,443484807]
    | 17 => ![2094334962037,131217767368,15954821674,562667710]
    | 18 => ![2322067656276,129514300144,19114667314,505258082]
    | 23 => ![2454321401906,128957945464,18031607080,477074298]
    | 24 => ![2449248880906,128972744068,18031607080,478154912]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(197021595,1310233),(158888371,1662579),rt0,(149258769,1772615),(134946289,1979855),(99505820,2732259),rt4,(82784880,3310327),rt1,rt2,rt3,rt2,rt0,rt2,rt1,rt0,rt2,rt0,rt1,rt1,rt2,rt6,rt2,(175095629,1491946),rt48] [rt34,rt34,rt34,rt34,rt34,rt34,(59137406,4686011),(59137406,4686011),rt2,rt2,rt1,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt1,rt17,rt17,rt17,rt17,(175095629,1491946),rt48],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,(214184510,1197686),rt3,(201203627,1275574),(181910133,1435470),(134135725,1992069),(210493949,1218540),(103947600,2603474),rt3,rt3,rt3,rt1,rt3,rt1,rt0,rt1,rt3,rt0,rt0,rt6,rt1,rt6,rt1,(176484817,1480433),rt368] [rt93,rt93,rt93,rt93,rt93,rt93,(74511043,3688994),(74511043,3688994),rt0,rt2,rt2,rt17,rt218,rt218,rt1,rt218,rt218,rt218,rt2,rt218,rt218,rt218,rt2,(176484817,1480433),rt368],
quote90 11937 56042202162 8017853347 225854649 1131743 225854649 1131743 180253103 1449203 103936890 2603729 [rt2,rt2,rt0,rt0,rt0,(206232797,1242619),rt0,(148006922,1786920),rt1,rt0,rt2,rt0,rt1,rt1,rt1,rt3,rt3,rt0,rt3,rt2,rt2,rt2,rt1,(178315264,1465263),(145534263,1820312)] [rt308,rt308,rt308,rt308,rt308,rt308,(104874851,2581351),(104874851,2581351),rt2,rt2,rt1,rt176,rt176,rt17,rt2,rt176,rt176,rt176,rt2,rt176,rt176,rt176,rt176,(178315264,1465263),(145534263,1820312)],
quote90 11937 131216935897 4503240457 132312269 2019545 0 0 0 0 0 0 [rt8,rt3,rt12,rt4,rt8,(157705555,1676095),rt3,rt229,rt12,rt0,rt0,rt1,rt8,rt3,rt4,rt3,rt12,rt8,rt12,rt0,rt6,rt1,rt1,rt413,rt219] [rt5,rt5,rt5,rt5,rt5,rt5,rt47,rt47,rt0,rt0,rt0,rt67,rt17,rt17,rt0,rt67,rt17,rt17,rt0,rt17,rt17,rt17,rt2,rt413,rt219],
quote90 11937 131216935897 4788317419 132312269 2019545 0 0 0 0 0 0 [rt0,rt3,rt0,rt0,rt3,(157705555,1676095),rt0,rt229,rt1,rt1,rt3,rt2,rt1,rt2,rt3,rt0,rt0,rt3,rt1,rt6,rt2,rt26,rt2,rt309,rt219] [rt5,rt5,rt5,rt5,rt5,rt5,rt47,rt47,rt1,rt1,rt2,rt67,rt67,rt67,rt1,rt67,rt67,rt67,rt1,rt67,rt67,rt67,rt67,rt309,rt219],
quote90 11937 132336019621 4332505147 196273258 1316435 0 0 0 0 0 0 [rt1,rt2,rt3,rt0,rt3,rt3,rt0,(164940254,1593426),rt0,rt2,rt1,rt2,rt0,rt1,rt2,rt4,rt2,rt0,rt1,rt26,rt6,rt26,(460643245,470117),(177747597,1469967),(145145903,1826164)] [rt310,rt310,rt310,rt310,rt310,rt310,(96810701,2810435),(96810701,2810435),rt2,rt0,rt2,rt177,rt177,rt17,rt2,rt177,rt177,rt177,rt2,rt177,rt177,rt177,rt177,(177747597,1469967),(145145903,1826164)],
quote90 11937 131216935897 4907401961 132312269 2019545 0 0 0 0 0 0 [rt8,rt4,rt0,rt3,rt0,(157705555,1676095),(239661614,1053725),rt229,rt3,rt4,rt1,rt3,rt0,rt3,rt0,rt0,rt0,rt0,rt4,rt0,rt0,rt2,rt2,rt309,rt219] [rt5,rt5,rt5,rt5,rt5,rt5,rt47,rt47,rt0,rt1,rt1,rt17,rt17,rt17,rt4,rt17,rt67,rt17,rt3,rt17,rt17,rt17,(204222045,1253981),rt309,rt219],
quote90 11937 147932587232 3529216610 158985891 1661465 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt4,(189498357,1372582),rt1,(137780320,1937151),rt0,rt4,rt2,rt0,rt2,rt1,rt1,rt1,rt0,rt2,rt1,rt1,rt0,rt6,rt6,(177885014,1468829),(145239915,1824748)] [rt311,rt311,rt311,rt311,rt311,rt311,(98762815,2753811),(98762815,2753811),rt2,rt2,rt2,rt17,rt178,rt178,rt1,rt178,rt178,rt178,rt2,rt178,rt178,rt178,rt178,(177885014,1468829),(145239915,1824748)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt8,rt4,rt3,rt115,rt4,(124314136,2160035),rt8,rt0,rt4,rt8,rt1,rt4,rt3,rt18,rt3,rt0,rt3,rt2,rt0,rt0,rt2,rt413,rt48] [rt5,rt5,rt5,rt5,rt5,rt5,(89110064,3065379),(89110064,3065379),rt8,rt4,rt0,rt17,rt17,rt17,rt8,rt17,rt67,rt17,rt8,rt17,rt17,rt67,rt67,rt413,rt48],
quote90 11937 130417572030 4122910863 172804001 1510938 0 0 0 0 0 0 [rt4,rt3,rt12,rt4,rt1,rt0,rt0,(147845363,1788766),rt0,rt0,rt3,rt4,rt3,rt0,rt4,rt0,rt8,rt4,rt0,rt0,rt1,rt2,rt0,(178392889,1464620),(145587369,1819512)] [rt312,rt312,rt312,rt312,rt312,rt312,(105977581,2555042),(105977581,2555042),rt4,rt4,rt0,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt0,rt17,rt17,rt17,(204222045,1253981),(178392889,1464620),(145587369,1819512)],
quote90 11937 135610787442 961727919 206973787 1238431 0 0 0 0 0 0 [rt6,rt1,rt1,rt0,rt2,(246696051,1013976),rt3,(172734466,1511514),rt0,rt1,rt1,rt1,rt2,rt1,rt1,rt2,rt2,rt0,rt4,rt2,rt2,rt26,rt2,(181000206,1443011),(147371125,1794185)] [rt313,rt313,rt313,rt313,rt313,rt313,(123818442,2169558),(123818442,2169558),rt2,rt1,rt6,rt166,rt166,rt166,rt6,rt166,rt166,rt166,rt1,rt166,rt166,rt166,rt166,(181000206,1443011),(147371125,1794185)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt3,rt8,rt8,rt74,rt3,(120462284,2234037),rt8,rt0,rt12,rt0,rt1,rt0,rt1,rt8,rt3,rt0,rt0,rt2,rt1,rt2,rt1,rt309,rt219] [rt5,rt5,rt5,rt5,rt5,rt5,(86349002,3164875),(86349002,3164875),rt8,rt8,rt0,rt17,rt67,rt17,rt1,rt17,rt17,rt17,rt0,rt67,rt17,rt17,(204222045,1253981),rt309,rt219],
quote90 11937 129513458868 4873801817 161988635 1627153 0 0 0 0 0 0 [rt1,rt3,rt0,rt3,rt0,(193077386,1342921),(283434254,876321),(139967504,1904194),rt0,rt2,rt1,rt2,rt3,rt0,rt2,rt2,rt0,rt0,rt1,rt1,rt1,rt6,rt6,(178016699,1467737),(145330005,1823390)] [rt314,rt314,rt314,rt314,rt314,rt314,(100330620,2708334),(100330620,2708334),rt2,rt1,rt1,rt167,rt167,rt167,rt2,rt167,rt167,rt167,rt1,rt167,rt167,rt167,rt167,(178016699,1467737),(145330005,1823390)],
quote90 11937 128957011321 1963688495 152810159 1732034 0 0 0 0 0 0 [rt1,(290832319,850310),rt1,rt1,rt1,rt89,rt3,(133281947,2004934),rt0,rt1,rt1,rt0,rt0,rt1,rt1,rt2,rt0,rt0,rt0,rt1,rt2,rt2,rt2,rt414,rt415] [rt15,rt15,rt15,rt15,rt15,rt15,rt315,rt315,rt2,rt1,rt1,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt6,rt17,rt17,rt17,rt17,rt414,rt415],
quote90 11937 128971827798 621930953 152810159 1732034 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt352,rt89,rt2,(133281947,2004934),rt2,rt0,rt3,rt0,rt2,rt3,rt4,rt2,rt1,rt3,rt3,rt2,rt1,rt26,rt6,(178395316,1464599),(145589030,1819487)] [rt97,rt97,rt97,rt97,rt97,rt97,rt315,rt315,rt1,rt2,rt6,rt168,rt168,rt168,rt2,rt168,rt168,rt168,rt1,rt168,rt168,rt168,rt168,(178395316,1464599),(145589030,1819487)],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt3,rt2,rt0,rt4,rt0,rt89,rt4,(133281947,2004934),rt3,rt0,rt1,rt3,rt3,rt3,rt3,rt3,rt0,rt1,rt0,rt2,rt2,rt6,rt2,rt414,rt415] [rt15,rt15,rt15,rt15,rt15,rt15,rt315,rt315,rt2,rt2,rt0,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt17,rt414,rt415]]
private theorem success : checkAll pk8_5_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28486887111974892,46957882822912216,42313878782715736,54542549807851648,37146550824378128,50867236962952392,49074233493016576,56552594945789424⟩,⟨28486885746069620,43559701542893376,37889240082173392,49498203691938880,34285767696339644,46762795388010848,42823258111843224,51836433616456144⟩,⟨20635475058237576,31263989050341308,34570760515649472,41899372554926064,28249923648889156,38974054620885304,37993746406921176,44353749738423408⟩,⟨14913205402017700,30163837875050032,34570753771119808,41140790178260760,27368155365414864,37864006249429720,37993739662391512,43695426859580360⟩,⟨11986261671641634,28059562363745412,32783698610213924,39206780705716688,24617729397748576,35681464925301408,36594703416427328,42060323941565760⟩,⟨11227296927496650,27607711482674960,28624194382155092,36977320196978056,23182318497619324,34815322793871128,33565757978007188,40351897218310512⟩,⟨9337484574640740,24559333146976164,28624189158742840,35422809496816236,22262696230351484,32028038968882456,33185632477990928,38806985910474896⟩,⟨9337480456629520,24559329028964944,26213346967718852,34064870835075008,21185591141031032,31405642699045712,31353018465582664,37635051542290480⟩,⟨3553275054412223,22286760916683396,23802501201590780,32510687774061340,16280746370016064,29709082459903904,28677529538044608,35851811110957424⟩,⟨3553274953918651,20175945507764904,23802501101097208,31529483552726016,16280746269522492,28196030405620156,28677529437551036,35043441255769452⟩,⟨3553274698969795,20175945252816048,23802500846148352,31529483297777160,16280746014573636,28196030150671300,28677529182602180,35043441000820596⟩,⟨2473844865940423,18117894940983480,23802495460030084,30572803893838188,16168570798073706,26720799109607604,28677523796483912,34255275103875288⟩,⟨2473839878175103,18117889953218160,20247715373249824,28312262556504384,15154141667187402,26083541961203460,26122694943373652,32666002385968936⟩,⟨2473839539156407,8859968457661924,13138164836201240,19691443022487848,10082020612563786,17650453270707186,18296429910808768,23858028939792252⟩,⟨8669846640,5236302012150547,6451067778805280,11687361121109184,7175468485233755,12462538832945406,13626527594192394,18913597941904044⟩]
private theorem credit : claim92 pk8_5_1_0_0 mn introIndices startCap (flat92 57748640620587648) qs92 = true := by decide +kernel
private theorem amount : price pk8_5_1_0_0 lg 57748640620587648 ≤ 140478392321359197 := by decide +kernel
theorem cert : Cert pk8_5_1_0_0 vx1 140478392321359197 := approve _ lg mn tickets _ success 57748640620587648 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk8_5_1_0_0 140478392321359197 ≤ 144525201405271306 := by decide +kernel
end pk8_5_1_0_0_v
namespace pk4_2_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![6426571729500,243938177379,45226773538,598259209],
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
![0,1765401189,1258804924,1823746434],
![24054448655826,855018702461,162997350652,0],
![0,0,5870058136,0],
![16769411498910,205621619417,0,0],
![22142733992091,132615014635,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1964482561404,114551736631,18721395996,458202438]
  | some i => match i.val with
    | 1 => ![339162332629,51041091099,8669967154,546762873]
    | 3 => ![767455456989,58268899848,12751569917,270204070]
    | 4 => ![603370988663,54961492473,11187855120,342906949]
    | 5 => vx7
    | 7 => ![1614577591110,113673906740,15573434266,562667710]
    | 9 => ![1696928689674,114296004475,16795400722,534894014]
    | 10 => vx7
    | 12 => ![1732195421844,114562372151,16507715360,523246050]
    | 13 => ![1614577591110,113673906740,16578821642,562667710]
    | 15 => ![1832263357673,115318239881,20254755250,493614746]
    | 16 => ![2505369210234,122488564343,23876006364,401511878]
    | 17 => ![1614577591110,113673906740,15954821668,562667710]
    | 18 => ![1751575883508,114708743511,17138222600,516845170]
    | 23 => ![1841650786673,115389159399,17550817378,491019862]
    | 24 => ![1683267589674,114192804551,16041437606,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292045,1390867),(151041960,1752239),rt3,rt271,rt272,rt273,rt3,rt1,rt0,rt1,rt4,rt1,rt0,rt2,rt2,rt3,rt0,rt0,rt3,(128450255,2080571),(141246414,1884923),rt6,(245057255,1023236),rt186,rt48] [rt20,rt20,rt20,rt20,rt20,rt20,rt44,rt44,rt1,rt1,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,(113516499,2375178),rt249,rt249,rt186,rt48],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,(216874259,1182488),rt1,(203730361,1256759),(184194578,1416538),(135820214,1966686),rt6,rt2,rt0,rt3,rt0,rt1,rt0,rt3,rt0,rt2,rt4,rt1,rt3,(138054026,1933027),(149411221,1770873),rt6,(249508294,998085),rt416,rt300] [rt66,rt66,rt66,rt66,rt66,rt66,rt45,rt45,rt2,rt2,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,(120078367,2241413),rt417,rt417,rt416,rt300],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt403,(191653059,1354725),rt0,rt3,(162773832,1618181),rt353,rt0,rt2,rt1,rt4,rt2,rt4,rt1,rt1,rt1,rt0,rt2,rt2,rt6,(134374698,1988468),(146283178,1809027),rt6,(247803043,1007721),rt418,rt217] [rt33,rt33,rt33,rt33,rt33,rt33,rt46,rt46,rt1,rt2,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,(117564431,2289711),rt419,rt419,rt418,rt217],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt12,rt8,rt8,rt8,rt4,rt3,rt3,rt4,rt12,rt1,rt4,rt0,rt8,rt0,rt87,rt3,rt4,rt8,rt4,rt420,rt3,rt2,rt2,rt54,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt1,rt1,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt55,rt55,rt54,rt25],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt1,(157307355,1680645),rt3,rt0,rt3,rt3,rt2,rt2,rt1,rt2,rt0,rt0,rt3,rt0,rt2,(143059266,1857606),rt179,rt6,(251828061,987447),rt54,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt1,rt2,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt55,rt55,rt54,rt25],
quote90 11937 114295164325 4990399097 142333833 1868537 0 0 0 0 0 0 [rt1,rt1,rt3,rt3,rt0,(169650450,1539603),rt0,rt0,rt4,rt2,rt2,rt2,rt0,rt2,rt0,rt0,rt1,rt0,rt1,(145934481,1814282),(154863130,1708575),rt1,(253160631,982761),rt421,rt422] [rt106,rt106,rt106,rt106,rt106,rt106,rt35,rt35,rt2,rt2,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt423,rt423,rt421,rt422],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt18,rt4,rt3,rt3,rt0,rt12,rt1,rt0,rt4,rt8,rt0,rt18,rt0,rt1,rt1,rt0,rt0,rt2,rt1,rt420,rt179,rt0,rt2,rt54,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt0,rt0,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt55,rt55,rt54,rt25],
quote90 11937 114561555960 4797443290 139895822 1905274 0 0 0 0 0 0 [rt0,rt4,rt3,rt1,rt0,(166744538,1572809),rt0,rt6,rt0,rt3,rt1,rt0,rt2,rt0,rt3,rt1,rt3,rt1,rt0,(145257574,1824482),(155535438,1700893),rt1,(252846906,983864),rt424,rt425] [rt107,rt107,rt107,rt107,rt107,rt107,rt36,rt36,rt1,rt0,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt426,rt426,rt424,rt425],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt87,rt8,rt8,rt4,rt115,rt8,rt18,rt8,rt1,rt1,rt4,rt3,rt8,rt0,rt4,rt8,rt0,rt0,(145424883,1821960),rt179,rt1,rt3,rt54,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt4,rt3,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt55,rt55,rt54,rt25],
quote90 11937 115317435650 4704815918 170456489 1530393 0 0 0 0 0 0 [rt8,rt4,rt8,rt8,rt1,rt0,rt3,rt4,rt1,rt3,rt3,rt0,rt12,rt3,rt0,rt0,rt12,rt4,rt8,(154074139,1717591),(157443095,1679094),rt1,rt2,rt427,(145061973,1827429)] [rt108,rt108,rt108,rt108,rt108,rt108,rt37,rt37,rt0,rt1,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt428,rt428,rt427,(145061973,1827429)],
quote90 11937 122487758163 1744455407 202338964 1266165 0 0 0 0 0 0 [rt1,rt0,rt0,rt3,rt1,rt3,rt0,rt2,rt0,rt3,rt0,rt0,rt1,rt0,rt1,rt1,rt1,rt2,rt1,(162594729,1620228),(170274911,1532468),(368655419,643380),(260882120,955613),rt429,rt285] [rt64,rt64,rt64,rt64,rt64,rt64,rt38,rt38,rt2,rt1,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt430,rt430,rt429,rt285],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt4,rt4,rt4,rt3,rt12,rt74,rt0,rt3,rt0,rt1,rt3,rt0,rt0,rt3,rt3,rt4,rt3,rt3,rt0,(143956648,1844084),rt179,rt0,(252243969,985984),rt54,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt1,rt3,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt55,rt55,rt54,rt25],
quote90 11937 114707950510 5365342224 145239103 1824760 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt0,rt3,rt6,rt4,rt2,rt2,rt2,rt1,rt3,rt1,rt2,rt2,rt1,rt4,rt0,(146741121,1802127),(155904902,1696671),rt6,rt2,rt431,rt432] [rt109,rt109,rt109,rt109,rt109,rt109,rt39,rt39,rt2,rt2,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt433,rt433,rt431,rt432],
quote90 11937 115388344519 2711551488 148735670 1778592 0 0 0 0 0 0 [rt2,rt4,rt1,rt0,rt4,rt0,rt0,rt6,rt0,rt0,rt3,rt0,rt0,rt1,rt0,rt0,rt4,rt2,rt0,(147711932,1790290),(157622052,1677049),rt6,(253984422,979865),rt434,rt287] [rt65,rt65,rt65,rt65,rt65,rt65,rt40,rt40,rt0,rt1,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt435,rt435,rt434,rt287],
quote90 11937 114191972648 1584856021 135944316 1964816 0 0 0 0 0 0 [rt2,(258732812,963170),rt1,rt405,rt406,rt4,rt1,rt0,rt0,rt0,rt3,rt0,rt1,rt1,rt0,rt0,rt3,rt1,rt3,(144160450,1841013),(154602700,1711551),(356278533,666692),rt2,rt436,rt288] [rt43,rt43,rt43,rt43,rt43,rt43,rt41,rt41,rt2,rt2,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt437,rt437,rt436,rt288],
quote90 11937 114550772757 5167797427 158655825 1665237 0 0 0 0 0 0 [rt2,rt4,rt3,rt0,rt1,(189104945,1375843),rt0,rt2,rt0,rt3,rt2,rt0,rt2,rt1,rt0,rt3,rt0,rt1,rt2,(150466234,1758818),(159963667,1650292),rt6,(255260953,975377),(146512203,1805576),(145331258,1823371)] [rt316,rt316,rt316,rt316,rt316,rt316,rt110,rt110,rt6,rt2,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,(128559126,2078480),(144202234,1840384),(144202234,1840384),(146512203,1805576),(145331258,1823371)]]
private theorem success : checkAll pk4_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26556198176226368,45027193887163696,40383189846967208,52611860872103128,35215861888629608,48936548027203864,47143544557268048,54621906010040904⟩,⟨26556197781180664,41629013578004424,35958552117284440,47567515727049920,32355079731450688,44832107423121896,40892570146954272,49905745651567200⟩,⟨17431828869679598,32973421867551244,32640073745095060,39968685784371648,30324870937634580,37984914025458864,36063059636366768,42423062967869008⟩,⟨17431827552399686,31364729345228480,32640072427815148,39210108834956096,27733422317138700,37192031055228720,36063058319086856,41764745516275712⟩,⟨14817888210390648,29563496281744668,31257503344183680,37576029687441152,25747330691679672,35336182012211340,34860946231186020,40273773311448528⟩,⟨13359664117009106,29563495823728164,27969579859408548,35973522548285336,24505348133516664,34680194539369056,32462240528238716,38909807770255096⟩,⟨12530403278222648,26547983150108836,27969578467532848,34483998189645568,23395197981471180,32306769091083824,32116649854145308,37461774742431904⟩,⟨12530402723074004,26547982594960192,26039681013720432,33491995754554832,22489797867718492,31826869707520596,30610902248146400,36540281587005600⟩,⟨7255826808252465,25162936042933700,24109782544146060,32315084099634796,18467745019281060,30486564777492884,28353041060433200,35105450374773356⟩,⟨7255826533295745,23145233318998812,24109782269189340,31390542804341316,18467744744324340,29132331290343284,28353040785476480,34344615247496620⟩,⟨7255826293773505,23145233079476572,24109782029667100,31390542564819076,18467744504802100,29132331050821044,28353040545954240,34344615007974380⟩,⟨6672369203336273,21177971794258484,24109780632202724,30489113672526360,18398171444055560,27811952271468608,28353039148489864,33602799629497984⟩,⟨6672368976445261,21177971567367472,21203545167167304,28937256465924040,17529593273407564,27320546083302772,26287201775524556,32363554345872840⟩,⟨6672368623182293,15239083196806642,14055512662265910,21558183953363840,13186703201359676,20082791874315760,19826924547895084,24973414925901424⟩,⟨16055953392,5447739108569795,7358216139046593,12805939191662996,8094729637966958,13595172140671808,15452929721060158,20953372223765008⟩]
private theorem credit : claim92 pk4_2_0_0_0 mn introIndices startCap (flat92 55817949751255176) qs92 = true := by decide +kernel
private theorem amount : price pk4_2_0_0_0 lg 55817949751255176 ≤ 122441119898480307 := by decide +kernel
theorem cert : Cert pk4_2_0_0_0 vx1 122441119898480307 := approve _ lg mn tickets _ success 55817949751255176 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk4_2_0_0_0 122441119898480307 ≤ 126719331481434317 := by decide +kernel
end pk4_2_0_0_0_v
namespace p_25_25_25_0_0_v
private def lg : Ledger := ⟨vx1,vx11,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,34199834857,5873841432,90210435],
vx0,
![461163404620,0,3657457765,0],
![0,100804341742,0,0],
![0,0,26329016658,0],
![0,0,0,646141312],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,55392834810,11014567211,2817753527],
![6423594291507,501016793866,98386077503,0],
![0,25819527654,12529761250,0],
![33753684024254,564301607291,32013124691,0],
![23136688578751,157423974862,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341259,131217884644,18031607087,555997182]
  | some i => match i.val with
    | 1 => ![339162340985,51041102286,8669967157,546763117]
    | 3 => ![805804793800,56824507411,12098327641,323763137]
    | 4 => ![1486498365912,51596681600,19235937771,385046874]
    | 5 => vx8
    | 7 => vx8
    | 9 => ![2225979827259,135969009451,21935202284,534295037]
    | 10 => vx8
    | 12 => ![2274179824259,137451480391,19072241410,524137693]
    | 13 => ![2094334906200,131217799737,16578821648,562667755]
    | 15 => ![2407716137619,141504776119,21060637788,496394159]
    | 16 => ![3350924657259,149694759579,24618835873,358422289]
    | 17 => vx8
    | 18 => ![2347675711952,134389561352,17541016953,517382372]
    | 23 => ![2454321341259,135370561677,18031607221,505677737]
    | 24 => ![2454321341259,135370561677,18031607221,505677737]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292156,1390866),(151042049,1752238),rt3,(141887982,1875256),(128282290,2083798),(94591962,2875392),rt0,(94064465,2893674),rt3,rt4,rt1,rt4,rt6,rt0,rt1,rt0,rt0,rt2,rt4,(106411545,2544689),(49030873,5680394),(164699509,1596177),(101727481,2667816),rt126,rt127] [rt20,rt20,rt20,rt20,rt20,rt20,rt392,rt392,(106156658,2550770),(106156658,2550770),(82678523,3314668),rt31,rt31,rt31,(82678523,3314668),rt31,rt31,rt31,(82678523,3314668),rt31,rt31,rt18,rt18,rt126,rt127],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,(206338188,1242023),rt0,(193832839,1336660),(175246134,1490698),(129221867,2066112),(233335108,1089474),(115227185,2334614),rt0,rt1,rt1,rt0,rt0,rt3,rt3,rt1,rt0,rt0,rt0,(114478275,2352231),(57926752,4785897),(173243253,1507297),(107004568,2530540),rt220,rt221] [rt317,rt317,rt317,rt317,rt317,rt317,(82596376,3318020),(82596376,3318020),(125417111,2138844),(125417111,2138844),(97679238,2785242),rt222,rt222,rt222,(97679238,2785242),rt222,rt222,rt222,(97679238,2785242),rt222,rt222,(99610493,2729223),(99610493,2729223),rt220,rt221],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt0,rt1,rt0,rt0,rt1,(201318939,1274618),rt1,(159286507,1658030),rt3,rt3,rt0,rt0,rt2,rt1,rt1,rt3,rt0,rt2,rt0,(131272652,2035211),(70903224,3886063),(185706064,1404011),(114702286,2346887),(130679579,2044147),(136523963,1956082)] [rt318,rt318,rt318,rt318,rt318,rt318,(104736277,2584657),(104736277,2584657),(153512445,1724009),(153512445,1724009),(119560869,2251355),rt237,rt237,rt237,(119560869,2251355),rt237,rt237,rt237,(119560869,2251355),rt237,(116271712,2314547),(105553639,2565157),(106776294,2535986),(130679579,2044147),(136523963,1956082)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt8,rt1,rt8,rt4,rt3,rt74,rt0,rt94,rt4,rt1,rt0,rt0,rt4,rt0,rt18,rt8,rt8,rt8,rt87,rt57,rt356,(179707362,1453726),rt357,rt51,rt52] [rt5,rt5,rt5,rt5,rt5,rt5,rt32,rt32,rt180,rt4,rt75,rt9,rt9,rt9,rt75,rt9,rt9,rt9,rt75,rt9,rt358,rt438,rt359,rt51,rt52],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt3,rt74,rt3,rt94,rt0,rt4,rt2,rt6,rt4,rt1,rt4,rt3,rt6,rt4,rt1,rt57,rt356,(179707362,1453726),rt357,rt51,rt52] [rt5,rt5,rt5,rt5,rt5,rt5,rt32,rt32,rt180,rt180,rt75,rt9,rt9,rt9,rt75,rt9,rt9,rt9,rt75,rt9,rt358,rt438,rt359,rt51,rt52],
quote90 11937 135968226348 4200049851 185891474 1402474 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,rt1,rt4,rt3,(171660712,1520413),rt3,rt1,rt1,rt2,rt3,rt1,rt2,rt1,rt2,rt0,rt6,(135989408,1964137),(67166907,4110773),(182117645,1433750),(112485881,2399766),(130096113,2052939),(136124794,1962097)] [rt319,rt319,rt319,rt319,rt319,rt319,(98435897,2763294),(98435897,2763294),(145422952,1821990),(145422952,1821990),(113260489,2381285),rt223,rt223,rt223,(113260489,2381285),rt223,rt223,rt223,(113260489,2381285),rt223,rt223,(104713044,2585212),(104713044,2585212),(130096113,2052939),(136124794,1962097)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt4,rt0,rt1,(241739668,1041983),rt0,rt3,rt3,rt94,rt0,rt8,rt3,rt8,rt4,rt1,rt3,rt1,rt3,rt3,rt4,rt57,rt356,rt3,rt357,rt51,rt52] [rt5,rt5,rt5,rt5,rt5,rt5,rt32,rt32,rt180,rt180,rt75,rt9,rt9,rt9,rt75,rt9,rt9,rt9,rt75,rt9,rt358,rt438,rt359,rt51,rt52],
quote90 11937 137450671084 3927569469 161629094 1631262 0 0 0 0 0 0 [rt4,rt2,rt1,rt4,rt4,(192648841,1346472),rt0,(153988114,1718574),rt1,rt0,rt0,rt0,rt2,rt4,rt4,rt1,rt0,rt2,rt0,(129253029,2065643),(68085773,4053543),(183000139,1426437),(113030958,2386762),(130239604,2050777),(136222961,1960618)] [rt320,rt320,rt320,rt320,rt320,rt320,(99985339,2718350),(99985339,2718350),(147412388,1793713),(147412388,1793713),(114809931,2344319),rt224,rt224,rt224,(114809931,2344319),rt224,rt224,rt224,(114809931,2344319),rt224,rt224,(105005179,2578242),(105220456,2573106),(130239604,2050777),(136222961,1960618)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt3,rt3,rt87,rt115,rt4,(138596634,1924851),rt4,rt4,rt1,rt8,rt0,rt3,rt1,rt3,rt1,rt1,rt0,(123386159,2177863),rt356,rt0,rt357,rt51,rt52] [rt5,rt5,rt5,rt5,rt5,rt5,rt32,rt32,rt180,rt180,rt75,rt9,rt9,rt9,rt75,rt9,rt9,rt9,rt75,rt9,rt358,(103160188,2626259),rt359,rt51,rt52],
quote90 11937 141503984357 3695680326 178479910 1463898 0 0 0 0 0 0 [rt4,rt12,rt18,rt8,rt0,rt1,rt0,rt3,rt1,rt1,rt1,rt3,rt4,rt4,rt4,rt3,rt4,rt8,rt12,(133931609,1995145),(70631457,3900908),(185445054,1406174),(114541072,2350733),(130637140,2044787),(136494929,1956520)] [rt321,rt321,rt321,rt321,rt321,rt321,(104278009,2595591),(104278009,2595591),(152924043,1730733),rt4,(119102601,2260159),rt238,rt238,rt238,(119102601,2260159),rt238,rt238,rt238,(119102601,2260159),rt238,(115826051,2323109),(106275720,2547929),(106626220,2539567),(130637140,2044787),(136494929,1956520)],
quote90 8580 149693942332 143735794 208634130 1229050 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt2,rt396,rt0,(188226350,1383124),rt1,rt0,rt0,rt1,rt1,rt3,rt1,rt3,rt3,rt1,rt0,(142303840,1868989),(88612401,3082626),(202714240,1263055),(125207472,2142872),rt397,rt398] [rt42,rt42,rt42,rt42,rt42,rt42,rt263,rt263,(191854553,1353055),(191854553,1353055),(149423046,1770738),rt239,rt239,rt239,(149423046,1770738),rt239,rt239,rt239,(149423046,1770738),rt239,(145312370,1823656),(108549329,2493685),(116555566,2309093),rt397,rt398],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt3,rt1,rt3,rt4,rt4,rt74,rt3,rt94,rt0,rt3,rt1,rt0,rt0,rt0,rt3,rt3,rt0,rt3,rt0,rt57,rt356,rt0,rt357,rt51,rt52] [rt5,rt5,rt5,rt5,rt5,rt5,rt32,rt32,rt180,rt180,rt75,rt9,rt9,rt9,rt75,rt9,rt9,rt9,rt75,rt9,rt358,rt438,rt359,rt51,rt52],
quote90 11937 134388764549 4711942482 148652615 1779541 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt0,(177181927,1474655),rt1,(144536111,1835353),rt2,rt2,rt2,rt0,rt3,rt2,rt2,rt2,rt1,rt4,rt0,(125650148,2134367),(69486870,3966280),(184345775,1415285),(113862097,2366932),(130458400,2047480),(136372647,1958362)] [rt322,rt322,rt322,rt322,rt322,rt322,(102347945,2649819),(102347945,2649819),(150445900,1759050),(150445900,1759050),(117172536,2297240),rt240,rt240,rt240,(117172536,2297240),rt240,rt240,rt240,(117172536,2297240),rt240,(113949083,2364857),(104026761,2601585),(105994163,2554647),(130458400,2047480),(136372647,1958362)],
quote90 11937 135369771053 1610236991 152810159 1732034 0 0 0 0 0 0 [rt2,rt2,rt3,rt3,rt1,rt89,rt3,rt175,rt0,rt0,rt3,rt0,rt0,rt1,rt0,rt2,rt3,rt3,rt3,(126804478,2112190),(71519919,3852377),(186298347,1399102),(115068113,2338159),rt95,rt96] [rt15,rt15,rt15,rt15,rt15,rt15,rt63,rt63,rt323,rt323,rt181,rt86,rt86,rt86,rt181,rt86,rt86,rt86,rt181,rt86,(117283008,2295117),(104340237,2594106),(107116842,2527862),rt95,rt96],
quote90 9997 135369771053 213133715 152810159 1732034 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt352,rt89,(298818060,822233),rt175,rt0,rt3,rt2,rt0,rt0,rt1,rt4,rt4,rt0,rt1,rt1,(126804478,2112190),(71519919,3852377),(186298347,1399102),(115068113,2338159),rt95,rt96] [rt15,rt15,rt15,rt15,rt15,rt15,rt63,rt63,rt323,rt323,rt181,rt86,rt86,rt86,rt181,rt86,rt86,rt86,rt181,rt86,(117283008,2295117),(104340237,2594106),(107116842,2527862),rt95,rt96],
quote90 11937 131216935897 1766432565 152810159 1732034 0 0 0 0 0 0 [rt4,rt3,rt1,rt3,rt3,rt0,rt1,rt175,rt1,rt0,rt2,rt2,rt1,rt0,rt1,rt0,rt3,rt2,rt3,(126804478,2112190),(71519919,3852377),(186298347,1399102),(115068113,2338159),rt95,rt96] [rt15,rt15,rt15,rt15,rt15,rt15,rt63,rt63,rt323,rt323,rt181,rt9,rt9,rt9,rt181,rt9,rt9,rt9,rt181,rt9,(117283008,2295117),(103160188,2626259),(107116842,2527862),rt95,rt96]]
private theorem success : checkAll p_25_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26938735838533008,45409731549470336,40765727509273840,52994398534409760,35598399550936244,49319085689510496,47526082219574688,55004443672347536⟩,⟨26938734457549396,42011550254373152,36341088793653160,47950052403418648,32737616407819420,45214644099490632,41275106823323000,50288282327935928⟩,⟨18744342944207936,29748065096205584,33022610103639012,40351222142915608,27680135144626736,37312942657882408,36445595994910712,42805599326412952⟩,⟨13250104667803624,28609078665753320,33022605439797028,39592641846937976,25813769582496572,36315857918106944,36445591331068728,42147278528257584⟩,⟨10315943453840928,26503479105116292,31225100443681476,37656778931305424,23062607062309340,34130523698712704,35044979939796580,40511922059068808⟩,⟨9830583334257544,26016860562016800,27043267692554484,35426117612908712,21614121208188132,33263812732645132,32011545338573680,38802740645096656⟩,⟨7662867197521278,23004611122055120,27043262669417956,33866075496970836,20707690194749264,30473415430039228,31629365111897216,37256378095047032⟩,⟨7662866812983934,23004610737517776,24620712850893528,32508392065569032,19620621227109588,29851014686503212,29793868486731136,36083497768065824⟩,⟨2001720523923052,20904264134528180,22198154967526620,30953399288844344,14729191839526894,28154225770405348,27112290777842416,34298710672564812⟩,⟨919382299976764,18774399894827924,22198154796626940,29966892715542664,14729191668627214,26641545719970068,27112290606942736,33488973048738664⟩,⟨919382077624108,18774399672475268,22198154574274284,29966892493190008,14729191446274558,26641545497617412,27112290384590080,33488972826386008⟩,⟨919377197497024,16563773566318992,22198149694147200,29005043870720980,14614103129630300,25166677734943116,27112285504462996,32699473929655620⟩,⟨919374284662884,16563770653484852,18651684698538032,26931495907153172,13599676073675176,24529422661470152,24556839788617080,31109745052723752⟩,⟨919374047028136,8145597860793125,9978014066290574,18133626566432528,8527555120435510,16096192292658484,16727888557144632,22300212483736928⟩,⟨9163907612,5184334968120440,5619485958612060,10803811762824888,6498706704094640,11733809513715212,12118183498799088,17353286308419660⟩]
private theorem credit : claim92 p_25_25_25_0_0 mn introIndices startCap (flat92 56200491409611600) qs92 = true := by decide +kernel
private theorem amount : price p_25_25_25_0_0 lg 56200491409611600 ≤ 102582736895702362 := by decide +kernel
theorem cert : Cert p_25_25_25_0_0 vx1 102582736895702362 := approve _ lg mn tickets _ success 56200491409611600 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_25_25_0_0 102582736895702362 ≤ 106181623061254781 := by decide +kernel
end p_25_25_25_0_0_v
namespace pk1_24_24_24_0_v
private def lg : Ledger := ⟨vx1,![957553409005,108585788448,856860979,377484468],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![608484267808,36266546170,3666069965,148413520],
vx0,
![654129204892,7672648600,31405630098,0],
vx0,
vx0,
![0,92055787695,0,716200149],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,565629776725,13452392889,2734177525],
![6385792909612,0,95362069482,0],
![0,35755675587,45755466423,0],
![33804119729130,701578480305,0,0],
vx13] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3622665741558,137372702898,26615283084,314988272]
  | some i => match i.val with
    | 1 => ![339162332019,51041087759,8669967146,546762999]
    | 3 => ![805804793802,56824507411,12098327596,319738088]
    | 4 => ![1471964133802,52578385776,19235937812,354778694]
    | 5 => vx4
    | 7 => vx4
    | 9 => ![2345144593807,137575584707,20884628547,500340298]
    | 10 => vx4
    | 12 => ![2379150271807,138621466835,20941454058,493093384]
    | 13 => vx4
    | 15 => ![2590127207944,139216254508,21238893263,450853984]
    | 16 => ![3489665200248,149234925183,25638144651,328039324]
    | 17 => vx4
    | 18 => ![2450305242828,134221948099,18741304245,477929920]
    | 23 => ![3208057944807,144472843894,23569212693,361675352]
    | 24 => ![2952291162288,140147714969,21690126909,406506342]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(190536509,1363978),(153658463,1722341),rt0,rt4,rt4,(96230524,2827264),rt3,(81437590,3365310),rt1,rt1,rt3,rt0,rt1,rt3,rt0,rt0,rt0,rt2,rt0,(104937667,2579853),rt369,(163776082,1606729),(101157122,2684361),rt126,rt127] [rt324,rt324,rt324,rt324,rt324,rt324,(58375516,4746283),(58375516,4746283),(105635182,2563211),(105635182,2563211),rt88,rt27,rt27,rt27,rt88,rt27,rt27,rt27,rt88,rt27,rt27,(94167109,2890116),(94167109,2890116),rt126,rt127],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,(208954602,1227239),rt3,(196290683,1316290),rt4,(130860429,2041422),rt1,(102600309,2642499),rt0,rt0,(247561244,1009087),rt1,rt3,rt0,rt1,rt2,rt0,rt0,rt1,(113004397,2387395),(57685897,4807159),(172319827,1514950),(106434209,2544148),rt220,rt221] [rt325,rt325,rt325,rt325,rt325,rt325,(73545253,3741748),(73545253,3741748),(124895634,2148863),(124895634,2148863),(97273095,2797022),rt225,rt225,rt225,(97273095,2797022),rt225,rt225,rt225,(97273095,2797022),rt225,rt225,(99079546,2744624),(99079546,2744624),rt220,rt221],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt2,rt3,rt0,rt0,(202957501,1261126),rt0,(146659632,1803355),rt0,rt0,rt1,rt0,rt2,rt0,rt1,rt1,rt1,rt2,rt1,(129798774,2057419),(70385291,3914354),(184516529,1413869),(113967564,2364416),rt393,rt394] [rt326,rt326,rt326,rt326,rt326,rt326,(97659820,2785805),(97659820,2785805),(152391071,1736823),(152391071,1736823),rt201,rt241,rt241,rt241,rt201,rt241,rt241,rt241,rt201,rt241,(115422373,2330864),(104778827,2583642),(106092342,2552304),rt393,rt394],
quote90 11937 130226130031 4538424688 141893467 1875173 0 0 0 0 0 0 [rt4,rt0,rt4,rt3,rt8,(169125569,1545601),rt3,rt360,rt8,rt1,rt1,rt0,rt4,rt4,rt3,rt18,rt8,rt12,rt4,rt57,rt361,(180328924,1448574),rt362,rt169,rt170] [rt11,rt11,rt11,rt11,rt11,rt11,rt56,rt56,rt171,rt171,rt76,rt9,rt9,rt9,rt76,rt9,rt9,rt9,rt76,rt9,rt363,rt364,rt365,rt169,rt170],
quote90 11937 130226130031 4821422952 141893467 1875173 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt0,(169125569,1545601),rt3,rt360,rt1,rt1,rt2,rt2,rt0,rt1,rt3,rt0,rt0,rt3,rt0,rt57,rt361,(180328924,1448574),rt362,rt169,rt170] [rt11,rt11,rt11,rt11,rt11,rt11,rt56,rt56,rt171,rt171,rt76,rt9,rt9,rt9,rt76,rt9,rt9,rt9,rt76,rt9,rt363,rt364,rt365,rt169,rt170],
quote90 11937 137574793377 4141463342 176988307 1476260 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,rt0,rt3,rt4,(151547470,1746462),rt0,rt2,rt2,rt1,rt0,rt2,rt1,rt0,rt2,rt3,rt2,(131661903,2029345),(68776841,4010502),(182971747,1426672),(113013421,2387180),(130385134,2048584),(136322523,1959118)] [rt327,rt327,rt327,rt327,rt327,rt327,(94947562,2864478),(94947562,2864478),(148908617,1776616),(148908617,1776616),(115975247,2320242),rt226,rt226,rt226,(115975247,2320242),rt226,rt226,rt226,(115975247,2320242),rt226,rt226,(105204131,2573495),(105204131,2573495),(130385134,2048584),(136322523,1959118)],
quote90 11937 130226130031 4939639164 141893467 1875173 0 0 0 0 0 0 [rt4,rt0,rt1,rt0,rt0,rt3,rt0,rt360,rt1,rt12,rt0,rt3,rt0,rt0,rt1,rt1,rt1,rt4,rt0,rt57,rt361,rt3,rt362,rt169,rt170] [rt11,rt11,rt11,rt11,rt11,rt11,rt56,rt56,rt171,rt171,rt76,rt9,rt9,rt9,rt76,rt9,rt9,rt9,rt76,rt9,rt363,rt364,rt365,rt169,rt170],
quote90 11937 138620675434 3883104833 177469876 1472269 0 0 0 0 0 0 [rt1,rt2,rt3,rt0,rt4,(211529774,1212687),rt1,(151898242,1742454),rt4,rt0,rt4,rt3,rt6,rt1,rt0,rt2,rt0,rt6,rt0,(131795609,2027330),(69425111,3970126),(183594356,1421512),(113397979,2378005),(130486368,2047059),(136391781,1958074)] [rt328,rt328,rt328,rt328,rt328,rt328,(96040712,2832770),(96040712,2832770),(150312187,1760578),(150312187,1760578),(117068396,2299241),rt227,rt227,rt227,(117068396,2299241),rt227,rt227,rt227,(117068396,2299241),rt227,rt227,(105321099,2570705),(105562116,2564954),(130486368,2047059),(136391781,1958074)],
quote90 11937 130226130031 5051130818 141893467 1875173 0 0 0 0 0 0 [rt3,rt0,rt8,rt4,rt12,rt3,rt4,rt360,rt4,rt0,rt0,rt8,rt0,rt87,rt1,rt4,rt0,rt0,rt0,rt57,rt361,rt0,rt362,rt169,rt170] [rt11,rt11,rt11,rt11,rt11,rt11,rt56,rt56,rt171,rt171,rt76,rt9,rt9,rt9,rt76,rt9,rt9,rt9,rt76,rt9,rt363,rt364,rt365,rt169,rt170],
quote90 11937 139215448026 3783872302 179990545 1451379 0 0 0 0 0 0 [rt8,rt0,rt4,rt4,rt1,rt3,rt0,rt3,rt3,rt0,rt0,rt1,rt8,rt0,rt4,rt3,rt8,rt0,rt3,(132495466,2016785),(73447091,3747110),(187457130,1389499),(115783841,2323920),(131114444,2037594),(136821469,1951599)] [rt329,rt329,rt329,rt329,rt329,rt329,(102822793,2636045),(102822793,2636045),(159020169,1661073),(159020169,1661073),(123850477,2168943),rt242,rt242,rt242,(123850477,2168943),rt242,rt242,rt242,(123850477,2168943),rt242,(120443311,2234401),(105511156,2566170),(107783113,2511966),(131114444,2037594),(136821469,1951599)],
quote90 9169 149234126309 164138663 217272341 1180238 0 0 0 0 0 0 [rt6,rt1,rt3,rt0,rt2,rt2,rt0,(180890162,1443923),rt0,rt1,rt1,rt0,rt2,rt4,rt0,rt3,rt0,rt3,rt3,(142846647,1860810),(90595518,3013897),(203926753,1255649),(125956387,2128484),(133792358,1997243),(138653522,1923993)] [rt330,rt330,rt330,rt330,rt330,rt330,(129664527,2059442),(129664527,2059442),(196148196,1317471),(196148196,1317471),(152767086,1732526),rt243,rt243,rt243,(152767086,1732526),rt243,rt243,rt243,(152767086,1732526),rt243,(148564415,1780549),(108322179,2499104),(117252730,2295699),(133792358,1997243),(138653522,1923993)],
quote90 11937 130226130031 4882305065 141893467 1875173 0 0 0 0 0 0 [rt4,rt3,rt3,rt8,rt12,(169125569,1545601),rt0,rt360,rt8,rt0,rt4,rt0,rt1,rt1,rt0,rt8,rt2,rt1,rt3,rt57,rt361,(180328924,1448574),rt362,rt169,rt170] [rt11,rt11,rt11,rt11,rt11,rt11,rt56,rt56,rt171,rt171,rt76,rt9,rt9,rt9,rt76,rt9,rt9,rt9,rt76,rt9,rt363,rt364,rt365,rt169,rt170],
quote90 11937 134221155624 4717507071 158824540 1663309 0 0 0 0 0 0 [rt4,rt1,rt1,rt0,rt1,(189306040,1374176),(280092130,888072),(138317072,1929063),rt1,rt6,rt2,rt1,rt0,rt1,rt6,rt1,rt3,rt0,rt3,(126618787,2115758),(70781580,3892707),(184897131,1410715),(114202644,2358807),(130698196,2043867),(136536699,1955890)] [rt331,rt331,rt331,rt331,rt331,rt331,(98328063,2766422),(98328063,2766422),(153249075,1727019),(153249075,1727019),(119355747,2255296),rt244,rt244,rt244,(119355747,2255296),rt244,rt244,rt244,(119355747,2255296),rt244,(116072233,2318379),(103915252,2604357),(106311178,2547083),(130698196,2043867),(136536699,1955890)],
quote90 11937 144472033619 1108548400 199739017 1287712 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,(322865879,737682),(238072790,1062703),rt4,(168118975,1557103),rt1,rt1,rt1,rt3,rt3,rt0,rt0,rt0,rt0,rt0,rt3,(137978571,1934164),(85227071,3210661),(198770811,1295736),(122771793,2189666),(132954016,2009875),(138079984,1932636)] [rt58,rt58,rt58,rt58,rt58,rt58,(120509960,2233121),(120509960,2233121),(184524981,1413799),(184524981,1413799),(143714519,1847733),rt245,rt245,rt245,(143714519,1847733),rt245,rt245,rt245,(143714519,1847733),rt245,(139760887,1907307),(107000178,2530645),(114288194,2356766),(132954016,2009875),(138079984,1932636)],
quote90 3884 140146914147 32171493 183814564 1419687 0 0 0 0 0 0 [rt2,rt1,rt1,rt6,rt2,rt1,rt2,(156519682,1689646),rt3,rt1,rt2,rt3,rt3,rt2,rt0,rt3,rt1,rt3,rt3,(133557193,2000786),(80351237,3409995),(194087981,1334545),(119879420,2245235),(132192602,2021348),(137559074,1940485)] [rt59,rt59,rt59,rt59,rt59,rt59,(112195422,2406696),(112195422,2406696),(173968321,1501288),(173968321,1501288),(135492622,1971623),rt246,rt246,rt246,(135492622,1971623),rt246,rt246,rt246,(135492622,1971623),rt246,(131765177,2027789),(105799484,2559291),(111595685,2421005),(132192602,2021348),(137559074,1940485)],
quote90 11937 137371834963 4782992581 225553174 1133447 0 0 0 0 0 0 [rt2,rt2,rt3,rt1,rt3,rt2,rt0,(186921879,1393935),rt3,rt0,rt2,rt4,rt2,rt1,rt1,rt1,rt1,rt6,rt1,(145145796,1826166),(93130987,2926025),(206361858,1241889),(127460442,2099588),(134188299,1991277),(138924399,1919912)] [rt60,rt60,rt60,rt60,rt60,rt60,(133988148,1994293),(133988148,1994293),(201637737,1271976),(201637737,1271976),(157042532,1683672),rt247,rt247,rt247,(157042532,1683672),rt247,rt247,rt247,(157042532,1683672),rt247,(152722243,1733039),(108250581,2500813),(118652854,2268800),(134188299,1991277),(138924399,1919912)]]
private theorem success : checkAll pk1_24_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨43284470835926176,61755466546863496,57111462506667016,69340133531802944,51944134548329416,65664820686903664,63871817216967856,71350178669740712⟩,⟨43284469470020904,58357285266844656,52686823806124672,64295787415890160,49083351420290928,61560379111962136,57620841835794512,66634017340407424⟩,⟨28776714461145696,46055232593397248,49368345488706672,56696957527983280,41971911650426144,53565353260609720,52791331379978376,59151334711480616⟩,⟨28776711773732928,44266751713347912,49368342801293904,55938379208434864,41971908963013376,52365327669686728,52791328692565608,58493015889754464⟩,⟨25768071811677272,42094335951699344,47496373469785584,53938451425472640,39155145091263496,50150727485037056,51367770638940528,56828067324165456⟩,⟨25768070466193816,41501739267352040,43150711792680472,51569626985234528,37633885418554328,49235227101674312,48269047321280616,55046805848853848⟩,⟨23047481789510820,38573721836983832,43150708959837224,50002875360951848,36721127589375656,46422191084803584,47875326370852744,53494502355848624⟩,⟨23047481533658932,38573721581131944,40637805307694536,48574230914603952,35581656850201704,45768151724966712,45994114104014416,52274110501406760⟩,⟨17565975109810526,36126415942806240,38124898769079608,46946780610704952,30690448776294156,43997586961079320,43242497685957104,50421764761946872⟩,⟨17565974924890350,34035098480928800,38124898584159432,45952765570390368,30690448591373980,42498190924352360,43242497501036928,49612833075506720⟩,⟨17565974715099990,34035098271138440,38124898374369072,45952765360600008,30690448381583620,42498190714562000,43242497291246568,49612832865716360⟩,⟨16115282823215496,31996061013843336,38124895462107304,44983597964328696,30498999263515648,41036276846788624,43242494378984800,48824121739472616⟩,⟨16115280885281368,31996059075909208,34456624751024540,37573495157205336,29433536848522248,40366629291599296,40625098674587448,47177468681045912⟩,⟨620253943331822,25494145842696892,27071526092435616,31976089186349608,24106234039944544,31731897731835380,32517694549502260,37422257643416240⟩,⟨10998324776,6888957901102695,11235587888397818,18124534791175736,14226225482072902,21190121021435272,25461802372145944,32425697911508312⟩]
private theorem credit : claim92 pk1_24_24_24_0 mn introIndices startCap (flat92 72546222343059728) qs92 = true := by decide +kernel
private theorem amount : price pk1_24_24_24_0 lg 72546222343059728 ≤ 118787622964759000 := by decide +kernel
theorem cert : Cert pk1_24_24_24_0 vx1 118787622964759000 := approve _ lg mn tickets _ success 72546222343059728 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_24_24_24_0 118787622964759000 ≤ 123151893080471212 := by decide +kernel
end pk1_24_24_24_0_v
namespace pk8_17_17_17_0_v
private def lg : Ledger := ⟨vx1,![875490719201,115092776052,253956951,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,34199834857,5873841432,90210435],
vx0,
![3555804527986,34475960830,493903481957,0],
![7883040718506,1699151883310,0,0],
vx0,
![16934437749074,0,0,475987695],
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
![0,0,0,1272877312],
![12325141587074,0,0,816143707],
vx13] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx14
  | some i => match i.val with
    | 1 => ![339162331360,51041103196,8669966987,546762948]
    | 3 => ![805804793799,56824507411,12098327627,523441272]
    | 4 => ![1450679778140,54016007586,19235938287,324504732]
    | 5 => vx9
    | 7 => vx9
    | 9 => ![2235797270941,131217782355,22712895110,555996936]
    | 10 => vx9
    | 12 => ![2299751847661,131217782355,16908657374,555996936]
    | 13 => ![2094335024000,131217782355,16578821648,562668982]
    | 15 => ![2294344534763,131217782355,20089520354,555996936]
    | 16 => ![3350924519531,135500492421,24618835640,555996936]
    | 17 => vx9
    | 18 => ![2351824437420,131217782355,17286966254,555996936]
    | 23 => vx14
    | 24 => vx14
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,(143934204,1844422),rt4,(135210915,1975868),(122245490,2199778),(90140584,3029664),rt3,(91344179,2987951),rt2,rt6,rt1,rt2,rt4,rt2,rt2,rt3,rt1,rt0,rt3,rt2,rt26,rt26,rt2,rt126,rt127] [rt111,rt111,rt111,rt111,rt111,rt111,(65476699,4216724),(65476699,4216724),rt1,rt2,rt2,rt182,rt182,rt182,rt2,rt182,rt182,rt182,rt2,rt182,rt248,rt182,rt182,rt126,rt127],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt3,(199230343,1291928),rt3,(187155773,1391997),rt3,(124770489,2151267),(227826529,1120601),(112506899,2399265),rt1,rt0,rt2,rt0,rt3,rt0,rt0,rt1,rt0,rt4,rt1,rt26,rt2,rt6,rt6,rt220,rt221] [rt112,rt112,rt112,rt112,rt112,rt112,(80646436,3397597),(80646436,3397597),rt2,rt1,rt1,rt366,rt366,rt248,rt6,rt248,rt366,rt248,rt2,rt248,rt366,rt366,rt2,rt220,rt221],
quote90 11937 54015223549 8061614933 216278745 1185853 216278745 1185853 171511913 1521646 94698056 2871715 [rt1,rt1,rt3,rt0,rt1,(196867562,1311509),rt3,(156566221,1689114),rt3,rt0,rt1,rt4,rt2,rt1,rt0,rt1,rt1,rt1,rt2,rt6,rt2,rt6,rt6,rt439,rt440] [rt113,rt113,rt113,rt113,rt113,rt113,(101656637,2669871),(101656637,2669871),rt0,rt2,rt2,rt6,rt6,rt6,rt2,(331800078,712798),rt6,rt6,rt1,rt6,rt6,(290654515,850935),rt6,rt439,rt440],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt12,rt3,rt8,rt8,rt3,rt74,rt3,rt94,rt3,rt1,rt0,rt1,rt4,rt0,rt4,rt4,rt4,rt8,rt3,rt2,rt1,rt2,rt1,rt172,rt173] [rt5,rt5,rt5,rt5,rt5,rt5,rt32,rt32,rt0,rt1,rt0,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt1,rt172,rt173],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt4,rt4,rt1,rt3,rt0,rt74,rt4,rt94,rt0,rt0,rt1,rt2,rt3,rt6,rt0,rt1,rt0,rt1,rt1,rt6,rt6,rt6,rt2,rt172,rt173] [rt5,rt5,rt5,rt5,rt5,rt5,rt32,rt32,rt1,rt2,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt172,rt173],
quote90 11937 131216935897 4373314654 192482091 1347854 0 0 0 0 0 0 [rt0,rt1,rt1,rt0,rt3,rt3,rt0,(176461285,1480628),rt1,rt2,rt0,rt2,rt0,rt1,rt1,rt1,rt2,rt0,rt1,rt6,rt26,rt26,rt1,(130303908,2049808),(136266953,1959955)] [rt332,rt332,rt332,rt332,rt332,rt332,(98751488,2754140),(98751488,2754140),rt1,rt1,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt1,(130303908,2049808),(136266953,1959955)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt12,rt1,rt0,rt3,rt1,rt74,rt0,rt94,rt1,rt3,rt0,rt8,rt1,rt3,rt3,rt0,rt0,rt1,rt3,rt2,rt2,rt6,rt3,rt172,rt173] [rt5,rt5,rt5,rt5,rt5,rt5,rt32,rt32,rt2,rt1,rt2,rt7,rt7,rt7,rt2,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt172,rt173],
quote90 11937 131216935897 4164475221 143293636 1854075 0 0 0 0 0 0 [rt3,(272720227,913991),rt0,rt3,rt3,(170794457,1527592),rt1,(140632657,1894171),rt0,rt0,rt1,rt1,rt2,rt0,rt0,rt3,rt1,rt2,rt3,rt2,rt6,rt26,rt2,(130494300,2046939),(136397207,1957992)] [rt333,rt333,rt333,rt333,rt333,rt333,(100807378,2694505),(100807378,2694505),rt2,rt2,(468521318,455278),rt7,rt7,rt7,rt26,rt7,rt7,rt7,rt26,rt7,rt7,rt7,rt1,(130494300,2046939),(136397207,1957992)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt3,rt0,rt12,rt12,rt18,rt115,rt4,(138596634,1924851),rt4,rt0,rt1,rt3,rt3,rt3,rt0,rt4,rt3,rt1,rt1,rt6,rt2,rt2,rt1,rt172,rt173] [rt5,rt5,rt5,rt5,rt5,rt5,rt32,rt32,rt1,rt0,rt0,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt6,rt172,rt173],
quote90 11937 131216935897 4092106249 170250102 1532751 0 0 0 0 0 0 [rt18,rt4,rt12,rt4,rt0,rt1,rt0,rt3,rt0,rt0,rt0,rt1,rt4,rt0,rt3,rt1,rt4,rt8,rt4,rt0,rt4,rt1,rt1,(130478202,2047182),(136386194,1958158)] [rt18,rt18,rt18,rt18,rt18,rt18,(100633558,2699547),(100633558,2699547),rt4,rt0,rt0,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt0,(130478202,2047182),(136386194,1958158)],
quote90 11937 135499706146 968353400 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt0,rt3,rt1,rt396,rt0,(188226350,1383124),rt0,rt0,rt3,rt3,rt1,rt1,rt1,rt0,rt1,rt2,rt1,rt26,rt26,rt6,rt2,(133623628,1999785),(138538088,1925733)] [rt42,rt42,rt42,rt42,rt42,rt42,rt263,rt263,rt1,rt1,rt6,rt7,rt7,rt7,rt2,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt2,(133623628,1999785),(138538088,1925733)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt1,rt1,rt12,rt4,rt74,rt0,rt94,rt12,rt3,rt0,rt1,rt3,rt0,rt1,rt8,rt0,rt3,rt0,rt1,rt1,rt6,rt1,rt172,rt173] [rt5,rt5,rt5,rt5,rt5,rt5,rt32,rt32,rt0,rt3,rt6,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt2,rt172,rt173],
quote90 11937 131216935897 4817246664 146499643 1805766 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt1,(174615759,1495923),rt1,(142967897,1858983),rt0,rt2,rt2,rt0,rt4,rt2,rt6,rt2,rt1,rt1,rt0,rt0,rt6,rt6,rt2,(130649319,2044603),(136503261,1956394)] [rt334,rt334,rt334,rt334,rt334,rt334,(102481311,2645950),(102481311,2645950),rt2,rt2,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt0,(130649319,2044603),(136503261,1956394)],
quote90 11937 131216935897 1839128434 152810159 1732034 0 0 0 0 0 0 [rt2,rt2,rt1,rt3,rt1,rt89,rt4,rt175,rt4,rt0,rt3,rt0,rt0,rt0,rt0,rt0,rt3,rt1,rt0,rt6,rt6,rt6,rt2,rt335,rt336] [rt15,rt15,rt15,rt15,rt15,rt15,rt63,rt63,rt1,rt1,rt1,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt335,rt336],
quote90 11937 131216935897 475659502 152810159 1732034 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt352,rt89,rt1,rt175,rt3,rt0,rt2,rt1,rt0,rt2,rt0,rt0,rt1,rt1,rt0,rt6,rt6,rt6,rt1,rt335,rt336] [rt15,rt15,rt15,rt15,rt15,rt15,rt63,rt63,(282577596,879333),rt1,rt26,rt7,rt7,rt7,rt2,rt7,rt7,rt7,rt26,rt7,rt7,rt7,rt2,rt335,rt336],
quote90 11937 131216935897 1766432565 152810159 1732034 0 0 0 0 0 0 [rt0,rt3,rt1,rt3,rt4,rt89,rt1,rt175,rt0,rt0,rt1,rt3,rt2,rt3,rt0,rt0,rt0,rt6,rt2,rt6,rt6,rt6,rt2,rt335,rt336] [rt15,rt15,rt15,rt15,rt15,rt15,rt63,rt63,rt2,rt1,rt1,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt7,rt335,rt336]]
private theorem success : checkAll pk8_17_17_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26938754288333220,45409749999270544,40765745959074064,52994416984209984,35598418000736456,49319104139310720,47526100669374896,55004462122147760⟩,⟨26938752912049912,42011568708873672,36341107248153680,47950070857919168,32737634862319936,45214662553991144,41275125277823512,50288300782436448⟩,⟨13250128233911608,30382447566262536,33022629005905008,40351241045181600,27147807139075576,37374426271618488,36445614897176712,42805618228678960⟩,⟨13250119524473096,28609093522422788,33022620296466496,39592656703607448,25813784439166044,36315872774776416,36445606187738200,42147293384927056⟩,⟨10315953992086428,26503489643361792,31225110981926976,37656789469550928,23062617600554840,34130534236958216,35044990478042088,40511932597314312⟩,⟨9830587401223104,26016864628982236,27043271759519932,35426121679874164,21614125275153584,33263816799610596,32011549405539128,38802744712062104⟩,⟨7662867013427967,23004610937961816,27043262485324640,33866075312877528,20707690010655952,30473415245945928,31629364927803900,37256377910953728⟩,⟨7662866556780827,23004610481314676,24620712594690416,32508391809365924,19620620970906480,29851014430300116,29793868230528024,36083497511862720⟩,⟨2001718027588656,20731901730850444,22198152471192216,30953396792509948,14729189343192494,28154223274070960,27112288281508008,34298708176230424⟩,⟨2001717927588656,18621458396680100,22198152371192216,29966890290107952,14729189243192494,26641543294535360,27112288181508008,33488970623303956⟩,⟨2001717826166568,18621458295258012,22198152269770128,29966890188685864,14729189141770406,26641543193113272,27112288080085920,33488970521881868⟩,⟨919370520393159,16563766889215124,22198143017043320,29005037193617104,14614096452526436,25166671057839252,27112278827359112,32699467252551748⟩,⟨919370416915888,16563766785737852,18651680830791020,26776920581002664,13599672205928180,24529418793723156,24556835920870072,31109741184976752⟩,⟨919369898313880,7281123118060233,11558756146638960,18133622417718276,8527550971721254,16096188143944228,16727884408430366,22300208335022672⟩,⟨4955020032,5184330759232853,5619481749724485,10803807553937304,6498702495207060,11733805304827624,12118179289911512,17353282099532076⟩]
private theorem credit : claim92 pk8_17_17_17_0 mn introIndices startCap (flat92 56200508783748368) qs92 = true := by decide +kernel
private theorem amount : price pk8_17_17_17_0 lg 56200508783748368 ≤ 181351534985769756 := by decide +kernel
theorem cert : Cert pk8_17_17_17_0 vx1 181351534985769756 := approve _ lg mn tickets _ success 56200508783748368 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk8_17_17_17_0 181351534985769756 ≤ 185215898056858527 := by decide +kernel
end pk8_17_17_17_0_v
namespace pk9_16_16_16_0_v
private def lg : Ledger := ⟨vx1,![875490719201,115092776052,253956951,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![608484267808,36266546170,3552650662,148413520],
vx0,
![5132676994807,58128872241,495191144741,0],
vx0,
![23361821917190,1674423066452,0,0],
![0,0,0,654876300],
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
![0,0,0,1056796735],
![12431605621442,0,0,935519889],
vx13] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3622665814002,137372685477,26615282890,314988417]
  | some i => match i.val with
    | 1 => ![339162325903,51041103196,8669967001,546762948]
    | 3 => ![805804793801,56824507411,12098327641,295332628]
    | 4 => ![1450679778142,54016007586,19235937805,324504299]
    | 5 => vx10
    | 7 => vx10
    | 9 => ![2360585175002,130226976489,22561019800,497049790]
    | 10 => vx10
    | 12 => ![2409528055002,130226976489,18373275330,486619702]
    | 13 => ![2200799045002,130226976489,16988349610,534985611]
    | 15 => ![2586259653300,130226976489,21494713930,451531986]
    | 16 => ![3507810845733,135879804009,25771459282,326030416]
    | 17 => vx10
    | 18 => ![2461844105002,130226976489,18753352198,475470850]
    | 23 => ![3208057862223,132577381233,23569212402,359214600]
    | 24 => ![2952291239002,130490331213,21690126870,398206702]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,(143934204,1844422),rt0,(135210915,1975868),(122245490,2199778),(90140584,3029664),(155957136,1696074),(77015841,3568310),rt1,rt2,rt1,rt6,rt0,rt1,rt0,rt0,rt1,rt1,rt3,rt2,rt26,rt26,rt0,rt126,rt127] [rt111,rt111,rt111,rt111,rt111,rt111,(55205943,5027402),(55205943,5027402),rt1,rt2,rt2,rt248,rt183,rt183,rt2,rt183,rt183,rt183,rt1,rt183,rt183,rt183,rt183,rt126,rt127],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt3,(199230343,1291928),rt3,(187155773,1391997),(169209334,1544644),(124770489,2151267),(198811644,1295398),(98178561,2770758),rt4,rt1,rt1,rt1,rt0,rt0,rt1,rt2,rt1,rt4,rt4,rt26,rt2,rt6,rt2,rt220,rt221] [rt112,rt112,rt112,rt112,rt112,rt112,(70375681,3914879),(70375681,3914879),(306358615,795721),rt0,rt1,rt184,rt184,rt184,rt1,rt184,rt184,rt248,rt2,rt184,rt184,rt184,rt184,rt220,rt221],
quote90 11937 54015223549 8061614933 216278745 1185853 216278745 1185853 171511913 1521646 94698056 2871715 [rt1,rt2,rt0,rt0,rt1,(196867562,1311509),rt4,(142237883,1869983),rt0,rt1,rt1,rt0,rt6,rt3,rt2,rt0,rt0,rt2,rt2,rt6,rt6,rt26,rt2,rt439,rt440] [rt113,rt113,rt113,rt113,rt113,rt113,(94337621,2884207),(94337621,2884207),rt1,rt6,rt2,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt6,rt439,rt440],
quote90 11937 130226130031 4538424688 143968994 1843898 0 0 0 0 0 0 [rt3,rt0,rt8,rt4,rt12,rt3,rt1,rt367,rt3,rt1,rt0,rt0,rt3,rt1,rt4,rt3,rt4,rt12,rt3,rt2,rt3,rt1,rt2,rt4,rt174] [rt11,rt11,rt11,rt11,rt11,rt11,rt56,rt56,rt1,rt0,rt0,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt6,rt4,rt174],
quote90 11937 130226130031 4821422952 143968994 1843898 0 0 0 0 0 0 [rt0,(274005586,909472),rt1,rt0,rt1,rt4,rt4,rt367,rt4,rt0,rt2,rt2,rt3,rt0,rt3,rt1,rt2,rt1,rt1,rt26,rt6,rt6,rt1,rt228,rt174] [rt11,rt11,rt11,rt11,rt11,rt11,rt56,rt56,rt1,rt6,rt26,rt7,rt7,rt7,rt2,rt7,rt7,rt7,rt26,rt7,rt7,rt7,rt7,rt228,rt174],
quote90 11937 130226130031 4409446266 191195012 1358521 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt1,rt0,rt0,(161195445,1636217),rt4,rt2,rt2,rt2,rt0,rt6,rt2,rt3,rt2,rt1,rt2,rt6,rt6,rt6,rt2,(130675400,2044210),(136521104,1956125)] [rt337,rt337,rt337,rt337,rt337,rt337,(95443915,2850081),(95443915,2850081),rt2,rt2,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt2,rt7,rt7,rt7,rt2,(130675400,2044210),(136521104,1956125)],
quote90 11937 130226130031 4939639164 143968994 1843898 0 0 0 0 0 0 [rt4,rt3,rt0,rt1,rt3,rt0,rt0,rt367,rt1,rt8,rt0,rt4,rt3,rt1,rt0,rt3,rt1,rt0,rt0,rt2,rt2,rt1,rt0,rt228,rt174] [rt11,rt11,rt11,rt11,rt11,rt11,rt56,rt56,rt1,rt2,rt6,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt2,rt7,rt7,rt7,rt7,rt228,rt174],
quote90 11937 130226130031 4202129630 155705652 1698948 0 0 0 0 0 0 [rt0,rt2,rt1,rt3,rt3,(185588578,1404985),rt3,(135345170,1973845),rt3,rt0,rt1,rt1,rt1,rt3,rt3,rt0,rt3,rt2,rt3,rt6,rt26,rt26,rt1,(130821102,2042015),(136620784,1954623)] [rt338,rt338,rt338,rt338,rt338,rt338,(97017233,2804444),(97017233,2804444),rt2,rt2,rt6,rt7,rt7,rt7,rt26,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt1,(130821102,2042015),(136620784,1954623)],
quote90 11937 130226130031 5051130818 143968994 1843898 0 0 0 0 0 0 [rt3,rt0,rt18,rt12,rt3,rt0,rt18,rt367,rt4,rt1,rt0,rt12,rt3,rt3,rt4,rt4,rt1,rt0,rt4,rt1,rt2,rt6,rt1,rt228,rt174] [rt11,rt11,rt11,rt11,rt11,rt11,rt56,rt56,rt0,rt0,rt3,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt0,rt228,rt174],
quote90 11937 130226130031 4130288351 182158522 1433412 0 0 0 0 0 0 [rt12,rt0,rt8,rt8,rt3,rt3,rt0,(154613310,1711430),rt3,rt0,rt1,rt3,rt8,rt3,rt8,rt3,rt8,rt4,rt3,rt1,rt4,rt1,rt6,(131347230,2034087),(136980726,1949200)] [rt339,rt339,rt339,rt339,rt339,rt339,(102698466,2639652),(102698466,2639652),rt3,rt0,rt0,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt2,(131347230,2034087),(136980726,1949200)],
quote90 11937 135878947222 945733438 218402126 1173854 0 0 0 0 0 0 [rt0,rt2,rt3,rt1,rt1,rt2,rt0,(181012972,1442905),rt0,rt3,rt1,rt0,rt6,rt3,rt0,rt0,rt1,rt2,rt0,rt6,rt6,rt2,rt2,(134090677,1992748),(138857612,1920918)] [rt340,rt340,rt340,rt340,rt340,rt340,(129752560,2058116),(129752560,2058116),rt1,rt6,rt1,rt7,rt7,(330592525,715073),rt6,rt7,rt7,(330592525,715073),rt6,rt7,rt7,rt7,rt6,(134090677,1992748),(138857612,1920918)],
quote90 11937 130226130031 4882305065 143968994 1843898 0 0 0 0 0 0 [rt0,rt3,rt1,rt8,rt12,rt4,rt0,rt367,rt8,rt8,rt1,rt1,rt0,rt1,rt1,rt8,rt1,rt0,rt0,rt2,rt2,rt2,rt1,rt228,rt174] [rt11,rt11,rt11,rt11,rt11,rt11,rt56,rt56,rt4,rt1,rt6,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt2,rt7,rt7,rt7,rt2,rt228,rt174],
quote90 11937 130226130031 4850141254 158926643 1662142 0 0 0 0 0 0 [rt0,rt2,rt0,rt3,rt3,(189427738,1373167),(278824990,892527),(137691324,1938492),rt2,rt2,rt2,rt1,rt4,rt2,rt2,rt1,rt1,rt0,rt0,rt2,rt6,rt6,rt6,(130976846,2039668),(136727334,1953018)] [rt341,rt341,rt341,rt341,rt341,rt341,(98698989,2755662),(98698989,2755662),rt6,rt2,rt2,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt2,(130976846,2039668),(136727334,1953018)],
quote90 11937 132576502572 1764193320 199739017 1287712 0 0 0 0 0 0 [rt2,rt1,rt3,rt3,rt1,rt1,rt0,(167418856,1565103),rt3,rt1,rt0,rt1,rt1,rt0,rt3,rt1,rt4,rt2,rt0,rt6,rt6,rt2,rt2,(133198316,2006194),(138247117,1930117)] [rt58,rt58,rt58,rt58,rt58,rt58,(120008105,2242763),(120008105,2242763),rt2,rt1,rt2,rt7,rt7,rt441,rt1,rt7,rt441,rt7,rt26,rt441,rt7,rt7,rt441,(133198316,2006194),(138247117,1930117)],
quote90 11937 130489463648 523055180 183814564 1419687 0 0 0 0 0 0 [rt1,rt1,rt2,rt1,rt2,(219092129,1169955),rt2,(155819562,1697646),rt0,rt1,rt1,rt1,rt3,rt0,rt0,rt3,rt0,rt1,rt0,rt6,rt6,rt2,rt2,(132436901,2017667),(137726208,1937966)] [rt59,rt59,rt59,rt59,rt59,rt59,(111693567,2418669),(111693567,2418669),rt2,rt6,rt6,rt7,rt7,(329590218,716961),rt26,rt7,rt7,rt7,rt26,rt7,rt7,rt7,(329590218,716961),(132436901,2017667),(137726208,1937966)],
quote90 11937 137371834963 4782992581 225553174 1133447 0 0 0 0 0 0 [rt2,rt2,rt0,rt3,rt0,rt2,rt0,(186221760,1399737),rt0,rt4,rt1,rt0,rt2,rt1,rt0,rt0,rt1,rt1,rt2,rt6,rt6,rt26,rt2,(134432598,1987596),(139091533,1917393)] [rt60,rt60,rt60,rt60,rt60,rt60,(133486293,2001855),(133486293,2001855),rt2,rt1,rt2,rt185,rt185,rt185,rt2,rt185,rt185,rt185,rt6,rt185,rt185,rt185,rt6,(134432598,1987596),(139091533,1917393)]]
private theorem success : checkAll pk9_16_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨43303132128549312,61774127839486640,57130123799290152,69358794824426064,51962795840952536,65683481979526808,63890478509590992,71368839962363840⟩,⟨43303130747559976,58375946544383728,52705485083663744,64314448693429232,49102012697829992,61579040389501208,57639503113333568,66652678617946504⟩,⟨28713048133091804,46078118234473200,49387006884271728,56715618923548312,41986105847584512,53584530438378288,52809992775543432,59169996107045664⟩,⟨28713041799675764,44280674820387864,49387000550855688,55957036957996632,41986099514168472,52383985419248512,52809986442127392,58511673639316240⟩,⟨25699228587797404,42107306625656696,47507542992678816,53955777595611776,39168803968484160,50167380829230224,51385332105104104,56846539320368512⟩,⟨25699222959870844,41534596426637624,43145874483775968,51586077773694208,37638164774570464,49251457678170312,48283367853708368,55064721969155184⟩,⟨22975540231156732,38587648091487240,43145867847597880,50015360659795912,36719777998800096,46436187874018672,47888169419843176,53511379547667712⟩,⟨22975539493787908,38587647354118416,40624576158173912,48586895851388512,35574424114127660,45782142154772232,46003157788454800,52290306184450736⟩,⟨17480887820800652,36165604888226976,38103275916671384,46958860031966312,30695643714031000,44011087351383128,43247485617099488,50436784039330544⟩,⟨17480887720800652,34060284555277532,38103275816671384,45961047637285192,30695643614031000,42510755573935000,43247485517099488,49626722145276336⟩,⟨17480887597557836,34060284432034716,38103275693428568,45961047514042376,30695643490788184,42510755450692184,43247485393856672,49626722022033520⟩,⟨16040472825613318,32007590334461752,38103268822981312,44988173656281032,30502469570625120,41047925194733008,43247478523409416,48836904902383416⟩,⟨16040472091431422,32007589600279856,34426135422571416,37641763711775656,29431209818294200,40378270026456944,40627222652070224,47189555808398264⟩,⟨16040471864021566,21263142075542168,27071869862705560,31983263008579088,24074914500139232,31725923739035004,32518038319772204,37429431465645728⟩,⟨10368918880,6888957271696799,11235587258991922,18124534161769840,14226224852667006,21190120392029376,25461801742740048,32425697282102416⟩]
private theorem credit : claim92 pk9_16_16_16_0 mn introIndices startCap (flat92 72564886539427648) qs92 = true := by decide +kernel
private theorem amount : price pk9_16_16_16_0 lg 72564886539427648 ≤ 197572265397519701 := by decide +kernel
theorem cert : Cert pk9_16_16_16_0 vx1 197572265397519701 := approve _ lg mn tickets _ success 72564886539427648 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk9_16_16_16_0 197572265397519701 ≤ 202202035497634778 := by decide +kernel
end pk9_16_16_16_0_v
namespace pk4_3_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![6426571729500,243938177379,45226773538,596825856],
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
![0,856776670854,1258804924,1821783792],
![24054448655826,0,162997350652,0],
![0,0,5870058136,0],
![16769411498910,338244066848,0,0],
![22142733992091,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076823092,114304922823,18469751939,464365353]
  | some i => match i.val with
    | 1 => ![339162332629,51041091099,8669967154,546762873]
    | 3 => ![767455456989,58268899848,12751569917,270204070]
    | 4 => ![603370988663,54961492473,11187855111,342906949]
    | 5 => vx7
    | 7 => ![1614577591110,113673906740,15573434266,562667710]
    | 9 => ![1696928689674,114296004475,16795400722,534894014]
    | 10 => vx7
    | 12 => ![1732195421844,114562372151,16507715360,523246050]
    | 13 => ![1614577591110,113673906740,16578821642,562667710]
    | 15 => ![1832263346754,115318239881,20254755400,493614746]
    | 16 => ![2505369210234,122488564343,23876006136,404907873]
    | 17 => ![1614577591110,113673906740,15954821668,562667710]
    | 18 => ![1751575883508,114708743511,17138222600,516845170]
    | 23 => ![1841650786673,115389159399,17550817378,491019862]
    | 24 => ![1683267589674,114192804551,16041437820,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292045,1390867),rt3,(183619641,1421302),rt271,rt272,rt273,rt1,rt1,rt1,rt2,rt1,rt2,rt0,rt6,rt2,rt0,rt1,rt0,rt0,(128450255,2080571),(141246414,1884923),(345730614,686560),(245057255,1023236),rt186,rt48] [rt20,rt20,rt20,rt20,rt20,rt20,rt44,rt44,rt2,rt2,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,(113516499,2375178),rt249,rt249,rt186,rt48],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt4,(216874259,1182488),rt0,(203730361,1256759),rt0,(135820214,1966686),rt2,rt2,rt3,rt0,rt3,rt3,rt3,rt1,rt1,rt1,rt0,rt0,rt0,(138054026,1933027),(149411221,1770873),rt6,(249508294,998085),rt416,rt300] [rt66,rt66,rt66,rt66,rt66,rt66,rt45,rt45,rt0,rt6,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,(120078367,2241413),rt417,rt417,rt416,rt300],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt1,rt3,rt1,(180037718,1450988),(162773832,1618181),rt353,rt1,rt6,rt1,rt0,rt2,rt0,rt2,rt1,rt4,rt0,rt4,rt1,rt1,(134374698,1988468),(146283178,1809027),rt6,(247803043,1007721),rt418,rt217] [rt33,rt33,rt33,rt33,rt33,rt33,rt46,rt46,rt2,rt2,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,(117564431,2289711),rt419,rt419,rt418,rt217],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt18,rt18,rt8,rt4,rt3,(155422436,1702184),rt3,rt12,rt4,rt1,rt8,rt1,rt0,rt0,rt12,rt12,rt4,rt8,rt8,rt420,rt179,rt1,rt2,rt54,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt4,rt0,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt55,rt55,rt54,rt25],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt3,rt3,rt4,rt0,rt1,rt3,rt1,rt1,rt3,rt4,rt2,rt2,rt4,rt0,rt3,rt0,rt4,rt1,rt0,(143059266,1857606),rt179,rt6,rt2,rt54,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt2,rt1,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt55,rt55,rt54,rt25],
quote90 11937 114295164325 4990399097 142333833 1868537 0 0 0 0 0 0 [rt1,rt1,rt4,rt3,rt0,(169650450,1539603),rt1,rt0,rt3,rt2,rt1,rt6,rt1,rt0,rt6,rt1,rt2,rt0,rt0,(145934481,1814282),(154863130,1708575),rt2,(253160631,982761),rt421,rt422] [rt106,rt106,rt106,rt106,rt106,rt106,rt35,rt35,rt2,rt2,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt423,rt423,rt421,rt422],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt4,rt1,rt0,rt1,rt0,rt8,rt1,rt0,rt1,rt4,rt3,rt18,rt0,rt0,rt1,rt0,rt3,rt1,rt1,rt420,rt179,rt0,rt0,rt54,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt0,rt0,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt55,rt55,rt54,rt25],
quote90 11937 114561555960 4797443290 139895822 1905274 0 0 0 0 0 0 [rt2,rt0,rt1,rt0,rt0,(166744538,1572809),rt1,rt6,rt0,rt0,rt4,rt0,rt2,rt0,rt0,rt0,rt0,rt2,rt0,(145257574,1824482),(155535438,1700893),rt1,(252846906,983864),rt424,rt425] [rt107,rt107,rt107,rt107,rt107,rt107,rt36,rt36,rt2,rt2,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt426,rt426,rt424,rt425],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt8,rt18,rt4,rt8,rt115,rt8,rt8,rt18,rt3,rt1,rt12,rt1,rt4,rt0,rt12,rt18,rt2,rt3,(145424883,1821960),rt179,rt0,rt0,rt54,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt3,rt0,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt55,rt55,rt54,rt25],
quote90 11937 115317435650 4704815918 171650399 1520498 0 0 0 0 0 0 [rt8,rt12,rt8,rt4,rt1,rt0,rt4,rt8,rt0,rt1,rt8,rt1,rt8,rt0,rt3,rt3,rt8,rt8,rt3,(154074139,1717591),(157443095,1679094),rt1,rt2,rt427,rt48] [rt108,rt108,rt108,rt108,rt108,rt108,rt37,rt37,rt3,rt0,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt428,rt428,rt427,rt48],
quote90 11937 122487758163 1744455407 202338964 1266165 0 0 0 0 0 0 [rt1,rt1,rt3,rt0,rt0,rt4,rt0,rt2,rt3,rt0,rt0,rt3,rt1,rt3,rt3,rt3,rt3,rt2,rt0,(162594729,1620228),(170274911,1532468),rt6,(260882120,955613),rt429,rt285] [rt64,rt64,rt64,rt64,rt64,rt64,rt38,rt38,rt2,rt2,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt430,rt430,rt429,rt285],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt4,rt1,rt3,rt12,rt3,rt3,rt0,rt4,rt0,rt3,rt0,rt0,rt0,rt1,rt3,rt0,rt0,rt3,(143956648,1844084),rt179,rt0,(252243969,985984),rt54,rt25] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt3,rt1,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt55,rt55,rt54,rt25],
quote90 11937 114707950510 5365342224 145239103 1824760 0 0 0 0 0 0 [rt0,rt0,rt1,rt1,rt0,rt0,rt2,rt4,rt1,rt1,rt1,rt1,rt3,rt1,rt0,rt6,rt0,rt1,rt0,(146741121,1802127),(155904902,1696671),rt6,(253534482,981447),rt431,rt432] [rt109,rt109,rt109,rt109,rt109,rt109,rt39,rt39,rt1,rt6,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt433,rt433,rt431,rt432],
quote90 11937 115388344519 2711551488 148735670 1778592 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt0,rt0,rt0,rt1,rt1,rt1,rt0,rt3,rt1,rt4,rt1,rt0,rt0,rt1,rt3,(147711932,1790290),(157622052,1677049),(358663019,662201),(253984422,979865),rt434,rt287] [rt65,rt65,rt65,rt65,rt65,rt65,rt40,rt40,rt2,rt2,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt435,rt435,rt434,rt287],
quote90 11937 114191972648 1584856021 135944316 1964816 0 0 0 0 0 0 [rt2,rt2,rt2,rt405,rt406,(162034662,1626627),rt1,rt4,rt1,rt1,rt3,rt0,rt0,rt3,rt0,rt3,rt1,rt0,rt3,(144160450,1841013),(154602700,1711551),rt2,(252338425,985652),rt436,rt288] [rt43,rt43,rt43,rt43,rt43,rt43,rt41,rt41,rt2,rt2,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt437,rt437,rt436,rt288],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt1,(186563087,1396908),rt3,rt1,rt4,rt3,rt2,rt3,rt2,rt1,rt0,rt0,rt3,rt1,rt6,(149874131,1765583),(159460281,1656044),(360114732,659466),(254986532,976342),(146433593,1806761),(145277479,1824182)] [rt342,rt342,rt342,rt342,rt342,rt342,rt114,rt114,rt2,rt1,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,(128154565,2086252),(144084875,1842152),(144084875,1842152),(146433593,1806761),(145277479,1824182)]]
private theorem success : checkAll pk4_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23748745809556920,42219741520494256,37575737480297768,49804408505433688,32408409521960164,46129095660534424,44336092190598608,51814453643371464⟩,⟨23748745414511220,38821561211334976,33151099750614996,44760063360380480,29547627364781248,42024655056452464,38085117780284832,47098293284897760⟩,⟨14624376503810434,30165969501682072,29832621379225900,37161233418502488,27517418571765420,35177461659589712,33255607270497612,39615610601999840⟩,⟨14624375186530522,28557276979359312,29832620061945988,36402656469086936,24925969951269548,34384578689359564,33255605953217700,38957293150406536⟩,⟨12010435844521468,26756043915875492,28450050978314516,34768577321571988,22939878325810496,32528729646342172,32053493865316860,37466320945579368⟩,⟨10552211751140360,26756043457858980,25162127493539392,33166070182416172,21697895767647504,31872742173499900,29654788162369564,36102355404385968⟩,⟨9722950912353516,23740530784239676,25162126101663688,31676545823776412,20587745615602024,29499316725214660,29309197488276160,34654322376562760⟩,⟨9722950357204868,23740530229091028,23232228647851268,30684543388685668,19682345501849336,29019417341651432,27803449882277240,33732829221136440⟩,⟨4448374442383303,22355483677064504,21302330178276896,29507631733765624,15660292653411896,27679112411623716,25545588694564036,32297998008904200⟩,⟨4448374203090875,20337780988793912,21302329938984468,28583090474136440,15660292414119468,26324878960138384,25545588455271608,31537162917291752⟩,⟨4448373987293859,20337780772996896,21302329723187452,28583090258339424,15660292198322452,26324878744341368,25545588239474592,31537162701494736⟩,⟨3864916896856628,18370519487778808,21302328325723072,27681661366046704,15590719137575916,25004499964988932,25545586842010212,30795347323018340⟩,⟨3864916669965648,18370519260887828,18396092860687684,26129804159444412,14722140966927954,24513093776823128,23479749469044936,29556102039393212⟩,⟨3864916316702696,11701245599120228,12583622031135918,18750731646884220,10379250894880080,17275339567836146,17019472241415482,22165962619421820⟩,⟨6576764260,5116567081063747,6085699182248623,11202259686548110,6891655980710778,12060227305763672,12977348586195138,18145919911248032⟩]
private theorem credit : claim92 pk4_3_0_0_0 mn introIndices startCap (flat92 53010497384585728) qs92 = true := by decide +kernel
private theorem amount : price pk4_3_0_0_0 lg 53010497384585728 ≤ 119631811155518992 := by decide +kernel
theorem cert : Cert pk4_3_0_0_0 vx1 119631811155518992 := approve _ lg mn tickets _ success 53010497384585728 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk4_3_0_0_0 119631811155518992 ≤ 123622933625266431 := by decide +kernel
end pk4_3_0_0_0_v

end
end Band78A1.Early80
