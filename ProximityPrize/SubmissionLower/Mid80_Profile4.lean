-- Adapted finite validity checks from RKursatV PR #811 (2e8a9191).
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

section Prof_pk1_18_2_0_0
def pk1_18_2_0_0 : Profile := ⟨HS179, ML377, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_18_2_0_0_seedTab (i : ℕ) : Mass := ML378.getD i (fun _ => 0)
private theorem pk1_18_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 0) i k = pk1_18_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_seedLimit_eq : pk1_18_2_0_0.seedLimit = (325076568797285803006 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0.history pk1_18_2_0_0_seedTab pk1_18_2_0_0_seedRun]; decide +kernel
private def pk1_18_2_0_0_pointTab (i : ℕ) : Mass := ML379.getD i (fun _ => 0)
private theorem pk1_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 2) i k = pk1_18_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 2) pk1_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_pointLimit_eq : pk1_18_2_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 2) (fun _ => pk1_18_2_0_0.initialMass) pk1_18_2_0_0_pointTab pk1_18_2_0_0_pointRun]; decide +kernel
theorem pk1_18_2_0_0_valid : pk1_18_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_0_0 W120 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_0_0

section Prof_pk1_18_2_2_0
def pk1_18_2_2_0 : Profile := ⟨HS180, ML380, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_18_2_2_0_seedTab (i : ℕ) : Mass := ML381.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 0) i k = pk1_18_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_seedLimit_eq : pk1_18_2_2_0.seedLimit = (4907187177630903611344 / 4821352136685 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0.history pk1_18_2_2_0_seedTab pk1_18_2_2_0_seedRun]; decide +kernel
private def pk1_18_2_2_0_pointTab (i : ℕ) : Mass := ML382.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 2) i k = pk1_18_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 2) pk1_18_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_pointLimit_eq : pk1_18_2_2_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 2) (fun _ => pk1_18_2_2_0.initialMass) pk1_18_2_2_0_pointTab pk1_18_2_2_0_pointRun]; decide +kernel
theorem pk1_18_2_2_0_valid : pk1_18_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_2_0 W121 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_2_0

section Prof_pk1_22_18_0_0
def pk1_22_18_0_0 : Profile := ⟨HS181, ML383, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_22_18_0_0_seedTab (i : ℕ) : Mass := ML384.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 0) i k = pk1_22_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_seedLimit_eq : pk1_22_18_0_0.seedLimit = (320826773749588597006 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0.history pk1_22_18_0_0_seedTab pk1_22_18_0_0_seedRun]; decide +kernel
private def pk1_22_18_0_0_pointTab (i : ℕ) : Mass := ML385.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 2) i k = pk1_22_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 2) pk1_22_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_pointLimit_eq : pk1_22_18_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 2) (fun _ => pk1_22_18_0_0.initialMass) pk1_22_18_0_0_pointTab pk1_22_18_0_0_pointRun]; decide +kernel
theorem pk1_22_18_0_0_valid : pk1_22_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_22_18_0_0 W122 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_18_0_0

section Prof_pk1_22_22_4_0
def pk1_22_22_4_0 : Profile := ⟨HS182, ML386, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_22_22_4_0_seedTab (i : ℕ) : Mass := ML387.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 0) i k = pk1_22_22_4_0_seedTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_seedLimit_eq : pk1_22_22_4_0.seedLimit = (703908649070528859554 / 668942701875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0.history pk1_22_22_4_0_seedTab pk1_22_22_4_0_seedRun]; decide +kernel
private def pk1_22_22_4_0_pointTab (i : ℕ) : Mass := ML388.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 2) i k = pk1_22_22_4_0_pointTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 2) pk1_22_22_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_pointLimit_eq : pk1_22_22_4_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 2) (fun _ => pk1_22_22_4_0.initialMass) pk1_22_22_4_0_pointTab pk1_22_22_4_0_pointRun]; decide +kernel
theorem pk1_22_22_4_0_valid : pk1_22_22_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_22_22_4_0 W123 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_22_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_22_4_0

section Prof_pk1_26_10_0_0
def pk1_26_10_0_0 : Profile := ⟨HS183, ML389, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_26_10_0_0_seedTab (i : ℕ) : Mass := ML390.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 0) i k = pk1_26_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_seedLimit_eq : pk1_26_10_0_0.seedLimit = (19468015803654009497 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0.history pk1_26_10_0_0_seedTab pk1_26_10_0_0_seedRun]; decide +kernel
private def pk1_26_10_0_0_pointTab (i : ℕ) : Mass := ML391.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 2) i k = pk1_26_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 2) pk1_26_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_pointLimit_eq : pk1_26_10_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 2) (fun _ => pk1_26_10_0_0.initialMass) pk1_26_10_0_0_pointTab pk1_26_10_0_0_pointRun]; decide +kernel
theorem pk1_26_10_0_0_valid : pk1_26_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_0_0 W124 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_0_0

section Prof_pk1_26_10_2_0
def pk1_26_10_2_0 : Profile := ⟨HS184, ML392, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_26_10_2_0_seedTab (i : ℕ) : Mass := ML393.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 0) i k = pk1_26_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_seedLimit_eq : pk1_26_10_2_0.seedLimit = (292771892965862775443 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0.history pk1_26_10_2_0_seedTab pk1_26_10_2_0_seedRun]; decide +kernel
private def pk1_26_10_2_0_pointTab (i : ℕ) : Mass := ML394.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 2) i k = pk1_26_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 2) pk1_26_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_pointLimit_eq : pk1_26_10_2_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 2) (fun _ => pk1_26_10_2_0.initialMass) pk1_26_10_2_0_pointTab pk1_26_10_2_0_pointRun]; decide +kernel
theorem pk1_26_10_2_0_valid : pk1_26_10_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_2_0 W125 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_2_0

section Prof_pk1_26_10_8_0
def pk1_26_10_8_0 : Profile := ⟨HS185, ML395, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_26_10_8_0_seedTab (i : ℕ) : Mass := ML159.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 0) i k = pk1_26_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_seedLimit_eq : pk1_26_10_8_0.seedLimit = (22611919361551958 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0.history pk1_26_10_8_0_seedTab pk1_26_10_8_0_seedRun]; decide +kernel
private def pk1_26_10_8_0_pointTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 2) i k = pk1_26_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 2) pk1_26_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_pointLimit_eq : pk1_26_10_8_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 2) (fun _ => pk1_26_10_8_0.initialMass) pk1_26_10_8_0_pointTab pk1_26_10_8_0_pointRun]; decide +kernel
theorem pk1_26_10_8_0_valid : pk1_26_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_8_0 W126 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_8_0

section Prof_pk1_26_18_0_0
def pk1_26_18_0_0 : Profile := ⟨HS186, ML396, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_26_18_0_0_seedTab (i : ℕ) : Mass := ML397.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 0) i k = pk1_26_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_seedLimit_eq : pk1_26_18_0_0.seedLimit = (12312795850315374391 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0.history pk1_26_18_0_0_seedTab pk1_26_18_0_0_seedRun]; decide +kernel
private def pk1_26_18_0_0_pointTab (i : ℕ) : Mass := ML398.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 2) i k = pk1_26_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 2) pk1_26_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_pointLimit_eq : pk1_26_18_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 2) (fun _ => pk1_26_18_0_0.initialMass) pk1_26_18_0_0_pointTab pk1_26_18_0_0_pointRun]; decide +kernel
theorem pk1_26_18_0_0_valid : pk1_26_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_0_0 W127 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_0_0

section Prof_pk1_26_18_16_0
def pk1_26_18_16_0 : Profile := ⟨HS187, ML399, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_26_18_16_0_seedTab (i : ℕ) : Mass := ML400.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 0) i k = pk1_26_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_seedLimit_eq : pk1_26_18_16_0.seedLimit = (12312795850315374391 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0.history pk1_26_18_16_0_seedTab pk1_26_18_16_0_seedRun]; decide +kernel
private def pk1_26_18_16_0_pointTab (i : ℕ) : Mass := ML401.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 2) i k = pk1_26_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 2) pk1_26_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_pointLimit_eq : pk1_26_18_16_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 2) (fun _ => pk1_26_18_16_0.initialMass) pk1_26_18_16_0_pointTab pk1_26_18_16_0_pointRun]; decide +kernel
theorem pk1_26_18_16_0_valid : pk1_26_18_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_16_0 W128 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_16_0

section Prof_pk1_26_18_18_0
def pk1_26_18_18_0 : Profile := ⟨HS188, ML402, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_26_18_18_0_seedTab (i : ℕ) : Mass := ML403.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 0) i k = pk1_26_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_seedLimit_eq : pk1_26_18_18_0.seedLimit = (185462291635565723089 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0.history pk1_26_18_18_0_seedTab pk1_26_18_18_0_seedRun]; decide +kernel
private def pk1_26_18_18_0_pointTab (i : ℕ) : Mass := ML404.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 2) i k = pk1_26_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 2) pk1_26_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_pointLimit_eq : pk1_26_18_18_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 2) (fun _ => pk1_26_18_18_0.initialMass) pk1_26_18_18_0_pointTab pk1_26_18_18_0_pointRun]; decide +kernel
theorem pk1_26_18_18_0_valid : pk1_26_18_18_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_18_0 W129 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_18_0

section Prof_pk1_26_18_2_0
def pk1_26_18_2_0 : Profile := ⟨HS189, ML405, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_26_18_2_0_seedTab (i : ℕ) : Mass := ML406.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 0) i k = pk1_26_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_seedLimit_eq : pk1_26_18_2_0.seedLimit = (185462291635565723089 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0.history pk1_26_18_2_0_seedTab pk1_26_18_2_0_seedRun]; decide +kernel
private def pk1_26_18_2_0_pointTab (i : ℕ) : Mass := ML407.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 2) i k = pk1_26_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 2) pk1_26_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_pointLimit_eq : pk1_26_18_2_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 2) (fun _ => pk1_26_18_2_0.initialMass) pk1_26_18_2_0_pointTab pk1_26_18_2_0_pointRun]; decide +kernel
theorem pk1_26_18_2_0_valid : pk1_26_18_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_2_0 W130 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_2_0

section Prof_pk1_26_26_10_0
def pk1_26_26_10_0 : Profile := ⟨HS190, ML408, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_26_26_10_0_seedTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 0) i k = pk1_26_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_seedLimit_eq : pk1_26_26_10_0.seedLimit = (339171947189232392 / 360960705 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0.history pk1_26_26_10_0_seedTab pk1_26_26_10_0_seedRun]; decide +kernel
private def pk1_26_26_10_0_pointTab (i : ℕ) : Mass := ML200.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 2) i k = pk1_26_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 2) pk1_26_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_pointLimit_eq : pk1_26_26_10_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 2) (fun _ => pk1_26_26_10_0.initialMass) pk1_26_26_10_0_pointTab pk1_26_26_10_0_pointRun]; decide +kernel
theorem pk1_26_26_10_0_valid : pk1_26_26_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_10_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_10_0

section Prof_pk1_26_26_18_0
def pk1_26_26_18_0 : Profile := ⟨HS191, ML409, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_26_26_18_0_seedTab (i : ℕ) : Mass := ML202.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 0) i k = pk1_26_26_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_seedLimit_eq : pk1_26_26_18_0.seedLimit = (292771892965862775443 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0.history pk1_26_26_18_0_seedTab pk1_26_26_18_0_seedRun]; decide +kernel
private def pk1_26_26_18_0_pointTab (i : ℕ) : Mass := ML203.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 2) i k = pk1_26_26_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 2) pk1_26_26_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_pointLimit_eq : pk1_26_26_18_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 2) (fun _ => pk1_26_26_18_0.initialMass) pk1_26_26_18_0_pointTab pk1_26_26_18_0_pointRun]; decide +kernel
theorem pk1_26_26_18_0_valid : pk1_26_26_18_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_18_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_18_0

section Prof_pk1_26_26_24_0
def pk1_26_26_24_0 : Profile := ⟨HS192, ML410, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_26_26_24_0_seedTab (i : ℕ) : Mass := ML193.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 0) i k = pk1_26_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_seedLimit_eq : pk1_26_26_24_0.seedLimit = (22592430992926958 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0.history pk1_26_26_24_0_seedTab pk1_26_26_24_0_seedRun]; decide +kernel
private def pk1_26_26_24_0_pointTab (i : ℕ) : Mass := ML194.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 2) i k = pk1_26_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 2) pk1_26_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_pointLimit_eq : pk1_26_26_24_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 2) (fun _ => pk1_26_26_24_0.initialMass) pk1_26_26_24_0_pointTab pk1_26_26_24_0_pointRun]; decide +kernel
theorem pk1_26_26_24_0_valid : pk1_26_26_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_24_0 W131 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_24_0

section Prof_pk1_26_26_2_0
def pk1_26_26_2_0 : Profile := ⟨HS193, ML411, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_26_26_2_0_seedTab (i : ℕ) : Mass := ML205.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 0) i k = pk1_26_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_seedLimit_eq : pk1_26_26_2_0.seedLimit = (292771892965862775443 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0.history pk1_26_26_2_0_seedTab pk1_26_26_2_0_seedRun]; decide +kernel
private def pk1_26_26_2_0_pointTab (i : ℕ) : Mass := ML206.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 2) i k = pk1_26_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 2) pk1_26_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_pointLimit_eq : pk1_26_26_2_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 2) (fun _ => pk1_26_26_2_0.initialMass) pk1_26_26_2_0_pointTab pk1_26_26_2_0_pointRun]; decide +kernel
theorem pk1_26_26_2_0_valid : pk1_26_26_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_2_0 W61 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_2_0

section Prof_pk1_26_26_8_0
def pk1_26_26_8_0 : Profile := ⟨HS194, ML412, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_26_26_8_0_seedTab (i : ℕ) : Mass := ML413.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 0) i k = pk1_26_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_seedLimit_eq : pk1_26_26_8_0.seedLimit = (22592430992926958 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0.history pk1_26_26_8_0_seedTab pk1_26_26_8_0_seedRun]; decide +kernel
private def pk1_26_26_8_0_pointTab (i : ℕ) : Mass := ML414.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 2) i k = pk1_26_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 2) pk1_26_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_pointLimit_eq : pk1_26_26_8_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 2) (fun _ => pk1_26_26_8_0.initialMass) pk1_26_26_8_0_pointTab pk1_26_26_8_0_pointRun]; decide +kernel
theorem pk1_26_26_8_0_valid : pk1_26_26_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_8_0 W132 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_8_0

section Prof_pk1_26_2_0_0
def pk1_26_2_0_0 : Profile := ⟨HS195, ML415, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_26_2_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 0) i k = pk1_26_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_seedLimit_eq : pk1_26_2_0_0.seedLimit = (12312795850315374391 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0.history pk1_26_2_0_0_seedTab pk1_26_2_0_0_seedRun]; decide +kernel
private def pk1_26_2_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 2) i k = pk1_26_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 2) pk1_26_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_pointLimit_eq : pk1_26_2_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 2) (fun _ => pk1_26_2_0_0.initialMass) pk1_26_2_0_0_pointTab pk1_26_2_0_0_pointRun]; decide +kernel
theorem pk1_26_2_0_0_valid : pk1_26_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_2_0_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_2_0_0

section Prof_pk1_2_2_0_0
def pk1_2_2_0_0 : Profile := ⟨HS196, ML416, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_2_2_0_0_seedTab (i : ℕ) : Mass := ML417.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 0) i k = pk1_2_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_seedLimit_eq : pk1_2_2_0_0.seedLimit = (325076568797285803006 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0.history pk1_2_2_0_0_seedTab pk1_2_2_0_0_seedRun]; decide +kernel
private def pk1_2_2_0_0_pointTab (i : ℕ) : Mass := ML418.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 2) i k = pk1_2_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 2) pk1_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_pointLimit_eq : pk1_2_2_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 2) (fun _ => pk1_2_2_0_0.initialMass) pk1_2_2_0_0_pointTab pk1_2_2_0_0_pointRun]; decide +kernel
theorem pk1_2_2_0_0_valid : pk1_2_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_0_0 W133 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_0_0

section Prof_pk1_2_2_2_0
def pk1_2_2_2_0 : Profile := ⟨HS197, ML419, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_2_2_2_0_seedTab (i : ℕ) : Mass := ML420.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 0) i k = pk1_2_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_seedLimit_eq : pk1_2_2_2_0.seedLimit = (4907187177630903611344 / 4821352136685 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0.history pk1_2_2_2_0_seedTab pk1_2_2_2_0_seedRun]; decide +kernel
private def pk1_2_2_2_0_pointTab (i : ℕ) : Mass := ML421.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 2) i k = pk1_2_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 2) pk1_2_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_pointLimit_eq : pk1_2_2_2_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 2) (fun _ => pk1_2_2_2_0.initialMass) pk1_2_2_2_0_pointTab pk1_2_2_2_0_pointRun]; decide +kernel
theorem pk1_2_2_2_0_valid : pk1_2_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_2_0 W134 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_2_0

section Prof_pk1_30_10_0_0
def pk1_30_10_0_0 : Profile := ⟨HS198, ML422, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_10_0_0_seedTab (i : ℕ) : Mass := ML236.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 0) i k = pk1_30_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_seedLimit_eq : pk1_30_10_0_0.seedLimit = (19200010710555987497 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0.history pk1_30_10_0_0_seedTab pk1_30_10_0_0_seedRun]; decide +kernel
private def pk1_30_10_0_0_pointTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 2) i k = pk1_30_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 2) pk1_30_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_pointLimit_eq : pk1_30_10_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 2) (fun _ => pk1_30_10_0_0.initialMass) pk1_30_10_0_0_pointTab pk1_30_10_0_0_pointRun]; decide +kernel
theorem pk1_30_10_0_0_valid : pk1_30_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_0_0 W135 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_0_0

section Prof_pk1_30_10_10_0
def pk1_30_10_10_0 : Profile := ⟨HS199, ML423, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_10_10_0_seedTab (i : ℕ) : Mass := ML424.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 0) i k = pk1_30_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_seedLimit_eq : pk1_30_10_10_0.seedLimit = (120550685359319227088 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0.history pk1_30_10_10_0_seedTab pk1_30_10_10_0_seedRun]; decide +kernel
private def pk1_30_10_10_0_pointTab (i : ℕ) : Mass := ML425.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 2) i k = pk1_30_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 2) pk1_30_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_pointLimit_eq : pk1_30_10_10_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 2) (fun _ => pk1_30_10_10_0.initialMass) pk1_30_10_10_0_pointTab pk1_30_10_10_0_pointRun]; decide +kernel
theorem pk1_30_10_10_0_valid : pk1_30_10_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_10_0 W136 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_10_0

section Prof_pk1_30_10_2_0
def pk1_30_10_2_0 : Profile := ⟨HS200, ML426, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_10_2_0_seedTab (i : ℕ) : Mass := ML427.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 0) i k = pk1_30_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_seedLimit_eq : pk1_30_10_2_0.seedLimit = (288438786620653955747 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0.history pk1_30_10_2_0_seedTab pk1_30_10_2_0_seedRun]; decide +kernel
private def pk1_30_10_2_0_pointTab (i : ℕ) : Mass := ML428.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 2) i k = pk1_30_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 2) pk1_30_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_pointLimit_eq : pk1_30_10_2_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 2) (fun _ => pk1_30_10_2_0.initialMass) pk1_30_10_2_0_pointTab pk1_30_10_2_0_pointRun]; decide +kernel
theorem pk1_30_10_2_0_valid : pk1_30_10_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_2_0 W137 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_2_0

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

section Prof_pk1_30_10_8_0
def pk1_30_10_8_0 : Profile := ⟨HS201, ML429, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_10_8_0_seedTab (i : ℕ) : Mass := ML240.getD i (fun _ => 0)
private theorem pk1_30_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 0) i k = pk1_30_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_seedLimit_eq : pk1_30_10_8_0.seedLimit = (8038946041193188838 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0.history pk1_30_10_8_0_seedTab pk1_30_10_8_0_seedRun]; decide +kernel
private def pk1_30_10_8_0_pointTab (i : ℕ) : Mass := ML241.getD i (fun _ => 0)
private theorem pk1_30_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 2) i k = pk1_30_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 2) pk1_30_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_pointLimit_eq : pk1_30_10_8_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 2) (fun _ => pk1_30_10_8_0.initialMass) pk1_30_10_8_0_pointTab pk1_30_10_8_0_pointRun]; decide +kernel
theorem pk1_30_10_8_0_valid : pk1_30_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_8_0 W138 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_8_0

section Prof_pk1_30_12_12_0
def pk1_30_12_12_0 : Profile := ⟨HS202, ML430, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_12_12_0_seedTab (i : ℕ) : Mass := ML431.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 0) i k = pk1_30_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_seedLimit_eq : pk1_30_12_12_0.seedLimit = (190088587025069725568 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0.history pk1_30_12_12_0_seedTab pk1_30_12_12_0_seedRun]; decide +kernel
private def pk1_30_12_12_0_pointTab (i : ℕ) : Mass := ML432.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 2) i k = pk1_30_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 2) pk1_30_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_pointLimit_eq : pk1_30_12_12_0.pointLimit = 666184139375 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 2) (fun _ => pk1_30_12_12_0.initialMass) pk1_30_12_12_0_pointTab pk1_30_12_12_0_pointRun]; decide +kernel
theorem pk1_30_12_12_0_valid : pk1_30_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_12_12_0 W139 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_12_12_0

section Prof_pk1_30_14_12_0
def pk1_30_14_12_0 : Profile := ⟨HS203, ML433, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_14_12_0_seedTab (i : ℕ) : Mass := ML434.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 0) i k = pk1_30_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_seedLimit_eq : pk1_30_14_12_0.seedLimit = (7871669453462950838 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0.history pk1_30_14_12_0_seedTab pk1_30_14_12_0_seedRun]; decide +kernel
private def pk1_30_14_12_0_pointTab (i : ℕ) : Mass := ML435.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 2) i k = pk1_30_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 2) pk1_30_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_pointLimit_eq : pk1_30_14_12_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 2) (fun _ => pk1_30_14_12_0.initialMass) pk1_30_14_12_0_pointTab pk1_30_14_12_0_pointRun]; decide +kernel
theorem pk1_30_14_12_0_valid : pk1_30_14_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_12_0 W140 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_12_0

section Prof_pk1_30_14_4_0
def pk1_30_14_4_0 : Profile := ⟨HS204, ML436, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_14_4_0_seedTab (i : ℕ) : Mass := ML437.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 0) i k = pk1_30_14_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_seedLimit_eq : pk1_30_14_4_0.seedLimit = (18809698672518765497 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0.history pk1_30_14_4_0_seedTab pk1_30_14_4_0_seedRun]; decide +kernel
private def pk1_30_14_4_0_pointTab (i : ℕ) : Mass := ML438.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 2) i k = pk1_30_14_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 2) pk1_30_14_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_pointLimit_eq : pk1_30_14_4_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 2) (fun _ => pk1_30_14_4_0.initialMass) pk1_30_14_4_0_pointTab pk1_30_14_4_0_pointRun]; decide +kernel
theorem pk1_30_14_4_0_valid : pk1_30_14_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_4_0 W141 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_4_0

section Prof_pk1_30_14_8_0
def pk1_30_14_8_0 : Profile := ⟨HS205, ML439, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_14_8_0_seedTab (i : ℕ) : Mass := ML440.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 0) i k = pk1_30_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_seedLimit_eq : pk1_30_14_8_0.seedLimit = (7960189104862696838 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0.history pk1_30_14_8_0_seedTab pk1_30_14_8_0_seedRun]; decide +kernel
private def pk1_30_14_8_0_pointTab (i : ℕ) : Mass := ML441.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 2) i k = pk1_30_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 2) pk1_30_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_pointLimit_eq : pk1_30_14_8_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 2) (fun _ => pk1_30_14_8_0.initialMass) pk1_30_14_8_0_pointTab pk1_30_14_8_0_pointRun]; decide +kernel
theorem pk1_30_14_8_0_valid : pk1_30_14_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_8_0 W142 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_8_0

section Prof_pk1_30_18_0_0
def pk1_30_18_0_0 : Profile := ⟨HS206, ML442, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_18_0_0_seedTab (i : ℕ) : Mass := ML261.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 0) i k = pk1_30_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_seedLimit_eq : pk1_30_18_0_0.seedLimit = (12146887935540408391 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0.history pk1_30_18_0_0_seedTab pk1_30_18_0_0_seedRun]; decide +kernel
private def pk1_30_18_0_0_pointTab (i : ℕ) : Mass := ML262.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 2) i k = pk1_30_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 2) pk1_30_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_pointLimit_eq : pk1_30_18_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 2) (fun _ => pk1_30_18_0_0.initialMass) pk1_30_18_0_0_pointTab pk1_30_18_0_0_pointRun]; decide +kernel
theorem pk1_30_18_0_0_valid : pk1_30_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_0_0 W143 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_0_0

section Prof_pk1_30_18_16_0
def pk1_30_18_16_0 : Profile := ⟨HS207, ML443, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_18_16_0_seedTab (i : ℕ) : Mass := ML264.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 0) i k = pk1_30_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_seedLimit_eq : pk1_30_18_16_0.seedLimit = (12146887935540408391 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0.history pk1_30_18_16_0_seedTab pk1_30_18_16_0_seedRun]; decide +kernel
private def pk1_30_18_16_0_pointTab (i : ℕ) : Mass := ML265.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 2) i k = pk1_30_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 2) pk1_30_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_pointLimit_eq : pk1_30_18_16_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 2) (fun _ => pk1_30_18_16_0.initialMass) pk1_30_18_16_0_pointTab pk1_30_18_16_0_pointRun]; decide +kernel
theorem pk1_30_18_16_0_valid : pk1_30_18_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_16_0 W144 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_16_0

section Prof_pk1_30_18_2_0
def pk1_30_18_2_0 : Profile := ⟨HS208, ML444, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_18_2_0_seedTab (i : ℕ) : Mass := ML269.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 0) i k = pk1_30_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_seedLimit_eq : pk1_30_18_2_0.seedLimit = (182779892469484072801 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0.history pk1_30_18_2_0_seedTab pk1_30_18_2_0_seedRun]; decide +kernel
private def pk1_30_18_2_0_pointTab (i : ℕ) : Mass := ML270.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 2) i k = pk1_30_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 2) pk1_30_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_pointLimit_eq : pk1_30_18_2_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 2) (fun _ => pk1_30_18_2_0.initialMass) pk1_30_18_2_0_pointTab pk1_30_18_2_0_pointRun]; decide +kernel
theorem pk1_30_18_2_0_valid : pk1_30_18_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_2_0 W84 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_2_0

section Prof_pk1_30_22_16_0
def pk1_30_22_16_0 : Profile := ⟨HS209, ML445, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_22_16_0_seedTab (i : ℕ) : Mass := ML446.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 0) i k = pk1_30_22_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_seedLimit_eq : pk1_30_22_16_0.seedLimit = (12033127916396364391 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0.history pk1_30_22_16_0_seedTab pk1_30_22_16_0_seedRun]; decide +kernel
private def pk1_30_22_16_0_pointTab (i : ℕ) : Mass := ML447.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 2) i k = pk1_30_22_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 2) pk1_30_22_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_pointLimit_eq : pk1_30_22_16_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 2) (fun _ => pk1_30_22_16_0.initialMass) pk1_30_22_16_0_pointTab pk1_30_22_16_0_pointRun]; decide +kernel
theorem pk1_30_22_16_0_valid : pk1_30_22_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_22_16_0 W145 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_22_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_22_16_0

section Prof_pk1_30_24_0_0
def pk1_30_24_0_0 : Profile := ⟨HS210, ML448, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_24_0_0_seedTab (i : ℕ) : Mass := ML278.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 0) i k = pk1_30_24_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_seedLimit_eq : pk1_30_24_0_0.seedLimit = (462360909271115069567 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0.history pk1_30_24_0_0_seedTab pk1_30_24_0_0_seedRun]; decide +kernel
private def pk1_30_24_0_0_pointTab (i : ℕ) : Mass := ML279.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 2) i k = pk1_30_24_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 2) pk1_30_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_pointLimit_eq : pk1_30_24_0_0.pointLimit = 666184139375 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 2) (fun _ => pk1_30_24_0_0.initialMass) pk1_30_24_0_0_pointTab pk1_30_24_0_0_pointRun]; decide +kernel
theorem pk1_30_24_0_0_valid : pk1_30_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_24_0_0 W146 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_24_0_0

section Prof_pk1_30_26_0_0
def pk1_30_26_0_0 : Profile := ⟨HS211, ML449, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_26_0_0_seedTab (i : ℕ) : Mass := ML450.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 0) i k = pk1_30_26_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_seedLimit_eq : pk1_30_26_0_0.seedLimit = (19200010710555987497 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0.history pk1_30_26_0_0_seedTab pk1_30_26_0_0_seedRun]; decide +kernel
private def pk1_30_26_0_0_pointTab (i : ℕ) : Mass := ML451.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 2) i k = pk1_30_26_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 2) pk1_30_26_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_pointLimit_eq : pk1_30_26_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 2) (fun _ => pk1_30_26_0_0.initialMass) pk1_30_26_0_0_pointTab pk1_30_26_0_0_pointRun]; decide +kernel
theorem pk1_30_26_0_0_valid : pk1_30_26_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_0_0 W147 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_0_0

section Prof_pk1_30_26_10_0
def pk1_30_26_10_0 : Profile := ⟨HS212, ML452, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_26_10_0_seedTab (i : ℕ) : Mass := ML453.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 0) i k = pk1_30_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_seedLimit_eq : pk1_30_26_10_0.seedLimit = (120388356241034905088 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0.history pk1_30_26_10_0_seedTab pk1_30_26_10_0_seedRun]; decide +kernel
private def pk1_30_26_10_0_pointTab (i : ℕ) : Mass := ML454.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 2) i k = pk1_30_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 2) pk1_30_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_pointLimit_eq : pk1_30_26_10_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 2) (fun _ => pk1_30_26_10_0.initialMass) pk1_30_26_10_0_pointTab pk1_30_26_10_0_pointRun]; decide +kernel
theorem pk1_30_26_10_0_valid : pk1_30_26_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_10_0 W148 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_10_0

section Prof_pk1_30_26_16_0
def pk1_30_26_16_0 : Profile := ⟨HS213, ML455, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_26_16_0_seedTab (i : ℕ) : Mass := ML456.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 0) i k = pk1_30_26_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_seedLimit_eq : pk1_30_26_16_0.seedLimit = (19200010710555987497 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0.history pk1_30_26_16_0_seedTab pk1_30_26_16_0_seedRun]; decide +kernel
private def pk1_30_26_16_0_pointTab (i : ℕ) : Mass := ML457.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 2) i k = pk1_30_26_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 2) pk1_30_26_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_pointLimit_eq : pk1_30_26_16_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 2) (fun _ => pk1_30_26_16_0.initialMass) pk1_30_26_16_0_pointTab pk1_30_26_16_0_pointRun]; decide +kernel
theorem pk1_30_26_16_0_valid : pk1_30_26_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_16_0 W149 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_16_0

section Prof_pk1_30_26_24_0
def pk1_30_26_24_0 : Profile := ⟨HS214, ML458, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_26_24_0_seedTab (i : ℕ) : Mass := ML285.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 0) i k = pk1_30_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_seedLimit_eq : pk1_30_26_24_0.seedLimit = (2676245985760812946 / 2686516875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0.history pk1_30_26_24_0_seedTab pk1_30_26_24_0_seedRun]; decide +kernel
private def pk1_30_26_24_0_pointTab (i : ℕ) : Mass := ML286.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 2) i k = pk1_30_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 2) pk1_30_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_pointLimit_eq : pk1_30_26_24_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 2) (fun _ => pk1_30_26_24_0.initialMass) pk1_30_26_24_0_pointTab pk1_30_26_24_0_pointRun]; decide +kernel
theorem pk1_30_26_24_0_valid : pk1_30_26_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_24_0 W150 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_24_0

section Prof_pk1_30_26_26_0
def pk1_30_26_26_0 : Profile := ⟨HS215, ML459, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_26_26_0_seedTab (i : ℕ) : Mass := ML460.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 0) i k = pk1_30_26_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_seedLimit_eq : pk1_30_26_26_0.seedLimit = (40128547019550073696 / 43435604835 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0.history pk1_30_26_26_0_seedTab pk1_30_26_26_0_seedRun]; decide +kernel
private def pk1_30_26_26_0_pointTab (i : ℕ) : Mass := ML461.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 2) i k = pk1_30_26_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 2) pk1_30_26_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_pointLimit_eq : pk1_30_26_26_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 2) (fun _ => pk1_30_26_26_0.initialMass) pk1_30_26_26_0_pointTab pk1_30_26_26_0_pointRun]; decide +kernel
theorem pk1_30_26_26_0_valid : pk1_30_26_26_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_26_0 W151 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_26_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_26_0

section Prof_pk1_30_26_2_0
def pk1_30_26_2_0 : Profile := ⟨HS216, ML462, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_26_2_0_seedTab (i : ℕ) : Mass := ML288.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 0) i k = pk1_30_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_seedLimit_eq : pk1_30_26_2_0.seedLimit = (288438786620653955747 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0.history pk1_30_26_2_0_seedTab pk1_30_26_2_0_seedRun]; decide +kernel
private def pk1_30_26_2_0_pointTab (i : ℕ) : Mass := ML289.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 2) i k = pk1_30_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 2) pk1_30_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_pointLimit_eq : pk1_30_26_2_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 2) (fun _ => pk1_30_26_2_0.initialMass) pk1_30_26_2_0_pointTab pk1_30_26_2_0_pointRun]; decide +kernel
theorem pk1_30_26_2_0_valid : pk1_30_26_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_2_0 W88 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_2_0

section Prof_pk1_30_26_8_0
def pk1_30_26_8_0 : Profile := ⟨HS217, ML463, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_26_8_0_seedTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 0) i k = pk1_30_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_seedLimit_eq : pk1_30_26_8_0.seedLimit = (8028905892857938838 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0.history pk1_30_26_8_0_seedTab pk1_30_26_8_0_seedRun]; decide +kernel
private def pk1_30_26_8_0_pointTab (i : ℕ) : Mass := ML292.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 2) i k = pk1_30_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 2) pk1_30_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_pointLimit_eq : pk1_30_26_8_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 2) (fun _ => pk1_30_26_8_0.initialMass) pk1_30_26_8_0_pointTab pk1_30_26_8_0_pointRun]; decide +kernel
theorem pk1_30_26_8_0_valid : pk1_30_26_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_8_0 W152 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_8_0

section Prof_pk1_30_2_0_0
def pk1_30_2_0_0 : Profile := ⟨HS218, ML464, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_2_0_0_seedTab (i : ℕ) : Mass := ML320.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 0) i k = pk1_30_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_seedLimit_eq : pk1_30_2_0_0.seedLimit = (12146887935540408391 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0.history pk1_30_2_0_0_seedTab pk1_30_2_0_0_seedRun]; decide +kernel
private def pk1_30_2_0_0_pointTab (i : ℕ) : Mass := ML321.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 2) i k = pk1_30_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 2) pk1_30_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_pointLimit_eq : pk1_30_2_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 2) (fun _ => pk1_30_2_0_0.initialMass) pk1_30_2_0_0_pointTab pk1_30_2_0_0_pointRun]; decide +kernel
theorem pk1_30_2_0_0_valid : pk1_30_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_0_0 W153 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_0_0

section Prof_pk1_30_2_2_0
def pk1_30_2_2_0 : Profile := ⟨HS219, ML465, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_2_2_0_seedTab (i : ℕ) : Mass := ML324.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 0) i k = pk1_30_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_seedLimit_eq : pk1_30_2_2_0.seedLimit = (182779892469484072801 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0.history pk1_30_2_2_0_seedTab pk1_30_2_2_0_seedRun]; decide +kernel
private def pk1_30_2_2_0_pointTab (i : ℕ) : Mass := ML325.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 2) i k = pk1_30_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 2) pk1_30_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_pointLimit_eq : pk1_30_2_2_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 2) (fun _ => pk1_30_2_2_0.initialMass) pk1_30_2_2_0_pointTab pk1_30_2_2_0_pointRun]; decide +kernel
theorem pk1_30_2_2_0_valid : pk1_30_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_2_0 W101 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_2_0

section Prof_pk1_30_30_0_0
def pk1_30_30_0_0 : Profile := ⟨HS220, ML466, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_0_0_seedTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 0) i k = pk1_30_30_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_seedLimit_eq : pk1_30_30_0_0.seedLimit = (19016244525784839497 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0.history pk1_30_30_0_0_seedTab pk1_30_30_0_0_seedRun]; decide +kernel
private def pk1_30_30_0_0_pointTab (i : ℕ) : Mass := ML295.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 2) i k = pk1_30_30_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 2) pk1_30_30_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_pointLimit_eq : pk1_30_30_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 2) (fun _ => pk1_30_30_0_0.initialMass) pk1_30_30_0_0_pointTab pk1_30_30_0_0_pointRun]; decide +kernel
theorem pk1_30_30_0_0_valid : pk1_30_30_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_0_0 W154 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_0_0

section Prof_pk1_30_30_10_0
def pk1_30_30_10_0 : Profile := ⟨HS221, ML467, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_10_0_seedTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 0) i k = pk1_30_30_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_seedLimit_eq : pk1_30_30_10_0.seedLimit = (119115014094443510432 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0.history pk1_30_30_10_0_seedTab pk1_30_30_10_0_seedRun]; decide +kernel
private def pk1_30_30_10_0_pointTab (i : ℕ) : Mass := ML298.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 2) i k = pk1_30_30_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 2) pk1_30_30_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_pointLimit_eq : pk1_30_30_10_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 2) (fun _ => pk1_30_30_10_0.initialMass) pk1_30_30_10_0_pointTab pk1_30_30_10_0_pointRun]; decide +kernel
theorem pk1_30_30_10_0_valid : pk1_30_30_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_10_0 W91 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_10_0

section Prof_pk1_30_30_12_0
def pk1_30_30_12_0 : Profile := ⟨HS222, ML468, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_12_0_seedTab (i : ℕ) : Mass := ML469.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 0) i k = pk1_30_30_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_seedLimit_eq : pk1_30_30_12_0.seedLimit = (7861629305127700838 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0.history pk1_30_30_12_0_seedTab pk1_30_30_12_0_seedRun]; decide +kernel
private def pk1_30_30_12_0_pointTab (i : ℕ) : Mass := ML470.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 2) i k = pk1_30_30_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 2) pk1_30_30_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_pointLimit_eq : pk1_30_30_12_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 2) (fun _ => pk1_30_30_12_0.initialMass) pk1_30_30_12_0_pointTab pk1_30_30_12_0_pointRun]; decide +kernel
theorem pk1_30_30_12_0_valid : pk1_30_30_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_12_0 W155 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_12_0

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

namespace pk1_18_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,43231568367,0,221477884],
![0,0,0,0],
![1451306575395,112425039368,7709782957,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,774429616],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9985380492,0,221182376],
![0,0,0,0],
![0,392543037006,69600668707,1660936877],
![5965100034672,0,0,0],
![39117082418781,0,0,0],
![0,996342146789,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738245989,108328713556,31520787461,378214378]
  | some i => match i.val with
    | 1 => ![449053918085,132168634401,16823242443,402136946]
    | 3 => ![414342916038,122075257507,19107126218,437540839]
    | 4 => ![414342916038,132168634401,16823242443,437540839]
    | 5 => ![1066035406800,96854519928,16823242546,568778589]
    | 7 => ![1159061000360,96861310114,16829096977,519178885]
    | 9 => ![1046604164656,94996307846,17796694102,579173247]
    | 10 => ![1158657773978,96854519928,16823242546,519382366]
    | 12 => ![1003826273535,95298796607,17362629207,605105194]
    | 13 => ![1180055725625,97238104648,21040212196,509640590]
    | 15 => ![2352472986006,96854519928,16823242546,519382366]
    | 16 => ![3790849789636,123946764671,44300185476,294514862]
    | 17 => ![1977911036315,96854519928,16823242546,519382366]
    | 18 => ![3004206099872,128697717398,37061715623,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132146384184,16819430931,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 164585535, 164585535, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 104551248, 104551248, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2329138, 2329138, 3090685, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5326588, 6319644, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,122054646900,19102943702,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 179907510, 179907510, 138176346, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 104551248, 107087886, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2117126, 2117126, 2815682, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 3774888, 3686650, 2737165, 2239589]⟩,
⟨67524,132146384184,16819430931,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 164585535, 164585535, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 104551248, 104551248, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2329138, 2329138, 3090685, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5326588, 6407580, 3774888, 3774888, 2737165, 2239589]⟩,
⟨52162,96838006284,16819487513,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 72206010, 104551248, 104551248, 142866985, 169960505],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5562158, 3774888, 3774888, 2712630, 2239589]⟩,
⟨53724,96844795367,16825336813,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 164624811, 164624811, 126438603, 80423193, 80423193, 80423193, 151414130, 80423193, 80423193, 80423193, 151414130, 75242558, 74500551, 104557750, 104557750, 143143811, 169967007],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2328484, 2328484, 3089840, 4967008, 4967008, 4967008, 2548578, 4967008, 4967008, 4967008, 2548578, 5325345, 5379420, 3774662, 3774662, 2706548, 2239481]⟩,
⟨51492,94980096057,17792783908,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 171116166, 171116166, 131424231, 83594379, 83594379, 83594379, 157384574, 83594379, 83594379, 83594379, 157384574, 78209465, 71726722, 104551248, 104551248, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2223355, 2223355, 2964024, 4778318, 4778318, 4778318, 2449109, 4778318, 4778318, 4778318, 2449109, 5120022, 5600328, 3774888, 3774888, 2713900, 2228565]⟩,
⟨54930,96838006284,16819486048,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 146945235, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74490605, 104551248, 104551248, 143142611, 169960505],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2623032, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5380212, 3774888, 3774888, 2706574, 2239589]⟩,
⟨51440,95282535681,17358782174,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 168204138, 168204138, 129187674, 82171782, 82171782, 82171782, 154706227, 82171782, 82171782, 82171782, 154706227, 76878508, 70671579, 105150328, 105150328, 142681863, 170559585],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2268851, 2268851, 3013160, 4862965, 4862965, 4862965, 2493731, 4862965, 4862965, 4862965, 2493731, 5212130, 5684360, 3754049, 3754049, 2716697, 2230080]⟩,
⟨59598,97221528693,21035732096,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 192876072, 192876072, 148136737, 91721345, 91721345, 91721345, 168787236, 91721345, 91721345, 91721345, 168787236, 88154944, 75018400, 109234904, 109234904, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 1960422, 1960422, 2603181, 4337399, 4337399, 4337399, 2259136, 4337399, 4337399, 4337399, 2259136, 4517610, 5340858, 3611966, 3611966, 2705176, 2225282]⟩,
⟨49350,96838006284,16819499446,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 103936881, 104551248, 104551248, 146695169, 169960505],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801807, 3801807, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 3796259, 3774888, 3774888, 2628526, 2239589]⟩,
⟨29424,123925850048,44292064719,0,0,0,0,[191537062, 191537062, 191537062, 191537062, 191537062, 191537062, 202924353, 233134657, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 139415437, 135069026, 135069026, 150975494, 176271823],[1976602, 1976602, 1976602, 1976602, 1976602, 1976602, 1839006, 1590114, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 2788459, 2883949, 2883949, 2555886, 2161057]⟩,
⟨50208,96838006284,16819492122,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 104551248, 104551248, 145580547, 169960505],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801807, 3801807, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4186985, 3774888, 3774888, 2653014, 2239589]⟩,
⟨47855,128676031010,37054687119,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 189478738, 189478738, 202924353, 202924353, 202924353, 146733229, 146733229, 146733229, 202924353, 146733229, 146733229, 146733229, 202924353, 137281088, 120012328, 127029485, 127029485, 148634598, 174670335],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2001474, 2001474, 1839006, 1839006, 1839006, 2627690, 2627690, 2627690, 1839006, 2627690, 2627690, 2627690, 1839006, 2835350, 3269848, 3073288, 3073288, 2594887, 2180409]⟩,
⟨75098,108310335995,31514505147,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 250671240, 250671240, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 84408197, 115230511, 120875350, 144339123, 171731653],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3607217, 3607217, 1445636, 1445636, 1996217, 3827347, 3827347, 3827347, 1996217, 3827347, 3827347, 3827347, 1996217, 3827347, 4729895, 3403794, 3245674, 2680287, 2215918]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_18_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_0_0 lg mn ≤ 117781086641744938 := by decide +kernel
theorem cert : Cert pk1_18_2_0_0 ![5000000000000,1490000000000,0,0] 117781086641744938 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_0_0 117781086641744938 ≤ 120300295215927801 := by decide +kernel
end pk1_18_2_0_0_v

namespace pk1_18_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111396957248,0,0,477238333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![502023821442,57562530660,0,933261044],
![0,0,0,0],
![1524345539819,109408644157,6422462614,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9923923264,0,221182377],
![0,0,0,0],
![0,390498765366,70409163980,1627629200],
![5965100034672,0,0,0],
![39117082418781,0,0,0],
![0,994834662913,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102334929,94962350945,27723069908,453014303]
  | some i => match i.val with
    | 1 => ![449053918085,130052518894,17302067468,402136946]
    | 3 => ![414342916526,120116327923,19550384355,437540859]
    | 4 => ![414342916526,128881538194,17567031770,437540859]
    | 5 => ![763266067198,89153165591,17302067485,644816274]
    | 7 => ![822603342292,86414873477,18485128720,574199115]
    | 9 => ![749996704535,89153165591,17302067485,644816274]
    | 10 => ![822792573627,86413667322,18526924726,574050556]
    | 12 => ![725767272399,89295007868,17302067485,655441390]
    | 13 => ![850368108176,87235351277,23154321509,554735543]
    | 15 => ![1812892917307,86134072306,17959569102,592473733]
    | 16 => ![3622377035384,115478103413,45555716492,310840440]
    | 17 => ![1812892917307,86134245938,17959569102,592473733]
    | 18 => ![1824859102003,110140026717,29015471305,332468804]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130030612427,17298178174,140361184,2767682,103142248,3829866,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 159161568, 159161568, 122242596, 77754257, 77754257, 77754257, 143559294, 77754257, 77754257, 77754257, 143559294, 72745547, 63805705, 104551248, 104551248, 141853527, 169960505],[5746710, 5746710, 5746710, 5746710, 5746710, 5746710, 6852295, 6852295, 2419503, 2419503, 3207376, 5151524, 5151524, 5151524, 2697420, 5151524, 5151524, 5151524, 2697420, 5519189, 6319644, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,120096035533,19546129835,129511539,3006045,95169554,4167044,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 174244931, 174244931, 133827241, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 104551248, 107048383, 141750234, 169960505],[6139443, 6139443, 6139443, 6139443, 6139443, 6139443, 7092366, 7092366, 2185549, 2185549, 2911230, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 3774888, 3688025, 2737165, 2239589]⟩,
⟨67524,128859821946,17563099434,129511539,3006045,95169554,4167044,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 160939144, 160939144, 123607847, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 73557997, 62949534, 104551248, 104845535, 141750234, 169960505],[6139443, 6139443, 6139443, 6139443, 6139443, 6139443, 7092366, 7092366, 2389888, 2389888, 3169133, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5454485, 6407580, 3774888, 3764651, 2737165, 2239589]⟩,
⟨52162,89137902987,17298234669,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 159161568, 159161568, 122242596, 77754257, 77754257, 77754257, 146389282, 77754257, 77754257, 77754257, 146389282, 72745547, 68808279, 104551248, 104551248, 142457065, 169960505],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5720398, 5720398, 2419503, 2419503, 3207376, 5151524, 5151524, 5151524, 2635246, 5151524, 5151524, 5151524, 2635246, 5519189, 5844491, 3774888, 3774888, 2721636, 2239589]⟩,
⟨53724,86400055693,18481099543,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73512075, 73512075, 167098414, 167098414, 128338421, 81631601, 81631601, 81631601, 153689220, 81631601, 81631601, 81631601, 153689220, 76373124, 70271873, 105865237, 105865237, 142633641, 170564874],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5458143, 5458143, 2287273, 2287273, 3036623, 4895106, 4895106, 4895106, 2510675, 4895106, 4895106, 4895106, 2510675, 5247105, 5716193, 3729181, 3729181, 2717756, 2230016]⟩,
⟨51492,89137902987,17298237640,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 159161568, 159161568, 122242596, 77754257, 77754257, 77754257, 146389282, 77754257, 77754257, 77754257, 146389282, 72745547, 68480982, 104551248, 104551248, 142417578, 169960505],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5783251, 5783251, 2419503, 2419503, 3207376, 5151524, 5151524, 5151524, 2635246, 5151524, 5151524, 5151524, 2635246, 5519189, 5874212, 3774888, 3774888, 2722503, 2239589]⟩,
⟨54930,86398849734,18522891475,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 167378813, 167378813, 128553778, 81768583, 81768583, 81768583, 153947118, 81768583, 81768583, 81768583, 153947118, 76501281, 70276544, 105869990, 105869990, 142634204, 170565259],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5457306, 5457306, 2282601, 2282601, 3030591, 4886955, 4886955, 4886955, 2506378, 4886955, 4886955, 4886955, 2506378, 5238236, 5715821, 3729015, 3729015, 2717744, 2230012]⟩,
⟨51440,89279722223,17298230290,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 159161568, 159161568, 122242596, 77754257, 77754257, 77754257, 146389282, 77754257, 77754257, 77754257, 146389282, 72745547, 67883344, 104551248, 104551248, 142345476, 169960505],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5905356, 5905356, 2419503, 2419503, 3207376, 5151524, 5151524, 5151524, 2635246, 5151524, 5151524, 5151524, 2635246, 5519189, 5928482, 3774888, 3774888, 2724087, 2239589]⟩,
⟨59598,87220400212,23149497985,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 198422799, 198422799, 152396840, 86755313, 86755313, 86755313, 159648657, 86755313, 86755313, 86755313, 159648657, 86755313, 70956709, 107601627, 107601627, 142716263, 170621399],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5338469, 5338469, 1893399, 1893399, 2532206, 4590239, 4590239, 4590239, 2411388, 4590239, 4590239, 4590239, 2411388, 4590239, 5661652, 3668780, 3668780, 2715941, 2229333]⟩,
⟨49350,86119300136,17955641411,0,0,0,0,[101221475, 101221475, 101221475, 101221475, 101221475, 101221475, 110817275, 110817275, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 94698049, 105281514, 105281514, 145580547, 170690771],[3911098, 3911098, 3911098, 3911098, 3911098, 3911098, 3556922, 3556922, 2346014, 2346014, 3112478, 5002397, 5002397, 5002397, 2564703, 5002397, 5002397, 5002397, 2564703, 5358629, 4186985, 3749486, 3749486, 2653014, 2228495]⟩,
⟨29424,115458564475,45547391781,0,0,0,0,[182469420, 182469420, 182469420, 182469420, 182469420, 182469420, 202924353, 202924353, 202924353, 202924353, 202924353, 170352280, 170352280, 170352280, 202924353, 170352280, 170352280, 170352280, 202924353, 159378667, 139330224, 135931689, 135931689, 150965214, 176264790],[2086170, 2086170, 2086170, 2086170, 2086170, 2086170, 1839006, 1839006, 1839006, 1839006, 1839006, 2233062, 2233062, 2233062, 1839006, 2233062, 2233062, 2233062, 1839006, 2415886, 2790332, 2864996, 2864996, 2556058, 2161142]⟩,
⟨50208,86119473740,17955634088,0,0,0,0,[101221475, 101221475, 101221475, 101221475, 101221475, 101221475, 110817275, 110817275, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 94698049, 105281514, 105281514, 145580547, 170669230],[3911098, 3911098, 3911098, 3911098, 3911098, 3911098, 3556922, 3556922, 2346014, 2346014, 3112478, 5002397, 5002397, 5002397, 2564703, 5002397, 5002397, 5002397, 2564703, 5358629, 4186985, 3749486, 3749486, 2653014, 2228755]⟩,
⟨47855,110121354919,29009749866,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 129133695, 129133695, 202924353, 202924353, 170456466, 116143564, 116143564, 116143564, 202924353, 116143564, 116143564, 116143564, 213729435, 108661923, 94993204, 117560958, 117560958, 145616156, 172605315],[2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 3014346, 3014346, 1839006, 1839006, 2231326, 3378218, 3378218, 3378218, 1839006, 3378218, 3378218, 3378218, 1749986, 3631897, 4174503, 3338515, 3338515, 2652231, 2205361]⟩,
⟨66114,94946144673,27717451688,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 202924353, 202924353, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 75340650, 110717895, 116125528, 143245165, 170983239],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4699648, 4699648, 1839006, 1839006, 2247057, 4317490, 4317490, 4317490, 2247057, 4317490, 4317490, 4317490, 2247057, 4317490, 5318557, 3560379, 3378723, 2704321, 2224961]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_18_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_2_0 lg mn ≤ 108910981628400459 := by decide +kernel
theorem cert : Cert pk1_18_2_2_0 ![5000000000000,1490000000000,0,0] 108910981628400459 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_2_0 108910981628400459 ≤ 111329612158667968 := by decide +kernel
end pk1_18_2_2_0_v

namespace pk1_22_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,23233630222,0,293879437],
![0,0,0,0],
![1558675441562,133018744463,7558565611,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,712444916],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9923923264,0,221184709],
![0,0,0,0],
![0,337161233902,65302617550,1834415158],
![4418979325048,0,0,0],
![39377743682600,0,0,0],
![0,1072686137604,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738258942,109873244159,31216886733,378214378]
  | some i => match i.val with
    | 1 => ![449053904558,132168634401,16823242442,402136946]
    | 3 => ![414342925536,122075257507,19107126217,437540901]
    | 4 => ![414342925536,132168634401,16823242442,437540901]
    | 5 => ![1066035403761,96852948535,16823466090,566251720]
    | 7 => ![1159060988087,96861310114,16829096952,519178754]
    | 9 => ![1046604164656,96852793041,17796694106,578179251]
    | 10 => ![1158657785154,96854108237,16823242442,519426353]
    | 12 => ![1003826276184,98060301652,17362629207,604436555]
    | 13 => ![1180055727006,97238127323,21040211872,508578566]
    | 15 => ![2998972590436,96852948535,16823466090,519416449]
    | 16 => ![3981801047093,130950465086,44451403149,274012940]
    | 17 => ![2543424117793,96852948535,16823466090,519416449]
    | 18 => ![3031895034199,128697717398,35710640260,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132146384184,16819430930,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 163571058, 163571058, 125629295, 72253512, 72253512, 72253512, 150444959, 72253512, 72253512, 72253512, 150444959, 72253512, 59095763, 99609600, 99609600, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2346040, 2346040, 3112509, 5558375, 5558375, 5558375, 2564725, 5558375, 5558375, 5558375, 2564725, 5558375, 6837045, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,122054646900,19102943701,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 178893032, 178893032, 137397204, 71206714, 71206714, 71206714, 162706312, 71206714, 71206714, 71206714, 162706312, 71206714, 58239593, 99609600, 102146238, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2129384, 2129384, 2832799, 5641742, 5641742, 5641742, 2360447, 5641742, 5641742, 5641742, 2360447, 5641742, 6937613, 3979267, 3871989, 2833689, 2312176]⟩,
⟨67524,132146384184,16819430930,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 163571058, 163571058, 125629295, 71206714, 71206714, 71206714, 150444959, 71206714, 71206714, 71206714, 150444959, 71206714, 58239593, 99609600, 99609600, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2346040, 2346040, 3112509, 5641742, 5641742, 5641742, 2564725, 5641742, 5641742, 5641742, 2564725, 5641742, 6937613, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,96836435147,16819711020,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 67496069, 99609848, 99609848, 138473479, 165603908],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2346015, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2564702, 5358629, 5963650, 3979257, 3979257, 2809154, 2312172]⟩,
⟨53724,96844795367,16825336788,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 163610334, 163610334, 125659461, 79927596, 79927596, 79927596, 150481083, 79927596, 79927596, 79927596, 150481083, 74778885, 69790609, 99616102, 99616102, 138750305, 165610162],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2345385, 2345385, 3111664, 5001119, 5001119, 5001119, 2564123, 5001119, 5001119, 5001119, 2564123, 5357434, 5755287, 3978992, 3978992, 2803072, 2312067]⟩,
⟨51492,96836279677,17792783912,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 170101688, 170101688, 130645089, 81938155, 81938155, 81938155, 156451527, 81938155, 81938155, 81938155, 146945235, 77745793, 67016781, 99609600, 98066002, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2237237, 2237237, 2981141, 4876866, 4876866, 4876866, 2464654, 4876866, 4876866, 4876866, 2623032, 5152110, 6007173, 3979267, 4044549, 2810424, 2300106]⟩,
⟨54930,96837594660,16819485944,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 163571058, 163571058, 125629295, 79908408, 79908408, 79908408, 150444959, 79908408, 79908408, 79908408, 150444959, 74760934, 69780664, 99609600, 99609600, 138749105, 165603660],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2346040, 2346040, 3112509, 5002447, 5002447, 5002447, 2564725, 5002447, 5002447, 5002447, 2564725, 5358683, 5756190, 3979267, 3979267, 2803099, 2312176]⟩,
⟨51440,98043592136,17358782174,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 167189661, 167189661, 128408532, 80648082, 80648082, 80648082, 153773180, 80648082, 80648082, 80648082, 153773180, 76414836, 65961638, 100208680, 100208680, 138288357, 166202740],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2285752, 2285752, 3034659, 4953627, 4953627, 4953627, 2509276, 4953627, 4953627, 4953627, 2509276, 5244218, 6102989, 3953931, 3953931, 2813221, 2302195]⟩,
⟨59598,97221551364,21035731772,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 170456466, 191861595, 147357594, 85962729, 85962729, 85962729, 176465268, 85962729, 85962729, 85962729, 170456466, 85962729, 70308459, 100506244, 100506244, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2231326, 1972681, 2616162, 4637398, 4637398, 4637398, 2158720, 4637398, 4637398, 4637398, 2231326, 4637398, 5713279, 3941347, 3941347, 2801700, 2295580]⟩,
⟨49350,96836435147,16819722953,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807108, 103807108, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 115173298, 99609848, 99609848, 144225518, 165603908],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801748, 3801748, 2346015, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2564702, 5358629, 3405396, 3979257, 3979257, 2682783, 2312172]⟩,
⟨29424,130928412753,44443257827,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 139415437, 130295331, 130295331, 147150221, 172303726],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 2231326, 2414262, 2788459, 2988826, 2988826, 2619617, 2209005]⟩,
⟨50208,96836435147,16819715630,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807108, 103807108, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 103936881, 99609848, 99609848, 142869896, 165603908],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801748, 3801748, 2346015, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2564702, 5358629, 3796259, 3979257, 3979257, 2712566, 2312172]⟩,
⟨47855,128676031010,35703831230,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671240, 202924353, 170456466, 141809641, 141809641, 141809641, 202924353, 141809641, 141809641, 141809641, 202924353, 132674664, 115985351, 120587240, 120587240, 144323489, 170369861],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1445636, 1839006, 2231326, 2735859, 2735859, 2735859, 1839006, 2735859, 2735859, 2735859, 1839006, 2936552, 3382650, 3253744, 3253744, 2680631, 2232769]⟩,
⟨75098,109854615699,31210653786,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 250671240, 199793789, 97443176, 97443176, 97443176, 202924353, 97443176, 97443176, 97443176, 202924353, 97443176, 79698256, 112390814, 115596169, 139945617, 167374808],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3403286, 3403286, 1839006, 1445636, 1876833, 4070889, 4070889, 4070889, 1839006, 4070889, 4070889, 4070889, 1839006, 4070889, 5016991, 3502186, 3393551, 2776812, 2282668]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_22_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_18_0_0 lg mn ≤ 115213012044473905 := by decide +kernel
theorem cert : Cert pk1_22_18_0_0 ![5000000000000,1490000000000,0,0] 115213012044473905 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_18_0_0 115213012044473905 ≤ 117732220618656768 := by decide +kernel
end pk1_22_18_0_0_v

namespace pk1_22_22_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116257543],
![0,0,0,0],
![1392068337528,175001264102,6423889641,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2920433381],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,330639523348,67034179317,0],
![4697311097985,0,0,0],
![39377743682600,0,0,0],
![0,1071107309102,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738258942,111985803002,30801203615,378214378]
  | some i => match i.val with
    | 1 => ![449053904558,134806506493,16226356614,402136946]
    | 3 => ![414342934615,124517187381,18554577610,437540839]
    | 4 => ![414342934615,134806506493,16226356614,437540839]
    | 5 => ![1066035410612,95199519295,16396148380,591661715]
    | 7 => ![1159060985874,96861311690,16829097141,519178600]
    | 9 => ![1046604164656,94996301093,17796694064,605592297]
    | 10 => ![1158657772651,96854076810,16823242435,519426199]
    | 12 => ![1003826429521,94549537440,17362629147,669318830]
    | 13 => ![1180055725625,97238111629,21040211884,508578680]
    | 15 => ![2133784701920,96129681140,16226356710,544659648]
    | 16 => ![3816008772700,128697717876,41499375822,308675055]
    | 17 => ![1867682638516,96129681140,16226356710,544659648]
    | 18 => ![3047683534933,141509066120,34429468688,332468804]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134783827768,16222642063,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 151954466, 151954466, 116707300, 63859711, 63859711, 63859711, 139760594, 63859711, 63859711, 63859711, 139760594, 63859711, 52230518, 99609600, 99609600, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 5193562, 5193562, 2539576, 2539576, 3362427, 6314097, 6314097, 6314097, 2780876, 6314097, 6314097, 6314097, 2780876, 6314097, 7760522, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,124496180097,18550484852,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 167573885, 167573885, 128703658, 62812913, 62812913, 62812913, 154126604, 62812913, 62812913, 62812913, 154126604, 62812913, 51374348, 99609600, 102195482, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 5462638, 5462638, 2279351, 2279351, 3026392, 6421612, 6421612, 6421612, 2503388, 6421612, 6421612, 6421612, 2503388, 6421612, 7895483, 3979267, 3869906, 2833689, 2312176]⟩,
⟨67524,134783827768,16222642063,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 151954466, 151954466, 116707300, 62812913, 62812913, 62812913, 139760594, 62812913, 62812913, 62812913, 139760594, 62812913, 51374348, 99609600, 99609600, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 5462638, 5462638, 2539576, 2539576, 3362427, 6421612, 6421612, 6421612, 2780876, 6421612, 6421612, 6421612, 2780876, 6421612, 7895483, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,95183274496,16392462725,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 91078932, 91078932, 153093554, 146945235, 117582167, 74130356, 74130356, 74130356, 140808274, 74130356, 74130356, 74130356, 140808274, 69972136, 60630824, 99798182, 99798182, 138473479, 165792242],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4369860, 4369860, 2520599, 2623032, 3337921, 5408903, 5408903, 5408903, 2757859, 5408903, 5408903, 5408903, 2757859, 5740064, 6659990, 3971292, 3971292, 2809154, 2309034]⟩,
⟨53724,96844796943,16825336977,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 155998091, 155998091, 119812971, 76208828, 76208828, 76208828, 143479731, 76208828, 76208828, 76208828, 143479731, 71299670, 62925364, 100279045, 100279045, 138750305, 166273105],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 3922404, 3922404, 2472208, 2472208, 3275433, 5258475, 5258475, 5258475, 2699168, 5258475, 5258475, 5258475, 2699168, 5634339, 6410062, 3950955, 3950955, 2803072, 2301023]⟩,
⟨51492,94980089306,17792783870,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 162489446, 162489446, 124798599, 73544354, 73544354, 73544354, 149450175, 73544354, 73544354, 73544354, 149450175, 73544354, 60151536, 100649105, 100649105, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4455852, 4455852, 2364060, 2364060, 3135778, 5455572, 5455572, 5455572, 2581299, 5455572, 5455572, 5455572, 2581299, 5455572, 6715272, 3935305, 3935305, 2810424, 2300106]⟩,
⟨54930,96837563238,16819485937,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 146945235, 155958815, 119782806, 76189641, 76189641, 76189641, 143443607, 76189641, 76189641, 76189641, 143443607, 71281719, 62915418, 100272542, 100272542, 138749105, 166266602],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3923960, 3923960, 2623032, 2472862, 3276278, 5259803, 5259803, 5259803, 2699962, 5259803, 5259803, 5259803, 2699962, 5635769, 6411084, 3951230, 3951230, 2803099, 2301131]⟩,
⟨51440,94533398227,17358782114,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 159577419, 159577419, 122562042, 72254281, 72254281, 72254281, 146771829, 72254281, 72254281, 72254281, 146771829, 72254281, 59096393, 99609600, 99609600, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4849225, 4849225, 2412575, 2412575, 3198427, 5558313, 5558313, 5558313, 2626842, 5558313, 5558313, 5558313, 2626842, 5558313, 6836973, 3979267, 3979267, 2813221, 2301557]⟩,
⟨59598,97221535673,21035731784,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102500583, 184249353, 184249353, 141511105, 77568928, 77568928, 77568928, 169463916, 77568928, 77568928, 77568928, 169463916, 77568928, 63443213, 104818115, 104818115, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 3841388, 3857003, 2064662, 2064662, 2742418, 5164350, 5164350, 5164350, 2247862, 5164350, 5164350, 5164350, 2247862, 5164350, 6356875, 3765605, 3765605, 2801700, 2295580]⟩,
⟨49350,96113285242,16222710570,0,0,0,0,[108858282, 108858282, 108858282, 108858282, 108858282, 108858282, 97234347, 97234347, 151954466, 151954466, 116707300, 74233418, 74233418, 74233418, 139760594, 74233418, 74233418, 74233418, 139760594, 69451510, 86967597, 99609600, 99609600, 141650890, 165603660],[3625067, 3625067, 3625067, 3625067, 3625067, 3625067, 4079721, 4079721, 2539576, 2539576, 3362427, 5400695, 5400695, 5400695, 2780876, 5400695, 5400695, 5400695, 2780876, 5786080, 4577607, 3979267, 3979267, 2739347, 2312176]⟩,
⟨29424,128676031489,41491710040,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 183672138, 202924353, 183837715, 146945235, 250671240, 202924353, 202924353, 157062776, 157062776, 157062776, 202924353, 157062776, 157062776, 157062776, 202924353, 146945235, 128460809, 127679549, 127679549, 146656856, 171966198],[1839006, 1839006, 1839006, 1839006, 2071637, 1839006, 2069636, 2623032, 1445636, 1839006, 1839006, 2454470, 2454470, 2454470, 1839006, 2454470, 2454470, 2454470, 1839006, 2623032, 3033195, 3055079, 3055079, 2629368, 2213084]⟩,
⟨50208,96113285242,16222703246,0,0,0,0,[108858282, 108858282, 108858282, 108858282, 108858282, 108858282, 97234347, 97234347, 151954466, 151954466, 116707300, 74233418, 74233418, 74233418, 139760594, 74233418, 74233418, 74233418, 139760594, 69451510, 80404006, 99609600, 99609600, 140859023, 165603660],[3625067, 3625067, 3625067, 3625067, 3625067, 3625067, 4079721, 4079721, 2539576, 2539576, 3362427, 5400695, 5400695, 5400695, 2780876, 5400695, 5400695, 5400695, 2780876, 5786080, 4968150, 3979267, 3979267, 2756744, 2312176]⟩,
⟨47855,141485298603,34422867777,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 230978166, 230978166, 209962556, 202924353, 170456466, 202924353, 202924353, 133891984, 133891984, 133891984, 202924353, 133891984, 133891984, 133891984, 202924353, 125267040, 109509542, 119827225, 119827225, 144370472, 170402004],[2231326, 2231326, 1839006, 2231326, 1607880, 1607880, 1781020, 1839006, 2231326, 1839006, 1839006, 2909808, 2909808, 2909808, 1839006, 2909808, 2909808, 2909808, 1839006, 3122657, 3602412, 3275033, 3275033, 2679599, 2232234]⟩,
⟨75098,111966831369,30795038194,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 146965847, 146965847, 249733275, 202924353, 191805458, 89049375, 89049375, 89049375, 202924353, 89049375, 89049375, 89049375, 170456466, 89049375, 72833011, 112390814, 115797425, 139945617, 167374808],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 2622689, 2622689, 1453363, 1839006, 1973359, 4472415, 4472415, 4472415, 1839006, 4472415, 4472415, 4472415, 2231326, 4472415, 5512223, 3502186, 3387914, 2776812, 2282668]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_22_22_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_22_4_0 lg mn ≤ 113852778817570009 := by decide +kernel
theorem cert : Cert pk1_22_22_4_0 ![5000000000000,1490000000000,0,0] 113852778817570009 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_22_4_0 113852778817570009 ≤ 116371987391752872 := by decide +kernel
end pk1_22_22_4_0_v

namespace pk1_26_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,42840709911,0,221477884],
![0,0,0,0],
![375461881579,63032321439,4492330613,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1012606631],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,254730302],
![0,0,0,0],
![78139656496,446666487611,64320209827,1744309917],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,993393405310,67609648362,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738245989,108328713556,31520787083,378214378]
  | some i => match i.val with
    | 1 => ![449053936078,133138879075,16603700116,402136946]
    | 3 => ![414342916038,122973432010,18903891314,437540839]
    | 4 => ![414342916038,133138879075,16603700116,437540839]
    | 5 => ![1066035434027,96854439413,16823242648,568778589]
    | 7 => ![1159060989081,96861310114,16829096974,519178721]
    | 9 => ![1046604164656,94996409907,17796694123,579173247]
    | 10 => ![1158657774096,96854439413,16823242648,519382202]
    | 12 => ![1003826429521,95689660704,17362629458,605105194]
    | 13 => ![1180055715947,97238104648,21040211877,509640590]
    | 15 => ![2975616090499,96854439413,16823242648,519382202]
    | 16 => ![2963983597325,129402065092,47517626717,332468804]
    | 17 => ![2662206834516,96854439413,16823242648,519382202]
    | 18 => ![2732629683458,128697717398,44032364863,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133116471247,16599924268,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 141527641, 141527641, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 64685910, 39196622, 89795764, 94869046, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2742055, 2742055, 4762885, 5855157, 5855157, 5855157, 4762885, 5855157, 5855157, 5855157, 4762885, 6229239, 10405782, 4434699, 4179753, 2734895, 2239589]⟩,
⟨67524,122952675500,18899741813,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 143800098, 143800098, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 89369676, 97423796, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2692130, 2692130, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4456230, 4071709, 2737165, 2239589]⟩,
⟨67524,133116471247,16599924268,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 141527641, 141527641, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64685910, 38340451, 89369676, 94869046, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2742055, 2742055, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6229239, 10645157, 4456230, 4179753, 2737165, 2239589]⟩,
⟨52162,96837925782,16819487615,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 143000495, 143000495, 102753973, 69859219, 69859219, 69859219, 102753973, 69859219, 69859219, 69859219, 102753973, 65359085, 47596927, 93976317, 95112885, 142866985, 170204344],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2709697, 2709697, 3846286, 5749057, 5749057, 5749057, 3846286, 5749057, 5749057, 5749057, 3846286, 6160099, 8535043, 4223454, 4169441, 2712630, 2235527]⟩,
⟨53724,96844795367,16825336810,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 143039771, 143039771, 107916561, 69878406, 69878406, 69878406, 107916561, 69878406, 69878406, 69878406, 107916561, 65377037, 49891467, 95118233, 95119387, 143143811, 170210846],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2708834, 2708834, 3657825, 5747529, 5747529, 5747529, 3657825, 5747529, 5747529, 5747529, 3657825, 6158255, 8133011, 4169215, 4169166, 2706548, 2235418]⟩,
⟨51492,94980198103,17792783929,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 149531125, 149531125, 101675601, 73049593, 73049593, 73049593, 101675601, 73049593, 73049593, 73049593, 101675601, 68343944, 47117639, 93737791, 96194067, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2579950, 2579950, 3891893, 5494975, 5494975, 5494975, 3891893, 5494975, 5494975, 5494975, 3891893, 5886656, 8625862, 4235507, 4123716, 2713900, 2228565]⟩,
⟨54930,96837925782,16819486150,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 143000495, 143000495, 107894184, 69859219, 69859219, 69859219, 107894184, 69859219, 69859219, 69859219, 107894184, 65359085, 49881522, 95112885, 95112885, 143142611, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2709697, 2709697, 3658603, 5749057, 5749057, 5749057, 3658603, 5749057, 5749057, 5749057, 3658603, 6160099, 8134734, 4169441, 4169441, 2706574, 2235527]⟩,
⟨51440,95673336284,17358782425,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 146619098, 146619098, 99301588, 71626996, 71626996, 71626996, 99301588, 71626996, 71626996, 71626996, 99301588, 67012987, 46062496, 93212681, 95711965, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2630197, 2630197, 3992294, 5608271, 5608271, 5608271, 3992294, 5608271, 5608271, 5608271, 3992294, 6007518, 8825800, 4262041, 4144105, 2716697, 2229618]⟩,
⟨59598,97221528693,21035731777,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 171291032, 171291032, 109081693, 83679842, 83679842, 83679842, 109081693, 83679842, 83679842, 83679842, 109081693, 78289423, 50409317, 95375949, 99796540, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2221242, 2221242, 3617295, 4773233, 4773233, 4773233, 3617295, 4773233, 4773233, 4773233, 3617295, 5114488, 8047603, 4158316, 3971361, 2705176, 2225282]⟩,
⟨49350,96837925782,16819499548,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 94698049, 95112885, 95112885, 148549520, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801807, 3801807, 2709697, 2709697, 3591257, 5749057, 5749057, 5749057, 2961808, 5749057, 5749057, 5749057, 2961808, 6160099, 4186985, 4169441, 4169441, 2596304, 2235527]⟩,
⟨29424,129380264287,47508983305,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 187246526, 187246526, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 94411126, 117274187, 129204174, 148514904, 174588448],[1839006, 2231326, 2231326, 1839006, 1839006, 1839006, 2028446, 2028446, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 4201483, 3346548, 3012798, 2596881, 2181398]⟩,
⟨50208,96837925782,16819492224,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 86967597, 95112885, 95112885, 147616876, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801807, 3801807, 2709697, 2709697, 3591257, 5749057, 5749057, 5749057, 2961808, 5749057, 5749057, 5749057, 2961808, 6160099, 4577607, 4169441, 4169441, 2611842, 2235527]⟩,
⟨47855,128676031010,44024204017,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 174407211, 174407211, 202924353, 202924353, 170456466, 159033928, 159033928, 159033928, 195244006, 159033928, 159033928, 159033928, 195244006, 148789412, 88704623, 114434251, 125333203, 147826440, 174117447],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2183588, 2183588, 1839006, 1839006, 2231326, 2421630, 2421630, 2421630, 1931810, 2421630, 2421630, 2421630, 1931810, 2592307, 4489835, 3431104, 3120803, 2608351, 2187089]⟩,
⟨75098,108310335995,31514504769,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 228543207, 130208216, 106663197, 106663197, 106663197, 130208216, 106663197, 106663197, 106663197, 130208216, 106663197, 59799114, 100048939, 111436986, 144339123, 171731653],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3607217, 3607217, 1839006, 1627941, 2990739, 3701423, 3701423, 3701423, 2990739, 3701423, 3701423, 3701423, 2990739, 3701423, 6755920, 3960687, 3535365, 2680287, 2215918]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_0_0 lg mn ≤ 114814792685605049 := by decide +kernel
theorem cert : Cert pk1_26_10_0_0 ![5000000000000,1490000000000,0,0] 114814792685605049 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_0_0 114814792685605049 ≤ 117334001259787912 := by decide +kernel
end pk1_26_10_0_0_v

namespace pk1_26_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80919287153,0,0,535400940],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532501491536,55776685184,0,1184906110],
![0,0,0,0],
![448500846003,60360873044,3180617686,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7528574815,0,254730302],
![0,0,0,0],
![78139656496,445128077391,62572751066,1829498634],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,993267615598,69975551220,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102369577,93758170020,27961077904,453014499]
  | some i => match i.val with
    | 1 => ![449053936078,130075052615,17296968988,402136946]
    | 3 => ![414342916038,120137187831,19545664025,437540770]
    | 4 => ![414342916038,129085018038,17520989300,437540770]
    | 5 => ![763265975467,89319865919,17296968988,654594388]
    | 7 => ![833968505570,87726149630,18198806882,565335131]
    | 9 => ![749996631530,89319865919,17296968988,654594388]
    | 10 => ![822792695960,86413396914,18526924752,574050208]
    | 12 => ![725767146609,89319865919,17296968988,655441390]
    | 13 => ![850368143758,87235338469,23154321865,554735543]
    | 15 => ![2504635993007,86589556311,18134955766,568560347]
    | 16 => ![3124028227760,119137538214,48829339584,332468804]
    | 17 => ![2081123598400,86589556311,18134955766,568560347]
    | 18 => ![1695864253276,119494642135,33950762723,332468804]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130053142488,17293080522,140361184,2767682,103142248,3829866,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 137378678, 137378678, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 89795764, 92241312, 141853527, 169960505],[6091506, 6091506, 6091506, 6091506, 6091506, 6091506, 6852295, 6852295, 2833206, 2833206, 4762885, 5998452, 5998452, 5998452, 4762885, 5998452, 5998452, 5998452, 4762885, 6424006, 10405782, 4434699, 4311125, 2734895, 2239589]⟩,
⟨67524,120116892053,19541410272,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 152464582, 152464582, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 89369676, 94738867, 141750234, 169960505],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2531078, 2531078, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4456230, 4185259, 2737165, 2239589]⟩,
⟨67524,129063268736,17517064444,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 138881573, 138881573, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63476504, 38340451, 89369676, 92490124, 141750234, 169960505],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2800188, 2800188, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6353455, 10645157, 4456230, 4298552, 2737165, 2239589]⟩,
⟨52162,89304576236,17293137000,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 137378678, 137378678, 96800668, 67112816, 67112816, 67112816, 96800668, 67112816, 67112816, 67112816, 96800668, 62789598, 44950949, 92241312, 92241312, 142547760, 169960505],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5585695, 5585695, 2833206, 2833206, 4098062, 5998452, 5998452, 5998452, 4098062, 5998452, 5998452, 5998452, 4098062, 6424006, 9051250, 4311125, 4311125, 2719643, 2239589]⟩,
⟨53724,87711118837,18194824217,0,0,0,0,[103996533, 103996533, 103996533, 103996533, 103996533, 103996533, 75834201, 75834201, 143428873, 143428873, 100724398, 70068485, 70068485, 70068485, 100724398, 70068485, 70068485, 70068485, 100724398, 65554871, 46694872, 93242955, 93242955, 142758157, 170650059],[3794184, 3794184, 3794184, 3794184, 3794184, 3794184, 5284401, 5284401, 2700285, 2700285, 3932121, 5732391, 5732391, 5732391, 3932121, 5732391, 5732391, 5732391, 3932121, 6139990, 8705972, 4260512, 4260512, 2715021, 2228987]⟩,
⟨51492,89304576236,17293139971,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 137378678, 137378678, 96064267, 67112816, 67112816, 67112816, 96064267, 67112816, 67112816, 67112816, 96064267, 62789598, 44623651, 92241312, 92241312, 142508273, 169960505],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5644342, 5644342, 2833206, 2833206, 4129205, 5998452, 5998452, 5998452, 4129205, 5998452, 5998452, 5998452, 4129205, 6424006, 9118842, 4311125, 4311125, 2720511, 2239589]⟩,
⟨54930,86398579370,18522891501,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 145630129, 145630129, 100104182, 70126667, 71143853, 71143853, 100104182, 71143853, 71143853, 71143853, 100104182, 66560966, 46419213, 93390208, 93607385, 142724900, 170627307],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5327323, 5327323, 2651924, 2651924, 3958351, 5727757, 5646748, 5646748, 3958351, 5646748, 5646748, 5646748, 3958351, 6048565, 8758206, 4253071, 4242097, 2715751, 2229262]⟩,
⟨51440,89304576236,17293132621,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 137378678, 137378678, 94719616, 67112816, 67112816, 67112816, 94719616, 67112816, 67112816, 67112816, 94719616, 62789598, 44026014, 92199192, 92241312, 142436171, 169960505],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5751763, 5751763, 2833206, 2833206, 4186073, 5998452, 5998452, 5998452, 4186073, 5998452, 5998452, 5998452, 4186073, 6424006, 9242264, 4313253, 4311125, 2722095, 2239589]⟩,
⟨59598,87220387406,23149498341,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 176674115, 176674115, 101634516, 83256363, 83256363, 83256363, 101634516, 83256363, 83256363, 83256363, 101634516, 80749782, 47099379, 93728703, 98746890, 142806958, 170683447],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5221417, 5221417, 2156196, 2156196, 3893630, 4798431, 4798431, 4798431, 3893630, 4798431, 4798431, 4798431, 3893630, 4947575, 8629322, 4235967, 4015753, 2713949, 2228583]⟩,
⟨49350,86574710151,18130999585,0,0,0,0,[103474135, 103474135, 103474135, 103474135, 103474135, 103474135, 111899475, 111899475, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 87903042, 93172037, 93172037, 147729733, 170891231],[3815830, 3815830, 3815830, 3815830, 3815830, 3815830, 3519278, 3519278, 2709696, 2709696, 3591257, 5749057, 5749057, 5749057, 2961808, 5749057, 5749057, 5749057, 2961808, 6160099, 4530339, 4264095, 4264095, 2609962, 2226073]⟩,
⟨29424,119117404823,48820483092,0,0,0,0,[170456466, 190704911, 190704911, 170456466, 170456466, 190704911, 202924353, 202924353, 202924353, 250671240, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 103180778, 121638552, 127263326, 149572922, 175312275],[2231326, 1986657, 1986657, 2231326, 2231326, 1986657, 1839006, 1839006, 1839006, 1445636, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 2231326, 2414262, 3828236, 3224296, 3066738, 2579254, 2172652]⟩,
⟨50208,86574710151,18130992261,0,0,0,0,[103474135, 103474135, 103474135, 103474135, 103474135, 103474135, 111899475, 111899475, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 77456812, 93172037, 93172037, 146469444, 170891231],[3815830, 3815830, 3815830, 3815830, 3815830, 3815830, 3519278, 3519278, 2709696, 2709696, 3591257, 5749057, 5749057, 5749057, 2961808, 5749057, 5749057, 5749057, 2961808, 6160099, 5172109, 4264095, 4264095, 2633485, 2226073]⟩,
⟨47855,119474450734,33944239575,0,0,0,0,[170456466, 170456466, 191508574, 191508574, 191508574, 191508574, 123666349, 123666349, 202924353, 202924353, 148556546, 121693674, 121693674, 121693674, 148556546, 121693674, 121693674, 121693674, 148556546, 113854511, 67954129, 104107419, 110738158, 145322988, 172404749],[2231326, 2231326, 1976946, 1976946, 1976946, 1976946, 3167494, 3167494, 1839006, 1839006, 2596187, 3222752, 3222752, 3222752, 2596187, 3222752, 3222752, 3222752, 2596187, 3451271, 5922054, 3790327, 3559674, 2658672, 2207784]⟩,
⟨66114,93742159360,27955421021,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 86607944, 86607944, 202924353, 202924353, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 51483320, 95910445, 104085603, 143335861, 171045287],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4599007, 4599007, 1839006, 1839006, 3533238, 4356851, 4356851, 4356851, 3533238, 4356851, 4356851, 4356851, 3533238, 4356851, 7878305, 4135711, 3791086, 2702329, 2224211]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_2_0 lg mn ≤ 105939218458381738 := by decide +kernel
theorem cert : Cert pk1_26_10_2_0 ![5000000000000,1490000000000,0,0] 105939218458381738 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_2_0 105939218458381738 ≤ 108357848988649247 := by decide +kernel
end pk1_26_10_2_0_v

namespace pk1_26_10_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,42467041566,0,390316212],
![0,0,0,0],
![0,36387872933,3180515720,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962823508],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272075547],
![0,0,0,0],
![360531163741,469993309960,65254153702,1623902766],
![5784887057209,0,0,0],
![40388070807897,0,0,0],
![0,993054116965,68066165552,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738245989,108328713556,31520787244,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,133486447303,16525053737,402136946]
    | 3 => ![414342940797,123295182729,18831087013,437540925]
    | 4 => ![414342940797,133486447303,16525053737,437540925]
    | 5 => ![1066035406800,96853624323,16823326280,571110273]
    | 7 => ![1159061011271,96861310114,16829097212,519178491]
    | 9 => ![1046604164656,95427390461,17796694149,581957793]
    | 10 => ![1158657774096,96854294022,16823242491,519403581]
    | 12 => ![1003826273535,96063370464,17362629166,617782160]
    | 13 => ![1180055715947,97238104648,21040211979,509369085]
    | 15 => ![2755277208850,96853624323,16823326280,519395478]
    | 16 => ![3246485137216,145187668627,48829436515,332468804]
    | 17 => ![3068686453247,96853624323,16823326280,519395478]
    | 18 => ![2755277239796,130910250378,43451060678,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133463983015,16521290664,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64582637, 64582637, 64582637, 63016956, 64582637, 64582637, 64582637, 63016956, 60422404, 36900977, 89375579, 94362006, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 3564195, 3564195, 6400655, 6239846, 6239846, 6239846, 6400655, 6239846, 6239846, 6239846, 6400655, 6684029, 11067780, 4455931, 4203966, 2734895, 2239589]⟩,
⟨67524,123274373952,18826949338,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 88949492, 96923245, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6206950, 6206950, 6206950, 6606957, 6206950, 6206950, 6206950, 6606957, 6497989, 11334972, 4477462, 4092878, 2737165, 2239589]⟩,
⟨67524,133463983015,16521290664,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64582637, 64582637, 64582637, 61090620, 64582637, 64582637, 64582637, 61090620, 60422404, 36044806, 88949492, 94362006, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6239846, 6239846, 6239846, 6606957, 6239846, 6239846, 6239846, 6606957, 6684029, 11334972, 4477462, 4203966, 2737165, 2239589]⟩,
⟨52162,96837110824,16819571232,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 93556132, 94693288, 142866985, 170291787],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2903031, 2903031, 4878114, 6139443, 6139443, 6139443, 4878114, 6139443, 6139443, 6139443, 4878114, 6578541, 8978901, 4244687, 4187226, 2712630, 2234070]⟩,
⟨53724,96844795367,16825337048,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134239150, 134239150, 87079766, 65579103, 65579103, 65568007, 87079766, 65579103, 65579103, 65579103, 87079766, 61354680, 47595822, 94698049, 94699698, 143143811, 170298196],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2902181, 2902181, 4571939, 6137726, 6137726, 6138734, 4571939, 6137726, 6137726, 6137726, 4571939, 6576500, 8535252, 4186985, 4186915, 2706548, 2233963]⟩,
⟨51492,95411108646,17792783955,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140730505, 140730505, 80838806, 68750290, 68750290, 68750290, 80838806, 68750290, 68750290, 68750290, 80838806, 64321588, 44821994, 93317607, 95774377, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2759568, 2759568, 4942278, 5849756, 5849756, 5849756, 4942278, 5849756, 5849756, 5849756, 4942278, 6266658, 9077882, 4256739, 4141465, 2713900, 2228565]⟩,
⟨54930,96837780415,16819485993,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134199874, 134199874, 87057389, 65559916, 65559916, 65559916, 87057389, 65559916, 65559916, 65559916, 87057389, 61336729, 47585877, 94693099, 94693195, 143142611, 170291694],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2903044, 2903044, 4573070, 6139472, 6139472, 6139472, 4573070, 6139472, 6139472, 6139472, 4573070, 6578570, 8537136, 4187235, 4187230, 2706574, 2234071]⟩,
⟨51440,96046985338,17358782133,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67327693, 67327693, 67327693, 78464793, 67327693, 67327693, 67327693, 78464793, 62990630, 43766851, 92529863, 95292275, 142681863, 170456466],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2825654, 2825654, 5102352, 5978940, 5978940, 5978940, 5102352, 5978940, 5978940, 5978940, 5102352, 6403359, 9298719, 4296544, 4161854, 2716697, 2231326]⟩,
⟨59598,97221528693,21035731879,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79380539, 79380539, 79380539, 88244898, 79380539, 79380539, 79380539, 88244898, 74267066, 48113672, 94955765, 99376851, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2490692, 2490692, 4513065, 5038978, 5038978, 5038978, 4513065, 5038978, 5038978, 5038978, 4513065, 5398015, 8440916, 4176086, 3989111, 2705176, 2225282]⟩,
⟨49350,96837110824,16819583165,0,0,0,0,[112860139, 112860139, 112860139, 112860139, 112860139, 112860139, 103806223, 103806223, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 86967597, 94693288, 94693288, 147893835, 170291787],[3485860, 3485860, 3485860, 3485860, 3485860, 3485860, 3801785, 3801785, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 4577607, 4187226, 4187226, 2607228, 2234070]⟩,
⟨29424,145163303543,48820580007,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 99083576, 120321792, 130241470, 149355572, 175163579],[1839006, 2231326, 1839006, 2231326, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 2231326, 2414262, 4001514, 3261180, 2990009, 2582875, 2174449]⟩,
⟨50208,96837110824,16819575842,0,0,0,0,[112860139, 112860139, 112860139, 112860139, 112860139, 112860139, 103806223, 103806223, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 94693288, 94693288, 148826479, 170291787],[3485860, 3485860, 3485860, 3485860, 3485860, 3485860, 3801785, 3801785, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 4186985, 4187226, 4187226, 2591690, 2234070]⟩,
⟨47855,130888204577,43442994262,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 175664072, 175664072, 202924353, 202924353, 175664072, 152829469, 152829469, 152829469, 175664072, 152829469, 152829469, 152829469, 175664072, 142984624, 86967597, 114292072, 124267877, 147893835, 174163554],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2168401, 2168401, 1839006, 1839006, 2168401, 2524998, 2524998, 2524998, 2168401, 2524998, 2524998, 2524998, 2168401, 2710045, 4577607, 3436050, 3150645, 2607228, 2186532]⟩,
⟨75098,108310335995,31514504930,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 191970185, 191970185, 109371421, 113729396, 113729396, 113729396, 109371421, 113729396, 113729396, 113729396, 109371421, 106403267, 57503469, 99628755, 111017297, 144339123, 171731653],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3607217, 3607217, 1971369, 1971369, 3607217, 3455623, 3455623, 3455623, 3607217, 3455623, 3455623, 3455623, 3607217, 3710465, 7032357, 3978457, 3549964, 2680287, 2215918]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_8_0 lg mn ≤ 113512376891897185 := by decide +kernel
theorem cert : Cert pk1_26_10_8_0 ![5000000000000,1490000000000,0,0] 113512376891897185 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_8_0 113512376891897185 ≤ 116031585466080048 := by decide +kernel
end pk1_26_10_8_0_v

namespace pk1_26_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,42992153841,0,221477884],
![0,0,0,0],
![787420532709,84023988312,5987939465,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,893491397],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264530,0,237566246],
![0,0,0,0],
![0,367651699542,64977980481,1789510781],
![4280771940887,0,0,0],
![39988885977660,0,0,0],
![0,1071223985474,61627248005,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738258942,108328713556,31520787083,378214378]
  | some i => match i.val with
    | 1 => ![449053911388,133552984308,16509998079,402136946]
    | 3 => ![414342921272,123356777337,18817149797,437540839]
    | 4 => ![414342921272,133552984308,16509998079,437540839]
    | 5 => ![1066035406800,96852959867,16823466074,571197792]
    | 7 => ![1159060991170,96861310114,16829096913,519178675]
    | 9 => ![1046604164656,94996675656,17796694158,626250216]
    | 10 => ![1158657780891,96854119569,16823242728,519434173]
    | 12 => ![1003826429521,95538221297,17362629208,605984946]
    | 13 => ![1180055738880,97238128171,21040211869,509640590]
    | 15 => ![2641796952095,96852959867,16823466074,519416423]
    | 16 => ![3327569744976,129526771420,46022022356,332468804]
    | 17 => ![2641796952095,96852959867,16823466074,519416423]
    | 18 => ![2863101223691,128697717398,40683505012,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133530509210,16506237452,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 150932666, 150932666, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68984512, 47430497, 91141026, 97156680, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2556600, 2556600, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5828487, 8566579, 4366723, 4083005, 2831419, 2312176]⟩,
⟨67524,123335958554,18813014387,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166410739, 166410739, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 90631074, 99719161, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2298729, 2298729, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4392491, 3974634, 2833689, 2312176]⟩,
⟨67524,133530509210,16506237452,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 150932666, 150932666, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68984512, 46574327, 90631074, 97156680, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2556600, 2556600, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5828487, 8728814, 4392491, 4083005, 2833689, 2312176]⟩,
⟨52162,96836446476,16819711004,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 96144418, 97504839, 138473479, 165951819],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 3112876, 5358629, 5358629, 5358629, 3112876, 5742170, 7247639, 4125816, 4068281, 2809154, 2306375]⟩,
⟨53724,96844795367,16825336749,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153073417, 153073417, 117566656, 74780074, 74780074, 74780074, 130778797, 74780074, 74780074, 74780074, 130778797, 69962953, 58125343, 97511093, 97511093, 138750305, 165958073],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2520934, 2520934, 3338355, 5357351, 5357351, 5357351, 2978204, 5357351, 5357351, 5357351, 2978204, 5740795, 6952318, 4068017, 4068017, 2803072, 2306271]⟩,
⟨51492,94980463808,17792783964,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159564771, 159564771, 122552284, 77951261, 77951261, 77951261, 124537837, 77951261, 77951261, 77951261, 124537837, 72929860, 55351515, 94698049, 94698049, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2412786, 2412786, 3198701, 5137891, 5137891, 5137891, 3143083, 5137891, 5137891, 5137891, 3143083, 5504510, 7309326, 4186985, 4186985, 2810424, 2300106]⟩,
⟨54930,96837605990,16819486230,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153034141, 153034141, 117536490, 74760887, 74760887, 74760887, 130756420, 74760887, 74760887, 74760887, 130756420, 69945002, 58115398, 97504591, 97504591, 138749105, 165951571],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2521589, 2521589, 3339200, 5358687, 5358687, 5358687, 2978696, 5358687, 5358687, 5358687, 2978696, 5742225, 6953598, 4068292, 4068292, 2803099, 2306379]⟩,
⟨51440,95521921479,17358782175,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156652744, 156652744, 120315727, 76528664, 76528664, 76528664, 122163824, 76528664, 76528664, 76528664, 122163824, 71598903, 54296372, 95230480, 95959028, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2461301, 2461301, 3261350, 5236341, 5236341, 5236341, 3209582, 5236341, 5236341, 5236341, 3209582, 5610508, 7459884, 4164468, 4133656, 2813221, 2301557]⟩,
⟨59598,97221552213,21035731769,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181324678, 181324678, 131943929, 88581510, 88581510, 88581510, 131943929, 88581510, 88581510, 88581510, 131943929, 82875339, 58643193, 97819535, 99914262, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2100002, 2100002, 2952606, 4496056, 4496056, 4496056, 2952606, 4496056, 4496056, 4496056, 2952606, 4821102, 6889245, 4054972, 3966383, 2801700, 2295580]⟩,
⟨49350,96836446476,16819722937,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 97504839, 97504839, 143162634, 165951819],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801749, 3801749, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4186985, 4068281, 4068281, 2706135, 2306375]⟩,
⟨29424,129504950357,46013621896,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 207424264, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 111613107, 129369487, 129369487, 145203358, 170971810],[1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 1839006, 1801932, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 2231326, 2414262, 3529239, 3009166, 3009166, 2661300, 2225099]⟩,
⟨50208,96836446476,16819715614,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 97504839, 97504839, 143162634, 165951819],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801749, 3801749, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4186985, 4068281, 4068281, 2706135, 2306375]⟩,
⟨47855,128676031010,40675888169,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 181647918, 181647918, 202924353, 202924353, 202924353, 152960101, 152960101, 152960101, 202924353, 152960101, 152960101, 152960101, 202924353, 143106843, 100156670, 122545801, 124005435, 143821192, 170026222],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2096096, 2096096, 1839006, 1839006, 1839006, 2522822, 2522822, 2522822, 1839006, 2522822, 2522822, 2522822, 1839006, 2707360, 3956131, 3198882, 3157996, 2691666, 2238494]⟩,
⟨75098,108310335995,31514504769,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 68032990, 103412288, 113828692, 139945617, 167374808],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3607217, 3607217, 1839006, 1839006, 2520984, 3797796, 3797796, 3797796, 2520984, 3797796, 3797796, 3797796, 2520984, 3797796, 5914893, 3818445, 3452169, 2776812, 2282668]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_0_0 lg mn ≤ 114383657674013273 := by decide +kernel
theorem cert : Cert pk1_26_18_0_0 ![5000000000000,1490000000000,0,0] 114383657674013273 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_0_0 114383657674013273 ≤ 116902866248196136 := by decide +kernel
end pk1_26_18_0_0_v

namespace pk1_26_18_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,42992843005,0,221477884],
![0,0,0,0],
![787420532709,84024540766,5987712891,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,893456469],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264529,0,237566246],
![0,0,0,0],
![0,318188611803,55490673202,2247905058],
![3049016345776,0,0,0],
![39520873415654,0,0,0],
![0,1145438298342,66597903521,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738259200,108328713556,31520787118,378214378]
  | some i => match i.val with
    | 1 => ![449053911388,133552984308,16509998306,402136946]
    | 3 => ![414342921272,123356777337,18817150023,437540839]
    | 4 => ![414342921272,133552984308,16509998306,437540839]
    | 5 => ![1066035406800,96851902079,16823692774,568778589]
    | 7 => ![1159060991170,96861310114,16829097086,519178367]
    | 9 => ![1046604164656,94996273389,17796694429,579173247]
    | 10 => ![1158657780891,96854208497,16823242594,519487050]
    | 12 => ![1003826429521,95537521969,17362629376,605105194]
    | 13 => ![1180055722742,97238104648,21040211872,509640590]
    | 15 => ![2641796952095,96851902079,16823692774,519451351]
    | 16 => ![3327569744976,128697717398,46022249004,332468804]
    | 17 => ![2062285776479,96851902079,16823692774,519451351]
    | 18 => ![2863095174902,128697717398,40683661512,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133530509210,16506237678,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 150931146, 150931146, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68983817, 47430497, 86619186, 86619191, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2556625, 2556625, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5828550, 8566579, 4598338, 4598338, 2942546, 2395757]⟩,
⟨67524,123335958554,18813014613,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166409219, 166409219, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 86562480, 89181672, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2298755, 2298755, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4601712, 4465729, 2944815, 2395757]⟩,
⟨67524,133530509210,16506237678,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 150931146, 150931146, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68983817, 46574327, 86562480, 86619191, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2556625, 2556625, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5828550, 8728814, 4601712, 4598338, 2944815, 2395757]⟩,
⟨52162,96835388860,16819937667,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 86967597, 86967601, 133415305, 160935316],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 3112876, 5358629, 5358629, 5358629, 3112876, 5742170, 7247639, 4577607, 4577607, 2920281, 2389952]⟩,
⟨53724,96844795367,16825336922,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153071897, 153071897, 117565489, 74779332, 74779332, 74779332, 130778797, 74779332, 74779332, 74779332, 130778797, 69962258, 58125343, 86973599, 86973604, 133692131, 160941318],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2520959, 2520959, 3338388, 5357403, 5357403, 5357403, 2978204, 5357403, 5357403, 5357403, 2978204, 5740851, 6952318, 4577304, 4577304, 2914199, 2389852]⟩,
⟨51492,94980061606,17792784235,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159563251, 159563251, 122551117, 77950518, 77950518, 77950518, 124537837, 77950518, 77950518, 77950518, 124537837, 72929166, 55351515, 86967597, 88048284, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2412811, 2412811, 3198733, 5137942, 5137942, 5137942, 3143083, 5137942, 5137942, 5137942, 3143083, 5504566, 7309326, 4577607, 4523000, 2921551, 2383687]⟩,
⟨54930,96837694904,16819486096,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153032621, 153032621, 117535323, 74760144, 74760144, 74760144, 130756420, 74760144, 74760144, 74760144, 130756420, 69944307, 58115398, 86967097, 86967101, 133690931, 160934816],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2521614, 2521614, 3339233, 5358746, 5358746, 5358746, 2978696, 5358746, 5358746, 5358746, 2978696, 5742280, 6953598, 4577637, 4577637, 2914225, 2389960]⟩,
⟨51440,95521222264,17358782343,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156651224, 156651224, 120314560, 76527921, 76527921, 76527921, 122163824, 76527921, 76527921, 76527921, 122163824, 71598208, 54296372, 87566177, 87566181, 133230183, 161224265],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2461327, 2461327, 3261382, 5236392, 5236392, 5236392, 3209582, 5236392, 5236392, 5236392, 3209582, 5610563, 7459884, 4547361, 4547361, 2924348, 2385138]⟩,
⟨59598,97221528693,21035731772,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181323158, 181323158, 131943929, 88580767, 88580767, 88580767, 131943929, 88580767, 88580767, 88580767, 131943929, 82874644, 58643193, 91650752, 91650757, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2100020, 2100020, 2952606, 4496093, 4496093, 4496093, 2952606, 4496093, 4496093, 4496093, 2952606, 4821143, 6889245, 4340966, 4340966, 2912826, 2379161]⟩,
⟨49350,96835388860,16819949600,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 103808484, 103808484, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 86967597, 86967601, 138104460, 160935316],[3486240, 3486240, 3486240, 3486240, 3486240, 3486240, 3801689, 3801689, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4186985, 4577607, 4577607, 2817261, 2389952]⟩,
⟨29424,128676031010,46013848507,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476141, 111613107, 119397517, 119397521, 140145184, 165955055],[1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2414262, 3529239, 3287070, 3287070, 2772427, 2306321]⟩,
⟨50208,96835388860,16819942276,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 103808484, 103808484, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 80404006, 86967597, 86967601, 136379949, 160935316],[3486240, 3486240, 3486240, 3486240, 3486240, 3486240, 3801689, 3801689, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4968150, 4577607, 4577607, 2855148, 2389952]⟩,
⟨47855,128676031010,40676044643,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 181647580, 202924353, 202924353, 202924353, 152959871, 152959871, 152959871, 170456466, 152959871, 152959871, 152959871, 170456466, 143106628, 100156520, 113468115, 113468120, 138763000, 165009455],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2096100, 1839006, 1839006, 1839006, 2522826, 2522826, 2522826, 2231326, 2522826, 2522826, 2522826, 2231326, 2707365, 3956137, 3464712, 3464712, 2802793, 2322075]⟩,
⟨75098,108310335995,31514504804,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 170456466, 202924353, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 68032990, 101815467, 103291203, 134887443, 162358053],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3607217, 3607217, 2231326, 1839006, 2520984, 3797796, 3797796, 3797796, 2520984, 3797796, 3797796, 3797796, 2520984, 3797796, 5914893, 3885978, 3823566, 2887938, 2366249]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_16_0 lg mn ≤ 112499980589222403 := by decide +kernel
theorem cert : Cert pk1_26_18_16_0 ![5000000000000,1490000000000,0,0] 112499980589222403 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_16_0 112499980589222403 ≤ 115019189163405266 := by decide +kernel
end pk1_26_18_16_0_v

namespace pk1_26_18_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111396957248,0,0,477238333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![502023821442,57460320576,0,1060863225],
![0,0,0,0],
![860459497133,80765561621,4422200265,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8976538996,0,239366208],
![0,0,0,0],
![0,315400644807,56234404796,2203026733],
![3049016345776,0,0,0],
![39520873415654,0,0,0],
![0,1145629930618,66648959282,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102330423,95751280805,27567137744,453014303]
  | some i => match i.val with
    | 1 => ![449053907923,130146847497,17280723605,402136946]
    | 3 => ![414342921272,120203649761,19530625217,437540859]
    | 4 => ![414342921272,129179975426,17499502693,437540859]
    | 5 => ![763266067198,89397336748,17280723605,672026836]
    | 7 => ![822603342292,86415411608,18484939681,574199180]
    | 9 => ![749996704535,89281248001,17301929750,670102017]
    | 10 => ![822792568749,86413714257,18526924655,574050621]
    | 12 => ![725767272399,89397336748,17280723605,672026836]
    | 13 => ![850368108176,87235381205,23154321652,554735543]
    | 15 => ![2547210179005,86276947422,18199769625,588603138]
    | 16 => ![3306889458179,124567304574,49246754437,332468804]
    | 17 => ![2120758587730,86276947422,18199769625,588603138]
    | 18 => ![1765087658282,116691617744,31525561691,305923270]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130124925707,17276837778,140361184,2767682,103142248,3829866,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 145599142, 145599142, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 86562480, 86562485, 132401847, 160586905],[5746710, 5746710, 5746710, 5746710, 5746710, 5746710, 6852295, 6852295, 2652605, 2652605, 3699587, 5647955, 5647955, 5647955, 3699587, 5647955, 5647955, 5647955, 3699587, 6049852, 8566579, 4601712, 4601712, 2942546, 2395757]⟩,
⟨67524,120183343186,19526373907,129511539,3006045,95169554,4167044,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 160693142, 160693142, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 86562480, 89061380, 132298554, 160586905],[6139443, 6139443, 6139443, 6139443, 6139443, 6139443, 7092366, 7092366, 2393987, 2393987, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4601712, 4471808, 2944815, 2395757]⟩,
⟨67524,129158210699,17495581327,129511539,3006045,95169554,4167044,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 147066876, 147066876, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67217625, 46574327, 86562480, 86805476, 132298554, 160586905],[6139443, 6139443, 6139443, 6139443, 6139443, 6139443, 7092366, 7092366, 2621005, 2621005, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5988935, 8728814, 4601712, 4587254, 2944815, 2395757]⟩,
⟨52162,89382034481,17276894256,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 145599142, 145599142, 111826093, 71128700, 71128700, 71128700, 117971501, 71128700, 71128700, 71128700, 117971501, 66546790, 52433072, 86562480, 86562485, 133005385, 160586905],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5720398, 5720398, 2652605, 2652605, 3521830, 5647955, 5647955, 5647955, 3327015, 5647955, 5647955, 5647955, 3327015, 6049852, 7728593, 4601712, 4601712, 2929286, 2395757]⟩,
⟨53724,86400593737,18480910536,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73512075, 73512075, 153677912, 153677912, 118030922, 75075378, 75075378, 75075378, 121264507, 75075378, 75075378, 75075378, 121264507, 70239234, 53896666, 87899965, 87899970, 133181961, 161191274],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5458143, 5458143, 2510863, 2510863, 3325350, 5336915, 5336915, 5336915, 3234773, 5336915, 5336915, 5336915, 3234773, 5718792, 7516963, 4530495, 4530494, 2925407, 2385688]⟩,
⟨51492,89265964591,17298099928,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 145741409, 145741409, 111935360, 71198201, 71198201, 71198201, 117235101, 71198201, 71198201, 71198201, 117235101, 66611813, 52105775, 86586033, 86586038, 132965898, 160610458],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5783251, 5783251, 2649480, 2649480, 3518029, 5642420, 5642420, 5642420, 3347642, 5642420, 5642420, 5642420, 3347642, 6043948, 7780186, 4600311, 4600311, 2930154, 2395364]⟩,
⟨54930,86398896662,18522891404,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 153959579, 153959579, 118247254, 75212979, 75212979, 75212979, 121275016, 75212979, 75212979, 75212979, 121275016, 70367971, 53901336, 87903237, 87946601, 133182524, 161191659],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5457306, 5457306, 2506170, 2506170, 3319291, 5327392, 5327392, 5327392, 3234479, 5327392, 5327392, 5327392, 3234479, 5708540, 7516296, 4530329, 4528138, 2925395, 2385681]⟩,
⟨51440,89382034481,17276889877,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 145599142, 145599142, 111826093, 71128700, 71128700, 71128700, 115890450, 71128700, 71128700, 71128700, 115890450, 66546790, 51508137, 86562480, 86562485, 132893796, 160586905],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5905356, 5905356, 2652605, 2652605, 3521830, 5647955, 5647955, 5647955, 3385308, 5647955, 5647955, 5647955, 3385308, 6049852, 7874393, 4601712, 4601712, 2931738, 2395757]⟩,
⟨59598,87220430135,23149498128,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 185003566, 185003566, 122805350, 83357324, 83357324, 83357324, 122805350, 83357324, 83357324, 83357324, 122805350, 83357324, 54581502, 89831009, 93086106, 133264583, 161247799],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5338469, 5338469, 2055549, 2055549, 3191612, 4792423, 4792423, 4792423, 3191612, 4792423, 4792423, 4792423, 3191612, 4792423, 7419166, 4432918, 4268437, 2923592, 2384746]⟩,
⟨49350,86262152044,18195802915,0,0,0,0,[101928137, 101928137, 101928137, 101928137, 101928137, 101928137, 112299401, 112299401, 151764779, 151764779, 116561557, 74140765, 74140765, 74140765, 139586063, 74140765, 74140765, 74140765, 139586063, 69364827, 96435284, 87583236, 87583240, 138314050, 161607661],[3881212, 3881212, 3881212, 3881212, 3881212, 3881212, 3505366, 3505366, 2542737, 2542737, 3366509, 5408074, 5408074, 5408074, 2784711, 5408074, 5408074, 5408074, 2784711, 5793951, 4113515, 4546499, 4546499, 2812657, 2378751]⟩,
⟨29424,124546289149,49237830138,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 175893620, 175893620, 175893620, 202924353, 175893620, 175893620, 170456466, 170456466, 164563050, 115173298, 122066147, 122066152, 140574705, 166248905],[1839006, 1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2165627, 2165627, 2165627, 1839006, 2165627, 2165627, 2231326, 2231326, 2329513, 3405396, 3212318, 3212318, 2762991, 2301426]⟩,
⟨50208,86262152044,18195795592,0,0,0,0,[101928137, 101928137, 101928137, 101928137, 101928137, 101928137, 112299401, 112299401, 151764779, 151764779, 116561557, 74140765, 74140765, 74140765, 139586063, 74140765, 74140765, 74140765, 139586063, 69364827, 85916564, 87583236, 87583240, 137045014, 161607661],[3881212, 3881212, 3881212, 3881212, 3881212, 3881212, 3505366, 3505366, 2542737, 2542737, 3366509, 5408074, 5408074, 5408074, 2784711, 5408074, 5408074, 5408074, 2784711, 5793951, 4640145, 4546499, 4546499, 2840537, 2378751]⟩,
⟨47855,116671881678,31519432503,0,0,0,0,[185200509, 185200509, 185200509, 185200509, 185200509, 185200509, 125816591, 125816591, 202924353, 202924353, 173569023, 117814488, 117814488, 117814488, 173569023, 117814488, 117814488, 117814488, 173569023, 110225211, 77143691, 102383775, 102383779, 135986608, 163110029],[2053169, 2053169, 2053169, 2053169, 2053169, 2053169, 3107263, 3107263, 1839006, 1839006, 2193716, 3331413, 3331413, 3331413, 2193716, 3331413, 3331413, 3331413, 2193716, 3577517, 5193778, 3861943, 3861943, 2863790, 2353721]⟩,
⟨66114,95734946376,27561544855,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 170456466, 202924353, 132668975, 90052516, 90052516, 90052516, 132668975, 90052516, 90052516, 90052516, 132668975, 90052516, 58965443, 95370183, 97987282, 133793485, 161609639],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4699648, 4699648, 2231326, 1839006, 2936677, 4421725, 4421725, 4421725, 2936677, 4421725, 4421725, 4421725, 2936677, 4421725, 6852077, 4158559, 4047878, 2911972, 2378718]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_18_0 lg mn ≤ 103615242620718837 := by decide +kernel
theorem cert : Cert pk1_26_18_18_0 ![5000000000000,1490000000000,0,0] 103615242620718837 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_18_0 103615242620718837 ≤ 106033873150986346 := by decide +kernel
end pk1_26_18_18_0_v

namespace pk1_26_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111396957248,0,0,477238333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![502023821442,57460320576,0,1061545673],
![0,0,0,0],
![860459497133,80720305269,4422200265,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8987985847,0,238696641],
![0,0,0,0],
![0,364800772443,62500850335,1888922173],
![4280771940887,0,0,0],
![39988885977660,0,0,0],
![0,1071511145738,64899392080,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102330423,93758170020,27961078029,453014310]
  | some i => match i.val with
    | 1 => ![449053904320,130146847497,17280723278,402136946]
    | 3 => ![414342921272,120203649761,19530625520,437540859]
    | 4 => ![414342921272,129179975426,17499503031,437540859]
    | 5 => ![763266067198,89397247820,17280723278,672013955]
    | 7 => ![822603342292,86548317170,18455900254,574198972]
    | 9 => ![749996704535,89397247820,17280723278,672013955]
    | 10 => ![822792568749,86413625329,18526924699,574050413]
    | 12 => ![725767272399,89397247820,17280723278,672013955]
    | 13 => ![850368108176,87235345941,23154321522,554735543]
    | 15 => ![2476778833087,86121518612,18259747396,583145845]
    | 16 => ![3162551625968,124567304574,47587761556,274012940]
    | 17 => ![2085976582382,86121518612,18259747396,583145845]
    | 18 => ![1782536556126,111877455389,31726116699,332468804]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130124925707,17276837451,140361184,2767682,103142248,3829866,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 58963554, 58963554, 145599142, 145599142, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 91141026, 93522412, 137460021, 165603660],[5749057, 5749057, 5749057, 5749057, 5749057, 5749057, 6852295, 6852295, 2652605, 2652605, 3699587, 5647955, 5647955, 5647955, 3699587, 5647955, 5647955, 5647955, 3699587, 6049852, 8566579, 4366723, 4246390, 2831419, 2312176]⟩,
⟨67524,120183343186,19526374210,129511539,3006045,95169554,4167044,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 160693142, 160693142, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 90631074, 96021308, 137356728, 165603660],[6139443, 6139443, 6139443, 6139443, 6139443, 6139443, 7092366, 7092366, 2393987, 2393987, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4392491, 4131022, 2833689, 2312176]⟩,
⟨67524,129158210699,17495581664,129511539,3006045,95169554,4167044,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 147066876, 147066876, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67217625, 46574327, 90631074, 93765404, 137356728, 165603660],[6139443, 6139443, 6139443, 6139443, 6139443, 6139443, 7092366, 7092366, 2621005, 2621005, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5988935, 8728814, 4392491, 4234112, 2833689, 2312176]⟩,
⟨52162,89381945567,17276893929,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 145599142, 145599142, 111826093, 71128700, 71128700, 71128700, 117971501, 71128700, 71128700, 71128700, 117971501, 66546790, 52433072, 93522412, 93522412, 138063559, 165603660],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5720398, 5720398, 2652605, 2652605, 3521830, 5647955, 5647955, 5647955, 3327015, 5647955, 5647955, 5647955, 3327015, 6049852, 7728593, 4246390, 4246390, 2818160, 2312176]⟩,
⟨53724,86533477709,18451875825,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73512075, 73512075, 153483095, 153483095, 117881294, 74980205, 74980205, 74980205, 121264507, 74980205, 74980205, 74980205, 121264507, 70150191, 53896666, 94827644, 94827644, 138240135, 166208029],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5458143, 5458143, 2514109, 2514109, 3329542, 5343501, 5343501, 5343501, 3234773, 5343501, 5343501, 5343501, 3234773, 5725884, 7516963, 4181504, 4181504, 2814280, 2302107]⟩,
⟨51492,89381945567,17276896900,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 145599142, 145599142, 111826093, 71128700, 71128700, 71128700, 117235101, 71128700, 71128700, 71128700, 117235101, 66546790, 52105775, 93522412, 93522412, 138024072, 165603660],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5783251, 5783251, 2652605, 2652605, 3521830, 5647955, 5647955, 5647955, 3347642, 5647955, 5647955, 5647955, 3347642, 6049852, 7780186, 4246390, 4246390, 2819027, 2312176]⟩,
⟨54930,86398807748,18522891448,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 153959579, 153959579, 118247254, 75212979, 75212979, 75212979, 121275016, 75212979, 75212979, 75212979, 121275016, 70367971, 53901336, 94831553, 94906529, 138240698, 166208414],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5457306, 5457306, 2506170, 2506170, 3319291, 5327392, 5327392, 5327392, 3234479, 5327392, 5327392, 5327392, 3234479, 5708540, 7516296, 4181339, 4178168, 2814268, 2302100]⟩,
⟨51440,89381945567,17276889550,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 145599142, 145599142, 111826093, 71128700, 71128700, 71128700, 115890450, 71128700, 71128700, 71128700, 115890450, 66546790, 51508137, 93522412, 93522412, 137951970, 165603660],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5905356, 5905356, 2652605, 2652605, 3521830, 5647955, 5647955, 5647955, 3385308, 5647955, 5647955, 5647955, 3385308, 6049852, 7874393, 4246390, 4246390, 2820611, 2312176]⟩,
⟨59598,87220394877,23149497998,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 185003566, 185003566, 122805350, 83357324, 83357324, 83357324, 122805350, 83357324, 83357324, 83357324, 122805350, 83357324, 54581502, 95400309, 97316476, 138322757, 166264554],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5338469, 5338469, 2055549, 2055549, 3191612, 4792423, 4792423, 4792423, 3191612, 4792423, 4792423, 4792423, 3191612, 4792423, 7419166, 4157285, 4076247, 2812465, 2301165]⟩,
⟨49350,86106748482,18255770943,0,0,0,0,[101159495, 101159495, 101159495, 101159495, 101159495, 101159495, 112669489, 112669489, 152167157, 152167157, 116870600, 74337337, 74337337, 74337337, 139956150, 74337337, 74337337, 74337337, 139956150, 69548735, 94698049, 94609783, 94609783, 143162634, 166691031],[3913720, 3913720, 3913720, 3913720, 3913720, 3913720, 3492492, 3492492, 2536033, 2536033, 3357853, 5392419, 5392419, 5392419, 2776580, 5392419, 5392419, 5392419, 2776580, 5777251, 4186985, 4191445, 4191445, 2706135, 2294060]⟩,
⟨29424,124546289149,47579106751,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 203370862, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 111613107, 127183488, 127183488, 145203358, 170971810],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1835327, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3529239, 3068974, 3068974, 2661300, 2225099]⟩,
⟨50208,86106748482,18255763620,0,0,0,0,[101159495, 101159495, 101159495, 101159495, 101159495, 101159495, 112669489, 112669489, 152167157, 152167157, 116870600, 74337337, 74337337, 74337337, 139956150, 74337337, 74337337, 74337337, 139956150, 69548735, 85058639, 94609783, 94609783, 141999684, 166691031],[3913720, 3913720, 3913720, 3913720, 3913720, 3913720, 3492492, 3492492, 2536033, 2536033, 3357853, 5392419, 5392419, 5392419, 2776580, 5392419, 5392419, 5392419, 2776580, 5777251, 4691193, 4191445, 4191445, 2731684, 2294060]⟩,
⟨47855,111858501356,31719954932,0,0,0,0,[170456466, 174366463, 174366463, 174366463, 174366463, 174366463, 126784946, 126784946, 202924353, 202924353, 174537379, 118471784, 118471784, 118471784, 174537379, 118471784, 118471784, 118471784, 174537379, 110840166, 77574082, 109095155, 109566457, 141096706, 168162308],[2231326, 2184080, 2184080, 2184080, 2184080, 2184080, 3080138, 3080138, 1839006, 1839006, 2182015, 3313001, 3313001, 3313001, 2182015, 3313001, 3313001, 3313001, 2182015, 3556126, 5163993, 3616827, 3600432, 2751522, 2269548]⟩,
⟨66114,93742159360,27955421146,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 202924353, 202924353, 132668975, 90052516, 90052516, 90052516, 132668975, 90052516, 90052516, 90052516, 132668975, 90052516, 58965443, 98011473, 105384747, 138851659, 166626394],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4699648, 4699648, 1839006, 1839006, 2936677, 4421725, 4421725, 4421725, 2936677, 4421725, 4421725, 4421725, 2936677, 4421725, 6852077, 4046855, 3745895, 2800845, 2295137]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_2_0 lg mn ≤ 105500612668457706 := by decide +kernel
theorem cert : Cert pk1_26_18_2_0 ![5000000000000,1490000000000,0,0] 105500612668457706 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_2_0 105500612668457706 ≤ 107919243198725215 := by decide +kernel
end pk1_26_18_2_0_v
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

namespace pk1_26_26_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80919287153,0,0,535400940],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532501491536,56526110212,0,1306518097],
![0,0,0,0],
![35129398005,32489258278,1667840437,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11555651054,0,272074490],
![0,0,0,0],
![398440730161,412217073132,58298247802,1975247929],
![4120557045869,0,0,0],
![40575990241645,0,0,0],
![0,1071519655817,71683608646,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102369577,93758170020,27961077924,453014303]
  | some i => match i.val with
    | 1 => ![449053924003,129383416185,17453469264,402136946]
    | 3 => ![414342918576,119496926438,19690539312,437540770]
    | 4 => ![414342918576,128170245469,17727979808,437540770]
    | 5 => ![763265975467,88570029199,17453469264,667768019]
    | 7 => ![835670728054,86936021565,18371273340,564235406]
    | 9 => ![749996640143,88570029199,17453469264,667768019]
    | 10 => ![822792695960,86413383636,18526924693,574050215]
    | 12 => ![725767125826,88570029199,17453469264,667768019]
    | 13 => ![850368143758,87235338469,23154321815,554735543]
    | 15 => ![2503730637135,86693170330,18336001630,566016474]
    | 16 => ![3252666141425,135027214635,50342111797,332468804]
    | 17 => ![2080049060847,86693170330,18336001630,566016474]
    | 18 => ![1579013966499,120347259065,36950003814,291111539]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129361618410,17449555375,140361184,2767682,103142248,3829866,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 128279774, 128279774, 60913110, 62667794, 62667794, 62667794, 60913110, 62667794, 62667794, 62667794, 60913110, 58630909, 36900977, 82515652, 85987396, 137460021, 165603660],[6091506, 6091506, 6091506, 6091506, 6091506, 6091506, 6852295, 6852295, 3038266, 3038266, 6627431, 6436517, 6436517, 6436517, 6627431, 6436517, 6436517, 6436517, 6627431, 6890662, 11067780, 4842504, 4635931, 2831419, 2312176]⟩,
⟨67524,119476734666,19686262024,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 132543636, 132543636, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59931734, 36044806, 82005700, 88472039, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2939431, 2939431, 6849616, 6436517, 6436517, 6436517, 6849616, 6436517, 6436517, 6436517, 6849616, 6740624, 11334972, 4872847, 4501587, 2833689, 2312176]⟩,
⟨67524,128148644767,17724021327,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 130121394, 130121394, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59472631, 36044806, 82005700, 86292286, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2992647, 2992647, 6849616, 6436517, 6436517, 6436517, 6849616, 6436517, 6436517, 6436517, 6849616, 6793577, 11334972, 4872847, 4617789, 2833689, 2312176]⟩,
⟨52162,88554861323,17449611853,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 128279774, 128279774, 73860027, 62667794, 62667794, 62667794, 73860027, 62667794, 62667794, 62667794, 73860027, 58630909, 42655304, 85943046, 85987396, 138154254, 165603660],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5585695, 5585695, 3038266, 3038266, 5430432, 6436517, 6436517, 6436517, 5430432, 6436517, 6436517, 6436517, 5430432, 6890662, 9548010, 4638570, 4635931, 2816167, 2312176]⟩,
⟨53724,86921119124,18367262659,0,0,0,0,[104208821, 104208821, 104208821, 104208821, 104208821, 104208821, 75928677, 75928677, 134437081, 134437081, 77878233, 65675790, 65675790, 65675790, 77878233, 65675790, 65675790, 65675790, 77878233, 61384367, 44441217, 87006772, 87006772, 138369716, 166296680],[3786800, 3786800, 3786800, 3786800, 3786800, 3786800, 5277863, 5277863, 2897832, 2897832, 5142945, 6128946, 6128946, 6128946, 5142945, 6128946, 6128946, 6128946, 5142945, 6573076, 9156518, 4575628, 4575628, 2811434, 2300630]⟩,
⟨51492,88554861323,17449614824,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 128279774, 128279774, 73123627, 62667794, 62667794, 62667794, 73123627, 62667794, 62667794, 62667794, 73123627, 58630909, 42328006, 85748101, 85987396, 138114767, 165603660],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5644342, 5644342, 3038266, 3038266, 5489079, 6436517, 6436517, 6436517, 5489079, 6436517, 6436517, 6436517, 5489079, 6890662, 9621415, 4650169, 4635931, 2817035, 2312176]⟩,
⟨54930,86398566094,18522891442,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 135481305, 135481305, 77163541, 66185919, 66185919, 66185919, 77163541, 66185919, 66185919, 66185919, 77163541, 61922406, 44123568, 86817574, 87179649, 138331394, 166270462],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5327323, 5327323, 2874891, 2874891, 5192405, 6082622, 6082622, 6082622, 5192405, 6082622, 6082622, 6082622, 5192405, 6513074, 9222117, 4586534, 4566892, 2812276, 2301067]⟩,
⟨51440,88554861323,17449607474,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 128279774, 128279774, 71778975, 62667794, 62667794, 62667794, 71778975, 62667794, 62667794, 62667794, 71778975, 58630909, 41730369, 85392136, 85987396, 138042665, 165603660],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5751763, 5751763, 3038266, 3038266, 5596167, 6436517, 6436517, 6436517, 5596167, 6436517, 6436517, 6436517, 5596167, 6890662, 9763989, 4671349, 4635931, 2818619, 2312176]⟩,
⟨59598,87220387406,23149498291,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 166525291, 166525291, 78693875, 81351670, 81351670, 81351670, 78693875, 81351670, 81351670, 81351670, 78693875, 76111222, 44803734, 87222694, 92319154, 138413452, 166326602],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5221417, 5221417, 2296821, 2296821, 5086498, 4911762, 4911762, 4911762, 5086498, 4911762, 4911762, 4911762, 5086498, 5265230, 9081652, 4564717, 4307191, 2810473, 2300131]⟩,
⟨49350,86678307339,18332012790,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103975163, 113140006, 113140006, 134200451, 134200451, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 85585065, 86967597, 86967597, 143333533, 166583861],[3796259, 3796259, 3796259, 3796259, 3796259, 3794928, 3476125, 3476125, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 4659870, 4577607, 4577607, 2702380, 2295845]⟩,
⟨29424,135004500057,50333009564,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 210063299, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 104058076, 122515779, 122515779, 145562217, 171217317],[2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1780190, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3792044, 3199723, 3199723, 2653416, 2222133]⟩,
⟨50208,86678307339,18332005467,0,0,0,0,[103975163, 103936881, 103936881, 103936881, 103936881, 103936881, 113140006, 113140006, 134200451, 134200451, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 75134667, 86967597, 86967597, 142072740, 166583861],[3794928, 3796259, 3796259, 3796259, 3796259, 3796259, 3476125, 3476125, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 5332812, 4577607, 4577607, 2730079, 2295845]⟩,
⟨47855,120326929161,36942993457,0,0,0,0,[193427347, 193427347, 193427347, 193427347, 193427347, 193427347, 117181568, 117181568, 202924353, 202924353, 119131124, 126565401, 126565401, 126565401, 119131124, 126565401, 126565401, 126565401, 119131124, 118412412, 62776288, 97927511, 107641585, 140581759, 167810014],[1953761, 1953761, 1953761, 1953761, 1953761, 1953761, 3349142, 3349142, 1839006, 1839006, 3294532, 3086288, 3086288, 3086288, 3294532, 3086288, 3086288, 3086288, 3294532, 3314664, 6425374, 4050406, 3667390, 2762836, 2275417]⟩,
⟨66114,93742159360,27955421041,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 86607944, 86607944, 198772554, 198772554, 88557500, 94083856, 94083856, 94083856, 88557500, 94083856, 94083856, 94083856, 88557500, 89976178, 49187675, 89833859, 97657867, 138942355, 166688442],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4599007, 4599007, 1889173, 1889173, 4497269, 4218021, 4218021, 4218021, 4497269, 4218021, 4218021, 4218021, 4497269, 4425583, 8254904, 4432774, 4061809, 2798853, 2294103]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_10_0 lg mn ≤ 103063431111529138 := by decide +kernel
theorem cert : Cert pk1_26_26_10_0 ![5000000000000,1490000000000,0,0] 103063431111529138 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_10_0 103063431111529138 ≤ 105482061641796647 := by decide +kernel
end pk1_26_26_10_0_v

namespace pk1_26_26_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80919287153,0,0,535400940],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532501491536,55801676567,0,1157420097],
![0,0,0,0],
![448500846003,60343759056,3175398804,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7545688804,0,253217942],
![0,0,0,0],
![78139656496,338586674469,55858944001,2181557680],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1146057982697,68249757233,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102369577,95894414387,27538847359,453014303]
  | some i => match i.val with
    | 1 => ![449053924003,130051988331,17302187947,402136946]
    | 3 => ![414342916038,120115836771,19550495073,437540770]
    | 4 => ![414342916038,129054512742,17527891798,437540770]
    | 5 => ![763265975467,89294551772,17302187947,683592761]
    | 7 => ![822603311478,86413710241,18485293316,574199746]
    | 9 => ![749996631530,89294551772,17302187947,683592761]
    | 10 => ![822792695960,86413397264,18526924996,574050208]
    | 12 => ![725767129492,89294551772,17302187947,683592761]
    | 13 => ![850368143758,87235338469,23154321542,554735543]
    | 15 => ![2548645749313,86440134080,18205760793,590825768]
    | 16 => ![2913164278596,124567305488,50841395360,332468804]
    | 17 => ![2121680518981,86440134080,18205760793,590825768]
    | 18 => ![1678154740731,124567304574,33710329652,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130030081950,17298298633,140361184,2767682,103142248,3829866,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 137378678, 137378678, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 80968007, 84784529, 132401847, 160586905],[6091506, 6091506, 6091506, 6091506, 6091506, 6091506, 6852295, 6852295, 2833206, 2833206, 4762885, 5998452, 5998452, 5998452, 4762885, 5998452, 5998452, 5998452, 4762885, 6424006, 10405782, 4934591, 4707503, 2942546, 2395757]⟩,
⟨67524,120095544461,19546240535,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 152461981, 152461981, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 80359434, 87281653, 132298554, 160586905],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2531121, 2531121, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4971234, 4561738, 2944815, 2395757]⟩,
⟨67524,129032768395,17523965820,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 138892868, 138892868, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63481666, 38340451, 80359434, 85035211, 132298554, 160586905],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2799940, 2799940, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6352925, 10645157, 4971234, 4692587, 2944815, 2395757]⟩,
⟨52162,89279266201,17298355112,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 137378678, 137378678, 96800668, 67112816, 67112816, 67112816, 96800668, 67112816, 67112816, 67112816, 96800668, 62789598, 44950949, 84784524, 84784529, 133096080, 160586905],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5585695, 5585695, 2833206, 2833206, 4098062, 5998452, 5998452, 5998452, 4098062, 5998452, 5998452, 5998452, 4098062, 6424006, 9051250, 4707503, 4707503, 2927294, 2395757]⟩,
⟨53724,86398892646,18481264113,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 75203476, 75203476, 145315821, 145315821, 100093674, 70990306, 70990306, 70990306, 100093674, 70990306, 70990306, 70990306, 100093674, 66417310, 46414543, 86098562, 86098567, 133272656, 161253322],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5328050, 5328050, 2658830, 2658830, 3958795, 5658977, 5658977, 5658977, 3958795, 5658977, 5658977, 5658977, 3958795, 6061610, 8759091, 4629316, 4629316, 2923415, 2384654]⟩,
⟨51492,89279266201,17298358082,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 137378678, 137378678, 96064267, 67112816, 67112816, 67112816, 96064267, 67112816, 67112816, 67112816, 96064267, 62789598, 44623651, 84784524, 84784529, 133056593, 160586905],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5644342, 5644342, 2833206, 2833206, 4129205, 5998452, 5998452, 5998452, 4129205, 5998452, 5998452, 5998452, 4129205, 6424006, 9118842, 4707503, 4707503, 2928161, 2395757]⟩,
⟨54930,86398579720,18522891745,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 145595117, 145595117, 100104182, 71126748, 71126748, 71126748, 100104182, 71126748, 71126748, 71126748, 100104182, 66544964, 46419213, 86101882, 86144806, 133273220, 161253707],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5327323, 5327323, 2652694, 2652694, 3958351, 5648110, 5648110, 5648110, 3958351, 5648110, 5648110, 5648110, 3958351, 6050018, 8758206, 4629119, 4626565, 2923402, 2384648]⟩,
⟨51440,89279266201,17298350733,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 137378678, 137378678, 94719616, 67112816, 67112816, 67112816, 94719616, 67112816, 67112816, 67112816, 94719616, 62789598, 44026014, 84400777, 84784529, 132984491, 160586905],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5751763, 5751763, 2833206, 2833206, 4186073, 5998452, 5998452, 5998452, 4186073, 5998452, 5998452, 5998452, 4186073, 6424006, 9242264, 4730337, 4707503, 2929745, 2395757]⟩,
⟨59598,87220387406,23149498018,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 176639103, 176639103, 101634516, 83256363, 83256363, 83256363, 101634516, 83256363, 83256363, 83256363, 101634516, 80733780, 47099379, 86585349, 91284310, 133355278, 161309847],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5221417, 5221417, 2156619, 2156619, 3893630, 4798431, 4798431, 4798431, 3893630, 4798431, 4798431, 4798431, 3893630, 4948528, 8629322, 4600352, 4359483, 2921599, 2383712]⟩,
⟨49350,86425312193,18201793110,0,0,0,0,[102734957, 102734957, 102734957, 102734957, 102734957, 102734957, 112336371, 112336371, 143440512, 143440512, 110168177, 70074171, 70074171, 70074171, 131929792, 70074171, 70074171, 70074171, 131929792, 65560191, 88988573, 85788094, 85788099, 138409017, 161590475],[3847091, 3847091, 3847091, 3847091, 3847091, 3847091, 3504080, 3504080, 2700030, 2700030, 3579501, 5731938, 5731938, 5731938, 2952917, 5731938, 5731938, 5731938, 2952917, 6139443, 4475487, 4647789, 4647789, 2810570, 2379037]⟩,
⟨29424,124546290062,50832212021,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 191222152, 191222152, 202924353, 202924353, 202924353, 177033638, 177033638, 170456466, 202924353, 177033638, 177033638, 177033638, 202924353, 165629631, 97979671, 122035469, 122035474, 139493752, 165509388],[1839006, 1839006, 1839006, 2231326, 2231326, 1839006, 1980407, 1980407, 1839006, 1839006, 1839006, 2151852, 2151852, 2231326, 1839006, 2151852, 2151852, 2151852, 1839006, 2311743, 4048200, 3213177, 3213177, 2786739, 2313746]⟩,
⟨50208,86425312193,18201785786,0,0,0,0,[102734957, 102734957, 102734957, 102734957, 102734957, 102734957, 112336371, 112336371, 143440512, 143440512, 110168177, 70074171, 70074171, 70074171, 131929792, 70074171, 70074171, 70074171, 131929792, 65560191, 78457181, 85788094, 85788099, 137138453, 161590475],[3847091, 3847091, 3847091, 3847091, 3847091, 3847091, 3504080, 3504080, 2700030, 2700030, 3579501, 5731938, 5731938, 5731938, 2952917, 5731938, 5731938, 5731938, 2952917, 6139443, 5102879, 4647789, 4647789, 2838484, 2379037]⟩,
⟨47855,124546289149,33703845561,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 122683534, 122683534, 202924353, 247456579, 147573731, 120888578, 120888578, 120888578, 147573731, 120888578, 120888578, 120888578, 147573731, 113101277, 67517311, 101098576, 103008537, 135818608, 162995095],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 3195024, 3195024, 1839006, 1472120, 2612561, 3245303, 3245303, 3245303, 2612561, 3245303, 3245303, 3245303, 2612561, 3477472, 5961721, 3916296, 3835521, 2867481, 2355635]⟩,
⟨66114,95878056707,27533259066,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 86607944, 86607944, 206053732, 202924353, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 51483320, 89701489, 96154065, 133884181, 161671687],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4599007, 4599007, 1813224, 1839006, 3533238, 4356851, 4356851, 4356851, 3533238, 4356851, 4356851, 4356851, 3533238, 4356851, 7878305, 4439463, 4125408, 2909980, 2377684]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_26_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_18_0 lg mn ≤ 102493331344156900 := by decide +kernel
theorem cert : Cert pk1_26_26_18_0 ![5000000000000,1490000000000,0,0] 102493331344156900 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_18_0 102493331344156900 ≤ 104911961874424409 := by decide +kernel
end pk1_26_26_18_0_v

namespace pk1_26_26_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,42469423194,0,390316212],
![0,0,0,0],
![0,36388742279,3179922475,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962732055],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272083038],
![0,0,0,0],
![360531163741,363851505407,52733628597,2306209410],
![2802823421706,0,0,0],
![40193955708692,0,0,0],
![0,1144930530685,72240950108,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738266719,108328713556,31520787123,378214378]
  | some i => match i.val with
    | 1 => ![449053926596,133898631850,16431786508,402136946]
    | 3 => ![414342921996,123676750041,18744747682,437541495]
    | 4 => ![414342921996,133898631850,16431786508,437541495]
    | 5 => ![1066035406800,96850589948,16823919662,566251720]
    | 7 => ![1159060989081,96861310114,16829097236,519178202]
    | 9 => ![1046604164656,95424891459,17796694163,578179003]
    | 10 => ![1158657774096,96854534279,16823242592,519555871]
    | 12 => ![1003826429521,96060941780,17362629402,604436555]
    | 13 => ![1180055725981,97238104648,21040211873,508578566]
    | 15 => ![3068686453247,96850589948,16823919662,519486304]
    | 16 => ![3443248397660,145184417652,48830029822,274012940]
    | 17 => ![3068686453247,96850589948,16823919662,519486304]
    | 18 => ![2753273830072,131041914419,43502482138,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133876100604,16428038586,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64275021, 64275021, 64275021, 63016956, 64275021, 64275021, 64275021, 63016956, 60134603, 36900977, 75370193, 80351636, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 3564195, 3564195, 6400655, 6271441, 6271441, 6271441, 6400655, 6271441, 6271441, 6271441, 6400655, 6717225, 11067780, 5316512, 4971774, 2942546, 2395757]⟩,
⟨67524,123655879281,18740624033,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 74761620, 82920569, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6206950, 6206950, 6206950, 6606957, 6206950, 6206950, 6206950, 6606957, 6497989, 11334972, 5358629, 4818411, 2944815, 2395757]⟩,
⟨67524,133876100604,16428038586,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64275021, 64275021, 64275021, 61090620, 64275021, 64275021, 64275021, 61090620, 60134603, 36044806, 74761620, 80351636, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6271441, 6271441, 6271441, 6606957, 6271441, 6271441, 6271441, 6606957, 6717225, 11334972, 5358629, 4971774, 2944815, 2395757]⟩,
⟨52162,96834076943,16820164518,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 80787161, 80787166, 133415305, 161022435],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2903031, 2903031, 4878114, 6139443, 6139443, 6139443, 4878114, 6139443, 6139443, 6139443, 4878114, 6578541, 8978901, 4945351, 4945351, 2920281, 2388501]⟩,
⟨53724,96844795367,16825337072,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134235170, 134235170, 87079766, 65577159, 65577159, 65577159, 87079766, 65577159, 65577159, 65577159, 87079766, 61352861, 47595822, 80792912, 80792916, 133692131, 161028185],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2902268, 2902268, 4571939, 6137903, 6137903, 6137903, 4571939, 6137903, 6137903, 6137903, 4571939, 6576710, 8535252, 4945009, 4945009, 2914199, 2388405]⟩,
⟨51492,95408610050,17792783969,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140726525, 140726525, 80838806, 68748345, 68748345, 68748345, 80838806, 68748345, 68748345, 68748345, 80838806, 64319769, 44821994, 81000514, 81867596, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2759655, 2759655, 4942278, 5849933, 5849933, 5849933, 4942278, 5849933, 5849933, 5849933, 4942278, 6266845, 9077882, 4932657, 4881064, 2921551, 2383687]⟩,
⟨54930,96838020633,16819486094,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134195894, 134195894, 87057389, 65557972, 65557972, 65557972, 87057389, 65557972, 65557972, 65557972, 87057389, 61334910, 47585877, 80786409, 80786414, 133690931, 161021683],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2903131, 2903131, 4573070, 6139671, 6139671, 6139671, 4573070, 6139671, 6139671, 6139671, 4573070, 6578780, 8537136, 4945396, 4945396, 2914225, 2388513]⟩,
⟨51440,96044557048,17358782369,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67325748, 67325748, 67325748, 78464793, 67325748, 67325748, 67325748, 78464793, 62988811, 43766851, 80250510, 81385494, 133230183, 161224265],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2825654, 2825654, 5102352, 5979116, 5979116, 5979116, 5102352, 5979116, 5979116, 5979116, 5102352, 6403546, 9298719, 4978772, 4909750, 2924348, 2385138]⟩,
⟨59598,97221528693,21035731773,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79378595, 79378595, 79378595, 88244898, 79378595, 79378595, 79378595, 88244898, 74265247, 48113672, 83340265, 85470069, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2490692, 2490692, 4513065, 5039113, 5039113, 5039113, 4513065, 5039113, 5039113, 5039113, 4513065, 5398160, 8440916, 4793438, 4666712, 2912826, 2379161]⟩,
⟨49350,96834076943,16820176451,0,0,0,0,[112842495, 112842495, 112842495, 112842495, 112842495, 112842495, 103809884, 103809884, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 80787161, 80787166, 139374799, 161022435],[3486474, 3486474, 3486474, 3486474, 3486474, 3486474, 3801630, 3801630, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 4186985, 4945351, 4945351, 2789352, 2388501]⟩,
⟨29424,145160053096,48821173218,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 103936881, 116335343, 116335348, 140489421, 166190559],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 2231326, 2414262, 3796259, 3372846, 3372846, 2764864, 2302398]⟩,
⟨50208,96834076943,16820169127,0,0,0,0,[112842495, 112842495, 112842495, 112842495, 112842495, 112842495, 103809884, 103809884, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 80787161, 80787166, 139374799, 161022435],[3486474, 3486474, 3486474, 3486474, 3486474, 3486474, 3801630, 3801630, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 4186985, 4945351, 4945351, 2789352, 2388501]⟩,
⟨47855,131019847230,43494407369,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 175552892, 175552892, 202924353, 202924353, 175552892, 152996052, 152996052, 152996052, 175552892, 152996052, 152996052, 152996052, 175552892, 143140476, 86918182, 110418203, 110418208, 138436193, 164785875],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2169744, 2169744, 1839006, 1839006, 2169744, 2522223, 2522223, 2522223, 2169744, 2522223, 2522223, 2522223, 2169744, 2706621, 4580548, 3570804, 3570804, 2809973, 2325800]⟩,
⟨75098,108310335995,31514504809,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 191970185, 191970185, 109371421, 113727452, 113727452, 113727452, 109371421, 113727452, 113727452, 113727452, 109371421, 106401448, 57503469, 90014607, 97110515, 134887443, 162358053],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3607217, 3607217, 1971369, 1971369, 3607217, 3455691, 3455691, 3455691, 3607217, 3455691, 3455691, 3455691, 3607217, 3710528, 7032357, 4423641, 4084958, 2887938, 2366249]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_24_0 lg mn ≤ 110188174174315120 := by decide +kernel
theorem cert : Cert pk1_26_26_24_0 ![5000000000000,1490000000000,0,0] 110188174174315120 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_24_0 110188174174315120 ≤ 112707382748497983 := by decide +kernel
end pk1_26_26_24_0_v

namespace pk1_26_26_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80919287153,0,0,535400940],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532501491536,55801565617,0,1161835665],
![0,0,0,0],
![448500846003,60461606659,3175421974,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7427841201,0,254730303],
![0,0,0,0],
![78139656496,388688735359,58684350352,2025902181],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1071203455062,69941229219,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102369577,95289737015,27658362408,453014303]
  | some i => match i.val with
    | 1 => ![449053924003,130052090726,17302164476,402136946]
    | 3 => ![414342916038,120115931560,19550473685,437540770]
    | 4 => ![414342916038,129054648171,17527861154,437540770]
    | 5 => ![763265975467,89294573794,17302164476,677664832]
    | 7 => ![822603311478,86413844709,18485261268,574199487]
    | 9 => ![749996631530,89294573794,17302164476,677664832]
    | 10 => ![822792695960,86413435178,18526924934,574050928]
    | 12 => ![725767125826,89294573794,17302164476,677664832]
    | 13 => ![850368143758,87235338469,23154321543,555626891]
    | 15 => ![2536349816299,86463987400,18140151478,591631329]
    | 16 => ![3124028227760,124567308085,50884824352,332468804]
    | 17 => ![2110392007747,86463987400,18140151478,591631329]
    | 18 => ![1666829752757,124567304574,33553215220,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130030184328,17298275166,140361184,2767682,103142248,3829866,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 137378678, 137378678, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 84937980, 87922602, 137460021, 165603660],[6091506, 6091506, 6091506, 6091506, 6091506, 6091506, 6852295, 6852295, 2833206, 2833206, 4762885, 5998452, 5998452, 5998452, 4762885, 5998452, 5998452, 5998452, 4762885, 6424006, 10405782, 4698372, 4529351, 2831419, 2312176]⟩,
⟨67524,120095639234,19546219150,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 152461993, 152461993, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 90419728, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2531121, 2531121, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4728715, 4403170, 2833689, 2312176]⟩,
⟨67524,129032903802,17523935181,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 138892818, 138892818, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63481643, 38340451, 84428028, 88173276, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2799941, 2799941, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6352928, 10645157, 4728715, 4516684, 2833689, 2312176]⟩,
⟨52162,89279288220,17298331644,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 137378678, 137378678, 96800668, 67112816, 67112816, 67112816, 96800668, 67112816, 67112816, 67112816, 96800668, 62789598, 44950949, 87922602, 87922602, 138154254, 165603660],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5585695, 5585695, 2833206, 2833206, 4098062, 5998452, 5998452, 5998452, 4098062, 5998452, 5998452, 5998452, 4098062, 6424006, 9051250, 4529351, 4529351, 2816167, 2312176]⟩,
⟨53724,86399027093,18481232071,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 75203476, 75203476, 145315763, 145315763, 100093674, 70990277, 70990277, 70990277, 100093674, 70990277, 70990277, 70990277, 100093674, 65921567, 46414543, 89236630, 89236630, 138330830, 166270077],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5328050, 5328050, 2658831, 2658831, 3958795, 5658979, 5658979, 5658979, 3958795, 5658979, 5658979, 5658979, 3958795, 6106627, 8759091, 4462952, 4462952, 2812288, 2301073]⟩,
⟨51492,89279288220,17298334615,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 137378678, 137378678, 96064267, 67112816, 67112816, 67112816, 96064267, 67112816, 67112816, 67112816, 96064267, 62789598, 44623651, 87922602, 87922602, 138114767, 165603660],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5644342, 5644342, 2833206, 2833206, 4129205, 5998452, 5998452, 5998452, 4129205, 5998452, 5998452, 5998452, 4129205, 6424006, 9118842, 4529351, 4529351, 2817035, 2312176]⟩,
⟨54930,86398617628,18522891683,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 145595272, 145595272, 100104182, 71126824, 71126824, 71126824, 100104182, 71126824, 71126824, 71126824, 100104182, 66545035, 46419213, 89239902, 89282905, 138331394, 166270462],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5327323, 5327323, 2652690, 2652690, 3958351, 5648104, 5648104, 5648104, 3958351, 5648104, 5648104, 5648104, 3958351, 6050012, 8758206, 4462787, 4460614, 2812276, 2301067]⟩,
⟨51440,89279288220,17298327265,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 137378678, 137378678, 94719616, 67112816, 67112816, 67112816, 94719616, 67112816, 67112816, 67112816, 94719616, 62789598, 44026014, 87814464, 87922602, 138042665, 165603660],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5751763, 5751763, 2833206, 2833206, 4186073, 5998452, 5998452, 5998452, 4186073, 5998452, 5998452, 5998452, 4186073, 6424006, 9242264, 4534815, 4529351, 2818619, 2312176]⟩,
⟨59598,87220387406,23149498019,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 176639259, 176639259, 101634516, 83256363, 83256363, 83256363, 101634516, 83256363, 83256363, 83256363, 101634516, 80733851, 47099379, 89645022, 94422409, 138413452, 166326602],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5221417, 5221417, 2156617, 2156617, 3893630, 4798431, 4798431, 4798431, 3893630, 4798431, 4798431, 4798431, 3893630, 4948523, 8629322, 4442316, 4200913, 2810473, 2300131]⟩,
⟨49350,86449161639,18136194453,0,0,0,0,[102852913, 102852913, 102852913, 102852913, 102852913, 102852913, 111931534, 111931534, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 88685285, 88853327, 88853327, 143430601, 166534386],[3842102, 3842102, 3842102, 3842102, 3842102, 3842102, 3518162, 3518162, 2709696, 2709696, 3591257, 5749057, 5749057, 5749057, 2961808, 5749057, 5749057, 5749057, 2961808, 6160099, 4490812, 4482321, 4482321, 2700247, 2296669]⟩,
⟨29424,124546292659,50875633959,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 177176048, 177176048, 177176048, 202924353, 177176048, 177176048, 170456466, 202924353, 165762867, 103180778, 123048238, 125221808, 145179416, 170955430],[2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2150131, 2150131, 2150131, 1839006, 2150131, 2150131, 2231326, 1839006, 2309523, 3828236, 3184808, 3123924, 2661826, 2225297]⟩,
⟨50208,86449161639,18136187130,0,0,0,0,[102852913, 102852913, 102852913, 102852913, 102852913, 102852913, 111931534, 111931534, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 78178741, 88853327, 88853327, 142163035, 166534386],[3842102, 3842102, 3842102, 3842102, 3842102, 3842102, 3518162, 3518162, 2709696, 2709696, 3591257, 5749057, 5749057, 5749057, 2961808, 5749057, 5749057, 5749057, 2961808, 6160099, 5122148, 4482321, 4482321, 2728095, 2296669]⟩,
⟨47855,124546289149,33546756651,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 122055038, 122055038, 202924353, 202924353, 146945235, 120373730, 120373730, 120373730, 146945235, 120373730, 120373730, 120373730, 146945235, 112619594, 67237973, 101639976, 105972134, 140843081, 167988794],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 3212629, 3212629, 1839006, 1839006, 2623032, 3259725, 3259725, 3259725, 2623032, 3259725, 3259725, 3259725, 2623032, 3494228, 5987087, 3893399, 3725462, 2757094, 2272439]⟩,
⟨66114,95273477561,27652754700,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 86607944, 86607944, 202924353, 202924353, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 51483320, 92256187, 99424906, 138942355, 166688442],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4599007, 4599007, 1839006, 1839006, 3533238, 4356851, 4356851, 4356851, 3533238, 4356851, 4356851, 4356851, 3533238, 4356851, 7878305, 4310373, 3987078, 2798853, 2294103]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_2_0 lg mn ≤ 104340460440661462 := by decide +kernel
theorem cert : Cert pk1_26_26_2_0 ![5000000000000,1490000000000,0,0] 104340460440661462 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_2_0 104340460440661462 ≤ 106759090970928971 := by decide +kernel
end pk1_26_26_2_0_v

namespace pk1_26_26_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,42467734106,0,390316212],
![0,0,0,0],
![0,36388125724,3180343213,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962796915],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272077725],
![0,0,0,0],
![360531163741,414649576692,58769698368,1951431592],
![4026001510621,0,0,0],
![40670545776894,0,0,0],
![0,1069380609209,70721646164,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738245989,108328713556,31520787148,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,133899994031,16431478253,402137102]
    | 3 => ![414342916038,123678011037,18744462350,437540925]
    | 4 => ![414342916038,133899994031,16431478253,437540925]
    | 5 => ![1066035418649,96852766712,16823498786,588094754]
    | 7 => ![1159060989081,96861310114,16829097202,519178608]
    | 9 => ![1046604164656,95426963669,17796694315,603381942]
    | 10 => ![1158657803341,96854297497,16823242840,519447815]
    | 12 => ![1003826429521,96062630867,17362629079,637037345]
    | 13 => ![1180055719613,97238104648,21040211898,508578566]
    | 15 => ![3068686453247,96852766712,16823498786,519421705]
    | 16 => ![3578359109790,145186723295,48829609021,332468804]
    | 17 => ![3068686453247,96852766712,16823498786,519421705]
    | 18 => ![2753292809501,131044062862,43501998319,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133877462563,16427730381,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64275389, 64275389, 64275389, 63016956, 64275389, 64275389, 64275389, 63016956, 60134948, 36900977, 81126501, 87055817, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 3564195, 3564195, 6400655, 6271403, 6271403, 6271403, 6400655, 6271403, 6271403, 6271403, 6400655, 6717185, 11067780, 4925160, 4573150, 2831419, 2312176]⟩,
⟨67524,123657140072,18740338747,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 80616548, 89624776, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6206950, 6206950, 6206950, 6606957, 6206950, 6206950, 6206950, 6606957, 6497989, 11334972, 4955503, 4443339, 2833689, 2312176]⟩,
⟨67524,133877462563,16427730381,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64275389, 64275389, 64275389, 61090620, 64275389, 64275389, 64275389, 61090620, 60134948, 36044806, 80616548, 87055817, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6271403, 6271403, 6271403, 6606957, 6271403, 6271403, 6271403, 6606957, 6717185, 11334972, 4955503, 4573150, 2833689, 2312176]⟩,
⟨52162,96836253353,16819743711,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 86129893, 87491222, 138473479, 166039065],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2903031, 2903031, 4878114, 6139443, 6139443, 6139443, 4878114, 6139443, 6139443, 6139443, 4878114, 6578541, 8978901, 4627452, 4551148, 2809154, 2304922]⟩,
⟨53724,96844795367,16825337038,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134237993, 134237993, 87079766, 65578538, 65578538, 65578538, 87079766, 65578538, 65578538, 65578538, 87079766, 61354151, 47595822, 87496567, 87497440, 138750305, 166045283],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2902206, 2902206, 4571939, 6137777, 6137777, 6137777, 4571939, 6137777, 6137777, 6137777, 4571939, 6576561, 8535252, 4550878, 4550834, 2803072, 2304818]⟩,
⟨51492,95410681924,17792784121,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140729348, 140729348, 80838806, 68749724, 68749724, 68749724, 80838806, 68749724, 68749724, 68749724, 80838806, 64321059, 44821994, 85844419, 88572120, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2759593, 2759593, 4942278, 5849808, 5849808, 5849808, 4942278, 5849808, 5849808, 5849808, 4942278, 6266713, 9077882, 4644438, 4496530, 2810424, 2300106]⟩,
⟨54930,96837783889,16819486342,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134198717, 134198717, 87057389, 65559351, 65559351, 65559351, 87057389, 65559351, 65559351, 65559351, 87057389, 61336200, 47585877, 87490644, 87490938, 138749105, 166038780],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2903069, 2903069, 4573070, 6139530, 6139530, 6139530, 4573070, 6139530, 6139530, 6139530, 4573070, 6578631, 8537136, 4551178, 4551163, 2803099, 2304926]⟩,
⟨51440,96046245861,17358782046,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67327127, 67327127, 67327127, 78464793, 67327127, 67327127, 67327127, 78464793, 62990101, 43766851, 85215955, 88090017, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2825654, 2825654, 5102352, 5978991, 5978991, 5978991, 5102352, 5978991, 5978991, 5978991, 5102352, 6403413, 9298719, 4681832, 4520891, 2813221, 2301557]⟩,
⟨59598,97221528693,21035731798,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79379974, 79379974, 79379974, 88244898, 79379974, 79379974, 79379974, 88244898, 74266537, 48113672, 87805009, 92174593, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2490692, 2490692, 4513065, 5039017, 5039017, 5039017, 4513065, 5039017, 5039017, 5039017, 4513065, 5398057, 8440916, 4535293, 4314496, 2801700, 2295580]⟩,
⟨49350,96836253353,16819755644,0,0,0,0,[112855009, 112855009, 112855009, 112855009, 112855009, 112855009, 103807288, 103807288, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 87491222, 87491222, 144432973, 166039065],[3486039, 3486039, 3486039, 3486039, 3486039, 3486039, 3801740, 3801740, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 4186985, 4551148, 4551148, 2678226, 2304922]⟩,
⟨29424,145162358364,48820752486,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 107269480, 123039404, 123039404, 145949658, 171482379],[2231326, 2231326, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3680334, 3185056, 3185056, 2644904, 2218930]⟩,
⟨50208,96836253353,16819748320,0,0,0,0,[112855009, 112855009, 112855009, 112855009, 112855009, 112855009, 103807288, 103807288, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 87491222, 87491222, 144432973, 166039065],[3486039, 3486039, 3486039, 3486039, 3486039, 3486039, 3801740, 3801740, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 4186985, 4551148, 4551148, 2678226, 2304922]⟩,
⟨47855,131021995325,43493923628,0,0,0,0,[202924353, 208062283, 202924353, 202924353, 202924353, 202924353, 175553938, 175553938, 202924353, 202924353, 175553938, 152995846, 152995846, 152995846, 170456466, 152995846, 152995846, 152995846, 175553938, 143140283, 86918647, 110918037, 117122194, 143494423, 169802669],[1839006, 1796676, 1839006, 1839006, 1839006, 1839006, 2169732, 2169732, 1839006, 1839006, 2169732, 2522227, 2522227, 2522227, 2231326, 2522227, 2522227, 2522227, 2169732, 2706626, 4580520, 3553417, 3350805, 2698845, 2242219]⟩,
⟨75098,108310335995,31514504834,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 191970185, 191970185, 109371421, 113728831, 113728831, 113728831, 109371421, 113728831, 113728831, 113728831, 109371421, 106402738, 57503469, 93397762, 103815039, 139945617, 167374808],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3607217, 3607217, 1971369, 1971369, 3607217, 3455643, 3455643, 3455643, 3607217, 3455643, 3455643, 3455643, 3607217, 3710484, 7032357, 4252689, 3801412, 2776812, 2282668]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_8_0 lg mn ≤ 111974974538381528 := by decide +kernel
theorem cert : Cert pk1_26_26_8_0 ![5000000000000,1490000000000,0,0] 111974974538381528 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_8_0 111974974538381528 ≤ 114494183112564391 := by decide +kernel
end pk1_26_26_8_0_v

namespace pk1_26_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,42992153841,0,221477884],
![0,0,0,0],
![787420532709,84023988312,5987939465,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,893491397],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264530,0,237566246],
![0,0,0,0],
![0,423007796986,68408527472,1644485272],
![5897555457557,0,0,0],
![39848513038582,0,0,0],
![0,994884876261,62025721865,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738248078,108328713556,31520787083,378214378]
  | some i => match i.val with
    | 1 => ![449053936078,133138879075,16603700205,402136946]
    | 3 => ![414342921272,122973432010,18903891314,437540839]
    | 4 => ![414342921272,133138879075,16603700205,437540839]
    | 5 => ![1066035434027,96853279711,16823466074,568778589]
    | 7 => ![1159060991170,96861310114,16829096913,519178928]
    | 9 => ![1046604164656,94996409907,17796694212,579173247]
    | 10 => ![1158657780891,96854439413,16823242737,519434173]
    | 12 => ![1003826429521,95538221297,17362629208,605105194]
    | 13 => ![1180055722742,97238104648,21040211869,509640590]
    | 15 => ![2641796952095,96853279711,16823466074,519416623]
    | 16 => ![3327569744976,128697717398,46022022356,332468804]
    | 17 => ![2641796952095,96853279711,16823466074,519416623]
    | 18 => ![2863101223691,128697717398,40683505012,332468804]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133116471247,16599924357,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 151561287, 151561287, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69271826, 47430497, 95998810, 101070938, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2546127, 2546127, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5802397, 8566579, 4131974, 3917465, 2734895, 2239589]⟩,
⟨67524,122952675500,18899741813,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166992666, 166992666, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 103625688, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2289034, 2289034, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4149994, 3809420, 2737165, 2239589]⟩,
⟨67524,133116471247,16599924357,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 151561287, 151561287, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69271826, 46574327, 95572722, 101070938, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2546127, 2546127, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5802397, 8728814, 4149994, 3917465, 2737165, 2239589]⟩,
⟨52162,96836766269,16819711004,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 100179363, 101315025, 142866985, 170204592],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 3112876, 5358629, 5358629, 5358629, 3112876, 5742170, 7247639, 3955171, 3907142, 2712630, 2235522]⟩,
⟨53724,96844795367,16825336749,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153073417, 153073417, 117566656, 74780074, 74780074, 74780074, 130778797, 74780074, 74780074, 74780074, 130778797, 69962953, 58125343, 101321279, 101321279, 143143811, 170210846],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2520934, 2520934, 3338355, 5357351, 5357351, 5357351, 2978204, 5357351, 5357351, 5357351, 2978204, 5740795, 6952318, 3906878, 3906878, 2706548, 2235418]⟩,
⟨51492,94980198103,17792784018,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159564771, 159564771, 122552284, 77951261, 77951261, 77951261, 124537837, 77951261, 77951261, 77951261, 124537837, 72929860, 55351515, 99940837, 102395959, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2412786, 2412786, 3198701, 5137891, 5137891, 5137891, 3143083, 5137891, 5137891, 5137891, 3143083, 5504510, 7309326, 3965259, 3861428, 2713900, 2228565]⟩,
⟨54930,96837925782,16819486239,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153034141, 153034141, 117536490, 74760887, 74760887, 74760887, 130756420, 74760887, 74760887, 74760887, 130756420, 69945002, 58115398, 101314777, 101314777, 143142611, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2521589, 2521589, 3339200, 5358687, 5358687, 5358687, 2978696, 5358687, 5358687, 5358687, 2978696, 5742225, 6953598, 3907153, 3907153, 2706574, 2235527]⟩,
⟨51440,95521921479,17358782175,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156652744, 156652744, 120315727, 76528664, 76528664, 76528664, 122163824, 76528664, 76528664, 76528664, 122163824, 71598903, 54296372, 99415727, 101913856, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2461301, 2461301, 3261350, 5236341, 5236341, 5236341, 3209582, 5236341, 5236341, 5236341, 3209582, 5610508, 7459884, 3987467, 3881816, 2716697, 2229618]⟩,
⟨59598,97221528693,21035731769,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181324678, 181324678, 131943929, 88581510, 88581510, 88581510, 131943929, 88581510, 88581510, 88581510, 131943929, 82875339, 58643193, 101578995, 105998432, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2100002, 2100002, 2952606, 4496056, 4496056, 4496056, 2952606, 4496056, 4496056, 4496056, 2952606, 4821102, 6889245, 3895978, 3724547, 2705176, 2225282]⟩,
⟨49350,96836766269,16819722937,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 101315025, 101315025, 147556140, 170204592],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801749, 3801749, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4186985, 3907142, 3907142, 2612854, 2235522]⟩,
⟨29424,128676031010,46013621896,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 207424264, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 111613107, 127940361, 133744945, 149596864, 175328655],[1839006, 2231326, 1839006, 1839006, 2231326, 2231326, 1801932, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3529239, 3047773, 2913038, 2578855, 2172454]⟩,
⟨50208,96836766269,16819715614,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 101315025, 101315025, 147556140, 170204592],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801749, 3801749, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4186985, 3907142, 3907142, 2612854, 2235522]⟩,
⟨47855,128676031010,40675888169,0,0,0,0,[170456466, 170456466, 170456466, 202924353, 202924353, 170456466, 181647918, 181647918, 202924353, 202924353, 202924353, 152960101, 152960101, 152960101, 202924353, 152960101, 152960101, 152960101, 202924353, 143106843, 100156670, 122238874, 127815621, 148214698, 174383067],[2231326, 2231326, 2231326, 1839006, 1839006, 2231326, 2096096, 2096096, 1839006, 1839006, 1839006, 2522822, 2522822, 2522822, 1839006, 2522822, 2522822, 2522822, 1839006, 2707360, 3956131, 3207480, 3051267, 2601882, 2183880]⟩,
⟨75098,108310335995,31514504769,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 68032990, 106251985, 117638878, 144339123, 171731653],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3607217, 3607217, 1839006, 1839006, 2520984, 3797796, 3797796, 3797796, 2520984, 3797796, 3797796, 3797796, 2520984, 3797796, 5914893, 3715728, 3336332, 2680287, 2215918]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_2_0_0 lg mn ≤ 116027878847304282 := by decide +kernel
theorem cert : Cert pk1_26_2_0_0 ![5000000000000,1490000000000,0,0] 116027878847304282 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_2_0_0 116027878847304282 ≤ 118547087421487145 := by decide +kernel
end pk1_26_2_0_0_v

namespace pk1_2_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,43231568367,0,221477884],
![0,0,0,0],
![1451306575395,112425039368,7709782957,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,774429616],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9985380492,0,221182376],
![0,0,0,0],
![0,458599464451,78539157742,1350132161],
![8493376447025,0,0,0],
![38573923764408,0,0,0],
![0,913431909567,55228307614,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738245989,108328713556,31520787157,378214378]
  | some i => match i.val with
    | 1 => ![449053918085,132168634401,16823242443,402136946]
    | 3 => ![414342916038,122075257507,19107126218,437540839]
    | 4 => ![414342916038,132168634401,16823242443,437540839]
    | 5 => ![1066035406800,96854184656,16823242546,568778589]
    | 7 => ![1159061000360,96861310114,16829097125,519178924]
    | 9 => ![1046604164656,94996280145,17796694102,579173247]
    | 10 => ![1158657773978,96854184656,16823242546,519382405]
    | 12 => ![1003826304322,95298796607,17362629207,605105194]
    | 13 => ![1180055725625,97238104648,21040211892,509640590]
    | 15 => ![1977911036315,96854184656,16823242546,519382405]
    | 16 => ![3374005913119,128697717398,40464507501,274012940]
    | 17 => ![1977911036315,96854184656,16823242546,519382405]
    | 18 => ![3004206099872,128697717398,37061715487,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132146384184,16819430931,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 164585535, 164585535, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 111504922, 114478927, 147760845, 175818840],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2329138, 2329138, 3090685, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5326588, 6319644, 3533002, 3429550, 2609444, 2166531]⟩,
⟨67524,122054646900,19102943702,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 179907510, 179907510, 138176346, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 111155610, 117015565, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2117126, 2117126, 2815682, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 3545153, 3353792, 2611164, 2166531]⟩,
⟨67524,132146384184,16819430931,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 164585535, 164585535, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 111155610, 114478927, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2329138, 2329138, 3090685, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5326588, 6407580, 3545153, 3429550, 2611164, 2166531]⟩,
⟨52162,96837671066,16819487513,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 72206010, 114478927, 114478927, 148774303, 175818840],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5562158, 3429550, 3429550, 2592559, 2166531]⟩,
⟨53724,96844795367,16825336961,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 164624811, 164624811, 126438603, 80423193, 80423193, 80423193, 151414130, 80423193, 80423193, 80423193, 151414130, 75242558, 74500551, 114485430, 114485430, 149051129, 175825342],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2328484, 2328484, 3089840, 4967008, 4967008, 4967008, 2548578, 4967008, 4967008, 4967008, 2548578, 5325345, 5379420, 3429324, 3429324, 2587947, 2166452]⟩,
⟨51492,94980068361,17792783908,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 171116166, 171116166, 131424231, 83594379, 83594379, 83594379, 157384574, 83594379, 83594379, 83594379, 157384574, 78209465, 71726722, 114736646, 115296339, 148716479, 176543289],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2223355, 2223355, 2964024, 4778318, 4778318, 4778318, 2449109, 4778318, 4778318, 4778318, 2449109, 5120022, 5600328, 3420585, 3401950, 2593522, 2157777]⟩,
⟨54930,96837671066,16819486048,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74490605, 114478927, 114478927, 149049929, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5380212, 3429550, 3429550, 2587967, 2166531]⟩,
⟨51440,95282535681,17358782174,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 168204138, 168204138, 129187674, 82171782, 82171782, 82171782, 154706227, 82171782, 82171782, 82171782, 154706227, 76878508, 70671579, 114306155, 115078007, 148589181, 176417920],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2268851, 2268851, 3013160, 4862965, 4862965, 4862965, 2493731, 4862965, 4862965, 4862965, 2493731, 5212130, 5684360, 3435560, 3408711, 2595643, 2159292]⟩,
⟨59598,97221528693,21035731792,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 192876072, 192876072, 148136737, 91721345, 91721345, 91721345, 168787236, 91721345, 91721345, 91721345, 168787236, 88154944, 75018400, 116079629, 119162583, 149113605, 176814976],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 1960422, 1960422, 2603181, 4337399, 4337399, 4337399, 2259136, 4337399, 4337399, 4337399, 2259136, 4517610, 5340858, 3380009, 3293651, 2586906, 2154494]⟩,
⟨49350,96837671066,16819499446,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 114478927, 114478927, 151487865, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801807, 3801807, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4186985, 3429550, 3429550, 2547350, 2166531]⟩,
⟨29424,128676031010,40457009828,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671240, 202924353, 202924353, 157885481, 157885481, 157885481, 202924353, 157885481, 157885481, 157885481, 202924353, 147714943, 129133695, 138158321, 140736538, 155642367, 181281527],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1445636, 1839006, 1839006, 2440763, 2440763, 2440763, 1839006, 2440763, 2440763, 2440763, 1839006, 2610208, 3014346, 2816078, 2759435, 2478135, 2100523]⟩,
⟨50208,96837671066,16819492122,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 114478927, 114478927, 151487865, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801807, 3801807, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4186985, 3429550, 3429550, 2547350, 2166531]⟩,
⟨47855,128676031010,37054686983,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 189478738, 189478738, 202924353, 202924353, 202924353, 146733229, 146733229, 146733229, 202924353, 146733229, 146733229, 146733229, 202924353, 137281088, 120012328, 134436862, 136957164, 154541916, 180528670],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2001474, 2001474, 1839006, 1839006, 1839006, 2627690, 2627690, 2627690, 1839006, 2627690, 2627690, 2627690, 1839006, 2835350, 3269848, 2897837, 2842467, 2496468, 2109620]⟩,
⟨75098,108310335995,31514504843,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 84408197, 119910606, 130803029, 150246441, 177589988],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3607217, 3607217, 1839006, 1839006, 1996217, 3827347, 3827347, 3827347, 1996217, 3827347, 3827347, 3827347, 1996217, 3827347, 4729895, 3272698, 2977672, 2568033, 2145129]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_2_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_0_0 lg mn ≤ 120040956473642740 := by decide +kernel
theorem cert : Cert pk1_2_2_0_0 ![5000000000000,1490000000000,0,0] 120040956473642740 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_0_0 120040956473642740 ≤ 122560165047825603 := by decide +kernel
end pk1_2_2_0_0_v

namespace pk1_2_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111396957248,0,0,477238333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![502023821442,58041106358,0,928087350],
![0,0,0,0],
![1524345539819,107955282196,6620340966,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10159012305,0,221182376],
![0,0,0,0],
![0,457013815470,76057657781,1436417822],
![8493376447025,0,0,0],
![38573923764408,0,0,0],
![0,913320083811,58220484845,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102354113,100434430066,26641512243,453014303]
  | some i => match i.val with
    | 1 => ![449053918085,129610846443,17402007144,402136946]
    | 3 => ![414342916526,119707463086,19642900028,437540859]
    | 4 => ![414342916526,128115442117,17740380775,437540859]
    | 5 => ![763266067198,88525118157,17402007236,626281305]
    | 7 => ![829711415148,86587841009,18447274227,568613954]
    | 9 => ![749996704535,88525118157,17402007236,632692844]
    | 10 => ![822792573627,86413762543,18526925014,574050208]
    | 12 => ![725767272399,88816432169,17402007236,655441390]
    | 13 => ![850368108176,87235407725,23154321576,554735543]
    | 15 => ![1812892917307,86514340152,17912684537,587202139]
    | 16 => ![3534862185795,124567304574,44552551960,332468804]
    | 17 => ![1812892917307,86514340152,17912684537,587202139]
    | 18 => ![1814827756023,120028653101,28725287388,292402542]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129589011723,17398101615,140361184,2767682,103142248,3829866,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 161159551, 161159551, 123777129, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 73658735, 63805705, 111155610, 111155610, 147760845, 175818840],[5746710, 5746710, 5746710, 5746710, 5746710, 5746710, 6852295, 6852295, 2386216, 2386216, 3164391, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5446463, 6319644, 3545153, 3545153, 2609444, 2166531]⟩,
⟨67524,119687237113,19638630479,129511539,3006045,95169554,4167044,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 176193111, 176193111, 135323523, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 111155610, 113644499, 147657552, 175818840],[6139443, 6139443, 6139443, 6139443, 6139443, 6139443, 7092366, 7092366, 2162008, 2162008, 2878358, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 3545153, 3458576, 2611164, 2166531]⟩,
⟨67524,128093850317,17736420279,129511539,3006045,95169554,4167044,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 163429608, 163429608, 125520627, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 74696277, 62949534, 111155610, 111531431, 147657552, 175818840],[6139443, 6139443, 6139443, 6139443, 6139443, 6139443, 7092366, 7092366, 2348396, 2348396, 3115553, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5363832, 6407580, 3545153, 3532080, 2611164, 2166531]⟩,
⟨52162,88509957576,17398158185,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 161159551, 161159551, 123777129, 78730321, 78730321, 78730321, 148226932, 78730321, 78730321, 78730321, 148226932, 73658735, 68808279, 111155610, 111155610, 148364383, 175818840],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5720398, 5720398, 2386216, 2386216, 3164391, 5083976, 5083976, 5083976, 2601678, 5083976, 5083976, 5083976, 2601678, 5446463, 5844491, 3545153, 3545153, 2599388, 2166531]⟩,
⟨53724,86572995128,18443251200,0,0,0,0,[103465690, 103465690, 103465690, 103465690, 103465690, 103465690, 73906554, 73906554, 168171972, 168171972, 129162958, 82156061, 82156061, 82156061, 154676629, 82156061, 82156061, 82156061, 154676629, 76863799, 70447202, 112316555, 112316555, 148562111, 176437680],[3816187, 3816187, 3816187, 3816187, 3816187, 3816187, 5426726, 5426726, 2269387, 2269387, 3013703, 4863900, 4863900, 4863900, 2494224, 4863900, 4863900, 4863900, 2494224, 5213148, 5702230, 3504769, 3504769, 2596094, 2159053]⟩,
⟨51492,88509957576,17398161156,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 161159551, 161159551, 123777129, 78730321, 78730321, 78730321, 148226932, 78730321, 78730321, 78730321, 148226932, 73658735, 68480982, 111155610, 111155610, 148324896, 175818840],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5783251, 5783251, 2386216, 2386216, 3164391, 5083976, 5083976, 5083976, 2601678, 5083976, 5083976, 5083976, 2601678, 5446463, 5874212, 3545153, 3545153, 2600046, 2166531]⟩,
⟨54930,86398944939,18522891763,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 168706326, 168706326, 129573364, 82417106, 82417106, 82417106, 155168102, 82417106, 82417106, 82417106, 155168102, 77108029, 70276544, 112405021, 112405021, 148541522, 176423594],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5457306, 5457306, 2260484, 2260484, 3004687, 4848368, 4848368, 4848368, 2486036, 4848368, 4848368, 4848368, 2486036, 5196246, 5715821, 3501692, 3501692, 2596437, 2159223]⟩,
⟨51440,88801224266,17398153806,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 161159551, 161159551, 123777129, 78730321, 78730321, 78730321, 148226932, 78730321, 78730321, 78730321, 148226932, 73658735, 67883344, 111155610, 111155610, 148252794, 175818840],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5905356, 5905356, 2386216, 2386216, 3164391, 5083976, 5083976, 5083976, 2601678, 5083976, 5083976, 5083976, 2601678, 5446463, 5928482, 3545153, 3545153, 2601247, 2166531]⟩,
⟨59598,87220456650,23149498052,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 199750313, 199750313, 153416426, 86755313, 86755313, 86755313, 159648657, 86755313, 86755313, 86755313, 159648657, 86755313, 70956709, 114422486, 117519154, 148623581, 176479734],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5338469, 5338469, 1877359, 1877359, 2515219, 4590239, 4590239, 4590239, 2411388, 4590239, 4590239, 4590239, 2411388, 4590239, 5661652, 3431514, 3339686, 2595070, 2158545]⟩,
⟨49350,86499506211,17908764463,0,0,0,0,[103101968, 103101968, 103101968, 103101968, 103101968, 103101968, 110527979, 110527979, 164585550, 164585550, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 111722803, 111722803, 151487865, 176386033],[3831569, 3831569, 3831569, 3831569, 3831569, 3831569, 3566986, 3566986, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4186985, 3525423, 3525423, 2547350, 2159677]⟩,
⟨29424,124546289149,44544390208,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 167713048, 167713048, 167713048, 202924353, 167713048, 167713048, 167713048, 170456466, 156909447, 137171610, 141310868, 141310868, 156612105, 181944958],[1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 2277033, 2277033, 2277033, 1839006, 2277033, 2277033, 2277033, 2231326, 2457024, 2837756, 2746817, 2746817, 2461978, 2092507]⟩,
⟨50208,86499506211,17908757139,0,0,0,0,[103101968, 103101968, 103101968, 103101968, 103101968, 103101968, 110527979, 110527979, 164585550, 164585550, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 111722803, 111722803, 151487865, 176386033],[3831569, 3831569, 3831569, 3831569, 3831569, 3831569, 3566986, 3566986, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4186985, 3525423, 3525423, 2547350, 2159677]⟩,
⟨47855,120008374953,28719613089,0,0,0,0,[192710331, 192710331, 192710331, 192710331, 192710331, 192710331, 128576992, 128576992, 170456466, 202924353, 182121308, 115841044, 115841044, 115841044, 202924353, 115841044, 115841044, 115841044, 202924353, 108378891, 94745774, 123732022, 123732022, 151493622, 178443228],[1962425, 1962425, 1962425, 1962425, 1962425, 1962425, 3029940, 3029940, 2231326, 1839006, 2090376, 3386692, 3386692, 3386692, 1839006, 3386692, 3386692, 3386692, 1839006, 3641742, 4184967, 3165655, 3165655, 2547254, 2134819]⟩,
⟨66114,100417334887,26636069716,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 202924353, 202924353, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 75340650, 116211106, 121417638, 149152483, 176841574],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4699648, 4699648, 1839006, 1839006, 2247057, 4317490, 4317490, 4317490, 2247057, 4317490, 4317490, 4317490, 2247057, 4317490, 5318557, 3376326, 3230484, 2586258, 2154173]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_2_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_2_0 lg mn ≤ 111177645616758707 := by decide +kernel
theorem cert : Cert pk1_2_2_2_0 ![5000000000000,1490000000000,0,0] 111177645616758707 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_2_0 111177645616758707 ≤ 113596276147026216 := by decide +kernel
end pk1_2_2_2_0_v

namespace pk1_30_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![547110984531,80782910309,4492330613,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,940205077],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,254730302],
![0,0,0,0],
![204810551498,446666487611,64320209827,1744309917],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,993393405310,67609648362,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738245155,108328713556,31520787083,378214378]
  | some i => match i.val with
    | 1 => ![449053936078,133138879075,16603700116,402136946]
    | 3 => ![414342916038,122973432010,18903891314,437540901]
    | 4 => ![414342916038,133138879075,16603700116,437540901]
    | 5 => ![1066035434027,96854439413,16823242648,567994362]
    | 7 => ![1159060988743,96861310114,16829096974,519178721]
    | 9 => ![1046604164656,94996409907,17796694123,578841882]
    | 10 => ![1158657778956,96854439413,16823242648,519382202]
    | 12 => ![1003826429521,96203810832,17362629458,604436555]
    | 13 => ![1180055716111,97238104648,21040211877,509369315]
    | 15 => ![2662206834516,96854439413,16823242648,519382202]
    | 16 => ![3090654373459,129402065092,47517626717,332468804]
    | 17 => ![3350178023327,96854439413,16823242648,519382202]
    | 18 => ![2770086006169,128697717398,43070958341,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133116471247,16599924268,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 89795764, 94869046, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2888926, 2888926, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 10405782, 4434699, 4179753, 2734895, 2239589]⟩,
⟨67524,122952675500,18899741813,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 97423796, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2963209, 2963209, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4456230, 4071709, 2737165, 2239589]⟩,
⟨67524,133116471247,16599924268,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 94869046, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2963209, 2963209, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4456230, 4179753, 2737165, 2239589]⟩,
⟨52162,96837925782,16819487615,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 93976317, 95112885, 142866985, 170204344],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 3302125, 5749057, 5749057, 5749057, 3302125, 6160099, 8535043, 4223454, 4169441, 2712630, 2235527]⟩,
⟨53724,96844795367,16825336810,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 143039771, 143039771, 109860420, 69878406, 69878406, 69878406, 125270416, 69878406, 69878406, 69878406, 125270416, 65377037, 49891467, 95118233, 95119387, 143143811, 170210846],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2708834, 2708834, 3590207, 5747529, 5747529, 5747529, 3122562, 5747529, 5747529, 5747529, 3122562, 6158255, 8133011, 4169215, 4169166, 2706548, 2235418]⟩,
⟨51492,94980198103,17792783929,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 149531125, 149531125, 114846048, 73049593, 73049593, 73049593, 117521059, 73049593, 73049593, 73049593, 117521059, 68343944, 47117639, 93737791, 96194067, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2579950, 2579950, 3416780, 5494975, 5494975, 5494975, 3339632, 5494975, 5494975, 5494975, 3339632, 5886656, 8625862, 4235507, 4123716, 2713900, 2228565]⟩,
⟨54930,96837925782,16819486150,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 125242631, 69859219, 69859219, 69859219, 125242631, 65359085, 49881522, 95112885, 95112885, 143142611, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 3123340, 5749057, 5749057, 5749057, 3123340, 6160099, 8134734, 4169441, 4169441, 2706574, 2235527]⟩,
⟨51440,96187402892,17358782425,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 146619098, 146619098, 112609491, 71626996, 71626996, 71626996, 114573263, 71626996, 71626996, 71626996, 114573263, 67012987, 46062496, 93212681, 95711965, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2630197, 2630197, 3494579, 5608271, 5608271, 5608271, 3426269, 5608271, 5608271, 5608271, 3426269, 6007518, 8825800, 4262041, 4144105, 2716697, 2229618]⟩,
⟨59598,97221528693,21035731777,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 171291032, 171291032, 126717152, 83598281, 83598281, 83598281, 126717152, 83598281, 83598281, 83598281, 126717152, 78289423, 50409317, 95375949, 99796540, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2221242, 2221242, 3082037, 4778086, 4778086, 4778086, 3082037, 4778086, 4778086, 4778086, 3082037, 5114488, 8047603, 4158316, 3971361, 2705176, 2225282]⟩,
⟨49350,96837925782,16819499548,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 86967597, 95112885, 95112885, 147616876, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 4577607, 4169441, 4169441, 2611842, 2235527]⟩,
⟨29424,129380264287,47508983305,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476141, 97535551, 118829110, 129204174, 148891851, 174846331],[1839006, 2231326, 1839006, 1839006, 2231326, 2231326, 1839006, 2231326, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2414262, 4066982, 3302992, 3012798, 2590601, 2178282]⟩,
⟨50208,96837925782,16819492224,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 103936881, 95112885, 95112885, 149664142, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 3796259, 4169441, 4169441, 2577734, 2235527]⟩,
⟨47855,128676031010,43062953670,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 198584240, 198584240, 170456466, 170456466, 170456466, 155883030, 155883030, 155883030, 170456466, 155883030, 155883030, 155883030, 202924353, 145841485, 89628511, 114894039, 124265399, 147937903, 174193702],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1891449, 1891449, 2231326, 2231326, 2231326, 2474125, 2474125, 2474125, 2231326, 2474125, 2474125, 2474125, 1839006, 2647281, 4443151, 3415110, 3150714, 2606494, 2186168]⟩,
⟨75098,108310335995,31514504769,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 170456466, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 59799114, 100048939, 111436986, 144339123, 171731653],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3403286, 3403286, 1839006, 2231326, 2522993, 3924500, 3924500, 3924500, 2522993, 3924500, 3924500, 3924500, 2522993, 3924500, 6755920, 3960687, 3535365, 2680287, 2215918]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_0_0 lg mn ≤ 114138032841000600 := by decide +kernel
theorem cert : Cert pk1_30_10_0_0 ![5000000000000,1490000000000,0,0] 114138032841000600 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_0_0 114138032841000600 ≤ 116657241415183463 := by decide +kernel
end pk1_30_10_0_0_v

namespace pk1_30_10_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![255723686635,31183788036,0,299766193],
![0,0,0,0],
![221562033997,54470569134,2540754656,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1070936328],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11142475815,0,280975255],
![0,0,0,0],
![496111202867,468167319612,64291950640,1663604207],
![5713024633273,0,0,0],
![40459933231833,0,0,0],
![0,992248569341,70152202353,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102342307,93758170020,27961077904,453014541]
  | some i => match i.val with
    | 1 => ![449053924003,135625754035,16040981194,402136946]
    | 3 => ![414342921106,125275580884,18382971452,437540788]
    | 4 => ![414342921106,135003992236,16181670418,437540788]
    | 5 => ![763266007770,94168970012,16040981194,662989102]
    | 7 => ![822603282864,94325972766,16758219547,574199047]
    | 9 => ![749996664230,94168970012,16040981194,662989102]
    | 10 => ![822792562328,91222497761,17441693597,574050208]
    | 12 => ![725767212971,95333908722,16040981194,664317142]
    | 13 => ![850368040205,91071714012,22343519965,554735543]
    | 15 => ![2474361564317,90054184872,17463087644,501832050]
    | 16 => ![3240427333749,138388225956,49469197804,274012940]
    | 17 => ![2045198666102,90054184872,17463087644,501832050]
    | 18 => ![1636237311843,124734969241,35481232529,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135602942229,16037296755,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 53637224, 53637224, 124659915, 124659915, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 88493447, 92045111, 141853527, 169960505],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7554012, 7554012, 3139663, 3139663, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 4500506, 4321039, 2734895, 2239589]⟩,
⟨67524,125254450403,18378906571,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88067359, 94646286, 141750234, 169960505],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7915824, 7915824, 3259996, 3259996, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4522036, 4189601, 2737165, 2239589]⟩,
⟨67524,134981281431,16177963125,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88067359, 92201370, 141750234, 169960505],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7915824, 7915824, 3259996, 3259996, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4522036, 4313143, 2737165, 2239589]⟩,
⟨52162,94152892620,16037353234,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70218104, 70218104, 124659915, 124659915, 85485842, 60899404, 60899404, 60899404, 85485842, 60899404, 60899404, 60899404, 85485842, 56976434, 42835987, 91447104, 92045111, 142569559, 169960505],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5720475, 5720475, 3139663, 3139663, 4665774, 6629012, 6629012, 6629012, 4665774, 6629012, 6629012, 6629012, 4665774, 7100189, 9507488, 4351256, 4321039, 2719164, 2239589]⟩,
⟨53724,94309869870,16754470897,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74307007, 74307007, 129471679, 129471679, 89574744, 63250069, 63250069, 63250069, 89574744, 63250069, 63250069, 63250069, 89574744, 59175676, 44299582, 92175487, 92841725, 142746135, 170641835],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5394834, 5394834, 3006921, 3006921, 4445867, 6376712, 6376712, 6376712, 4445867, 6376712, 6376712, 6376712, 4445867, 6827828, 9185768, 4314451, 4280786, 2715285, 2229086]⟩,
⟨51492,94152892620,16037356204,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69303721, 69245878, 124659915, 124659915, 84571458, 60899404, 60899404, 60899404, 84571458, 60899404, 60899404, 60899404, 84571458, 56976434, 42508690, 91284220, 92045111, 142530072, 169960505],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5799500, 5804753, 3139663, 3139663, 4720181, 6629012, 6629012, 6629012, 4720181, 6629012, 6629012, 6629012, 4720181, 7100189, 9580892, 4359487, 4321039, 2720032, 2239589]⟩,
⟨54930,91206899007,17437836635,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74320055, 74320055, 134056927, 134056927, 89587792, 65490075, 65490075, 65490075, 89587792, 65490075, 65490075, 65490075, 89587792, 61271387, 44304252, 92177811, 93600838, 142746698, 170642220],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5393795, 5393795, 2906184, 2906184, 4445208, 6146645, 6146645, 6146645, 4445208, 6146645, 6146645, 6146645, 4445208, 6586107, 9184803, 4314334, 4242428, 2715273, 2229082]⟩,
⟨51440,95317642093,16037348855,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67634077, 67634077, 124659915, 124659915, 82901814, 60899404, 60899404, 60899404, 82901814, 60899404, 60899404, 60899404, 82901814, 56976434, 41911053, 90986795, 92045111, 142457970, 169960505],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5951118, 5951118, 3139663, 3139663, 4819527, 6629012, 6629012, 6629012, 4819527, 6629012, 6629012, 6629012, 4819527, 7100189, 9720125, 4374516, 4321039, 2721616, 2239589]⟩,
⟨59598,91056139752,22338828151,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76220260, 76220260, 165559493, 165559493, 91487998, 78277981, 78277981, 78277981, 91487998, 78277981, 78277981, 78277981, 91487998, 74860384, 44984417, 92516307, 99045143, 142828757, 170698360],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5257684, 5257684, 2312912, 2312912, 4349190, 5115280, 5115280, 5115280, 4349190, 5115280, 5115280, 5115280, 4349190, 5351794, 9044339, 4297229, 4003139, 2713470, 2228403]⟩,
⟨49350,90038775904,17459240604,0,0,0,0,[116508715, 116508715, 116508715, 116508715, 116508715, 116508715, 107753815, 107753815, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 85041341, 93624600, 93624600, 147661441, 171539994],[3367989, 3367989, 3367989, 3367989, 3367989, 3367989, 3663486, 3663486, 2903031, 2903031, 3832860, 6139443, 6139443, 6139443, 3174080, 6139443, 6139443, 6139443, 3174080, 6578541, 4692222, 4241227, 4241227, 2611100, 2218234]⟩,
⟨29424,138364965401,49460237371,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 121854989, 129172782, 149941101, 175564159],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3796259, 3218233, 3013488, 2573120, 2169608]⟩,
⟨50208,90038775904,17459233281,0,0,0,0,[116508715, 116508715, 116508715, 116508715, 116508715, 116508715, 107753815, 107753815, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 74455742, 93624600, 93624600, 146384337, 171539994],[3367989, 3367989, 3367989, 3367989, 3367989, 3367989, 3663486, 3663486, 2903031, 2903031, 3832860, 6139443, 6139443, 6139443, 3174080, 6139443, 6139443, 6139443, 3174080, 6578541, 5382989, 4241227, 4241227, 2635355, 2218234]⟩,
⟨47855,124713926580,35474460765,0,0,0,0,[202924353, 202924353, 203277204, 203277204, 203277204, 202924353, 130374146, 130374146, 202924353, 170456466, 145641883, 124612549, 124612549, 124612549, 145641883, 124612549, 124612549, 124612549, 145641883, 116585358, 64368424, 102163083, 113636788, 145167349, 172298271],[1839006, 1839006, 1836099, 1836099, 1836099, 1839006, 2987094, 2987094, 1839006, 2231326, 2651666, 3140990, 3140990, 3140990, 2651666, 3140990, 3140990, 3140990, 2651666, 3365843, 6261848, 3871276, 3458844, 2662092, 2209071]⟩,
⟨66114,93742159360,27955421021,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88467855, 88467855, 187723117, 187723117, 103735592, 88757137, 88757137, 88757137, 103735592, 88757137, 88757137, 88757137, 103735592, 84882023, 49368359, 94698049, 105284388, 143357659, 171060200],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4501799, 4501799, 2022687, 2022687, 3804772, 4487181, 4487181, 4487181, 3804772, 4487181, 4487181, 4487181, 3804772, 4701702, 8223611, 4186985, 3749386, 2701850, 2224031]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_10_0 lg mn ≤ 104158598633658763 := by decide +kernel
theorem cert : Cert pk1_30_10_10_0 ![5000000000000,1490000000000,0,0] 104158598633658763 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_10_0 104158598633658763 ≤ 106577229163926272 := by decide +kernel
end pk1_30_10_10_0_v

namespace pk1_30_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![76108381251,0,0,545711130],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![253209288740,33353808470,0,301982072],
![0,0,0,0],
![605933059700,81308005675,3673694117,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,913143823],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,259131744],
![0,0,0,0],
![204810551498,444689017231,63215542577,1792629611],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,992557301383,69668672624,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102314577,93758170020,27961077961,453015001]
  | some i => match i.val with
    | 1 => ![449053936078,133738681182,16467979348,402136946]
    | 3 => ![414342916038,123528680572,18778252522,437540865]
    | 4 => ![414342916038,132457061314,16757978511,437540865]
    | 5 => ![763266125739,92082403532,16467979358,654460418]
    | 7 => ![825494844054,91972758802,17271871160,571926748]
    | 9 => ![749996763076,92082403532,16467979358,654460418]
    | 10 => ![822792776962,89149770883,17909455125,574050208]
    | 12 => ![725767125904,93289154032,16467979358,664650052]
    | 13 => ![850368014047,88998983887,22781614051,554735543]
    | 15 => ![2491740826921,88065355264,17641878932,538341082]
    | 16 => ![2890347678455,124567304574,48336263432,332468804]
    | 17 => ![2065821416137,88065355264,17641878932,538341082]
    | 18 => ![1751086834472,114641408164,32533345456,314230348]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133716175919,16464225546,140361184,2767682,103142248,3829866,[65488165, 65488165, 65488165, 65488165, 65488165, 65488165, 53637224, 53637224, 135125127, 135125127, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 61759600, 39196622, 89795764, 92582152, 141853527, 169960505],[6146841, 6146841, 6146841, 6146841, 6146841, 6146841, 7554012, 7554012, 2882716, 2882716, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 6409360, 6409360, 4157646, 6529796, 10405782, 4434699, 4293902, 2734895, 2239589]⟩,
⟨67524,123507833865,18774123430,129511539,3006045,95169554,4167044,[61159676, 61159676, 61159676, 61159676, 61159676, 61159676, 51245306, 51245306, 150624139, 150624139, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 95148100, 141750234, 169960505],[6598992, 6598992, 6598992, 6598992, 6598992, 6598992, 7915824, 7915824, 2561740, 2561740, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4456230, 4167952, 2737165, 2239589]⟩,
⟨67524,132434764243,16754177601,129511539,3006045,95169554,4167044,[61159676, 61159676, 61159676, 61159676, 61159676, 61159676, 51245306, 51245306, 137070655, 137070655, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 92904245, 141750234, 169960505],[6598992, 6598992, 6598992, 6598992, 6598992, 6598992, 7915824, 7915824, 2839974, 2839974, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4456230, 4277627, 2737165, 2239589]⟩,
⟨52162,92066665091,16464282034,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70044838, 70044838, 135125127, 135125127, 103781636, 66011901, 66011901, 66011901, 111799405, 66011901, 66011901, 66011901, 111799405, 61759600, 45069613, 92582152, 92582152, 142562077, 169960505],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5734274, 5734274, 2882716, 2882716, 3802825, 6098424, 6098424, 6098424, 3522758, 6098424, 6098424, 6098424, 3522758, 6529796, 9026744, 4293902, 4293902, 2719329, 2239589]⟩,
⟨53724,91957038172,17268039070,0,0,0,0,[102939879, 102939879, 102939879, 102939879, 102939879, 102939879, 74333001, 74333001, 140518225, 140518225, 107923758, 68646562, 68646562, 68646562, 116087568, 68646562, 68646562, 68646562, 116087568, 64224544, 46604531, 93475009, 93475009, 142747257, 170642603],[3838424, 3838424, 3838424, 3838424, 3838424, 3838424, 5392764, 5392764, 2764231, 2764231, 3657574, 5859176, 5859176, 5859176, 3379786, 5859176, 5859176, 5859176, 3379786, 6276625, 8723090, 4248786, 4248786, 2715260, 2229077]⟩,
⟨51492,92066665091,16464285005,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69130455, 69130455, 135125127, 135125127, 103781636, 66011901, 66011901, 66011901, 110885022, 66011901, 66011901, 66011901, 110885022, 61759600, 44742316, 92555671, 92582152, 142522590, 169960505],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5815234, 5815234, 2882716, 2882716, 3802825, 6098424, 6098424, 6098424, 3554566, 6098424, 6098424, 6098424, 3554566, 6529796, 9094336, 4295240, 4293902, 2720196, 2239589]⟩,
⟨54930,89134508831,17905522178,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74146789, 74146789, 144795607, 144795607, 111208963, 70736168, 70736168, 70736168, 115901356, 70736168, 70736168, 70736168, 115901356, 66179544, 46537878, 93449263, 94183154, 142739216, 170637102],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5407594, 5407594, 2670259, 2670259, 3543297, 5679216, 5679216, 5679216, 3385002, 5679216, 5679216, 5679216, 3385002, 6083201, 8735720, 4250087, 4213003, 2715437, 2229143]⟩,
⟨51440,93273219562,16464277655,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67460811, 67460811, 135125127, 135125127, 103781636, 66011901, 66011901, 66011901, 109215378, 66011901, 66011901, 66011901, 109215378, 61759600, 44144678, 92258247, 92582152, 142450487, 169960505],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5966852, 5966852, 2882716, 2882716, 3802825, 6098424, 6098424, 6098424, 3612645, 6098424, 6098424, 6098424, 3612645, 6529796, 9217758, 4310269, 4293902, 2721780, 2239589]⟩,
⟨59598,88983746330,22776851071,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76046994, 76046994, 177481638, 177481638, 117801561, 77716456, 77716456, 77716456, 117801561, 77716456, 77716456, 77716456, 117801561, 77716456, 47218043, 93787758, 99594508, 142821275, 170693241],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5269675, 5269675, 2146439, 2146439, 3331775, 5154140, 5154140, 5154140, 3331775, 5154140, 5154140, 5154140, 3331775, 5154140, 8606837, 4232982, 3979906, 2713634, 2228465]⟩,
⟨49350,88050269369,17638002849,0,0,0,0,[109204806, 109204806, 109204806, 109204806, 109204806, 109204806, 108857027, 108857027, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 87703635, 93885965, 93885965, 147705676, 171264318],[3613013, 3613013, 3613013, 3613013, 3613013, 3613013, 3625110, 3625110, 2709696, 2709696, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 4540415, 4228020, 4228020, 2610363, 2221565]⟩,
⟨29424,124546289149,48327487037,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 97535551, 118829110, 127977255, 148891851, 174846331],[1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 4066982, 3302992, 3046740, 2590601, 2178282]⟩,
⟨50208,88050269369,17637995525,0,0,0,0,[109204806, 109204806, 109204806, 109204806, 109204806, 109204806, 108857027, 108857027, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 77198042, 93885965, 93885965, 146438224, 171264318],[3613013, 3613013, 3613013, 3613013, 3613013, 3613013, 3625110, 3625110, 2709696, 2709696, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 5190017, 4228020, 4228020, 2634171, 2221565]⟩,
⟨47855,114622005143,32527052559,0,0,0,0,[180586600, 180586600, 180586600, 180586600, 180586600, 180586600, 138115118, 138115118, 202924353, 202924353, 179869685, 118664255, 118664255, 118664255, 170456466, 118664255, 118664255, 118664255, 179869685, 111020238, 69434896, 104844348, 110425450, 145501636, 172526968],[2108920, 2108920, 2108920, 2108920, 2108920, 2108920, 2817027, 2817027, 1839006, 1839006, 2117583, 3307610, 3307610, 3307610, 2231326, 3307610, 3307610, 3307610, 2117583, 3549862, 5787589, 3764693, 3570552, 2654747, 2206308]⟩,
⟨66114,93742159360,27955421078,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88294589, 88294589, 170456466, 202924353, 130049156, 85796482, 85796482, 85796482, 130049156, 85796482, 85796482, 85796482, 130049156, 85796482, 51601984, 95969500, 105347176, 143350177, 171055081],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4510554, 4510554, 2231326, 1839006, 2994234, 4647290, 4647290, 4647290, 2994234, 4647290, 4647290, 4647290, 2994234, 4647290, 7859600, 4133213, 3747202, 2702014, 2224093]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_2_0 lg mn ≤ 105406832587752681 := by decide +kernel
theorem cert : Cert pk1_30_10_2_0 ![5000000000000,1490000000000,0,0] 105406832587752681 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_2_0 105406832587752681 ≤ 107825463118020190 := by decide +kernel
end pk1_30_10_2_0_v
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

namespace pk1_30_10_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![162739958828,55818301660,2214774746,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1158432145],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11608964953,0,284270508],
![0,0,0,0],
![496111202867,467750231437,66222421628,1512425457],
![5785123525760,0,0,0],
![40387834339346,0,0,0],
![0,993056460839,67984992427,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738252022,108328713556,31520787083,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,133138879075,16603700001,402136946]
    | 3 => ![414342921106,122973432010,18903891314,437540901]
    | 4 => ![414342921106,133138879075,16603700001,437540901]
    | 5 => ![1066035403761,96854439413,16823242533,571088405]
    | 7 => ![1159060988087,96861310114,16829096997,519178232]
    | 9 => ![1046604164656,94996409907,17796694102,581935925]
    | 10 => ![1158657785005,96854439413,16823242533,519381988]
    | 12 => ![1003826429521,96203810832,17362629343,605816135]
    | 13 => ![1180055724398,97238104648,21040211814,509368825]
    | 15 => ![2755277208850,96854439413,16823242533,519381988]
    | 16 => ![3443248417497,143134160423,49795177488,332468804]
    | 17 => ![3068686453247,96854439413,16823242533,519381988]
    | 18 => ![2728419699474,128123065295,44140422138,276492840]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133116471247,16599924153,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 89378482, 94452163, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 4072647, 4072647, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 4455785, 4199410, 2734895, 2239589]⟩,
⟨67524,122952675500,18899741813,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88952394, 97006913, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4477315, 4089339, 2737165, 2239589]⟩,
⟨67524,133116471247,16599924153,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88952394, 94452163, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4477315, 4199410, 2737165, 2239589]⟩,
⟨52162,96837925782,16819487500,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 93559035, 94696002, 142866985, 170204344],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 3053919, 3053919, 4304459, 6464554, 6464554, 6464554, 4304459, 6464554, 6464554, 6464554, 4304459, 6920120, 8978901, 4244540, 4187089, 2712630, 2235527]⟩,
⟨53724,96844795367,16825336833,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 94700951, 94702504, 143143811, 170210846],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 3052818, 3052818, 4042049, 6462583, 6462583, 6462583, 4014201, 6462583, 6462583, 6462583, 4014201, 6918049, 8535252, 4186862, 4186797, 2706548, 2235418]⟩,
⟨51492,94980198103,17792783908,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65585187, 65585187, 65585187, 91034230, 65585187, 65585187, 65585187, 91034230, 61360372, 44821994, 93320509, 95777184, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 3026977, 3026977, 4372119, 6137174, 6137174, 6137174, 4372119, 6137174, 6137174, 6137174, 4372119, 6575843, 9077882, 4256593, 4141347, 2713900, 2228565]⟩,
⟨54930,96837925782,16819486035,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 94696002, 94696002, 143142611, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 4015376, 6464554, 6464554, 6464554, 4015376, 6920120, 8537136, 4187089, 4187089, 2706574, 2235527]⟩,
⟨51440,96187402892,17358782310,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 92795400, 95295082, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 3143698, 3143698, 4521072, 6282989, 6282989, 6282989, 4521072, 6282989, 6282989, 6282989, 4521072, 6729357, 9298719, 4283127, 4161736, 2716697, 2229618]⟩,
⟨59598,97221528693,21035731714,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 94958668, 99379657, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2738663, 2738663, 3953016, 5258018, 5258018, 5258018, 3953016, 5258018, 5258018, 5258018, 3953016, 5633847, 8440916, 4175963, 3988992, 2705176, 2225282]⟩,
⟨49350,96837925782,16819499433,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 86967597, 94696002, 94696002, 147893835, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 4577607, 4187089, 4187089, 2607228, 2235527]⟩,
⟨29424,143110128919,49786164101,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 122740024, 131316895, 149941101, 175564159],[2231326, 1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3796259, 3193442, 2966382, 2573120, 2169608]⟩,
⟨50208,96837925782,16819492109,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 94698049, 94696002, 94696002, 148826479, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 4186985, 4187089, 4187089, 2591690, 2235527]⟩,
⟨47855,128101472256,44132243738,0,0,0,0,[201546986, 201546986, 201546986, 201546986, 201546986, 201546986, 170456466, 170456466, 202924353, 202924353, 170456466, 151923667, 151923667, 151923667, 170456466, 151923667, 151923667, 151923667, 202924353, 142137171, 86305138, 113965291, 125036336, 147813912, 174108876],[1855649, 1855649, 1855649, 1855649, 1855649, 1855649, 2231326, 2231326, 1839006, 1839006, 2231326, 2540089, 2540089, 2540089, 2231326, 2540089, 2540089, 2540089, 1839006, 2728664, 4617025, 3447417, 3129119, 2608559, 2187193]⟩,
⟨75098,108310335995,31514504769,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 178763593, 178763593, 126462980, 108202901, 108202901, 108202901, 126462980, 108202901, 108202901, 108202901, 126462980, 103442051, 57503469, 99631658, 111020103, 144339123, 171731653],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3403286, 3403286, 2130948, 2130948, 3089157, 3647864, 3647864, 3647864, 3089157, 3647864, 3647864, 3647864, 3089157, 3817187, 7032357, 3978334, 3549867, 2680287, 2215918]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_8_0 lg mn ≤ 112887811595098746 := by decide +kernel
theorem cert : Cert pk1_30_10_8_0 ![5000000000000,1490000000000,0,0] 112887811595098746 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_8_0 112887811595098746 ≤ 115407020169281609 := by decide +kernel
end pk1_30_10_8_0_v

namespace pk1_30_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,89024330],
![0,0,0,0],
![0,72435041819,608762390,225970001],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1198991746],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11873831924,0,289307265],
![0,0,0,0],
![557589259608,468677341387,66418081603,1487396872],
![5667459206038,0,0,0],
![40505498659068,0,0,0],
![0,992023630751,67878892658,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2147657839737,121179747881,34927795005,326039576]
  | some i => match i.val with
    | 1 => ![449053924003,126437083143,18120151961,402137230]
    | 3 => ![414342917028,116769448218,20307700779,437540770]
    | 4 => ![414342917028,126437083143,18120151961,437540976]
    | 5 => ![1380180865694,105739794135,18235437949,538620009]
    | 7 => ![1510947868519,105763286668,18249948552,477101419]
    | 9 => ![1354109258888,103731871354,20655888988,553174305]
    | 10 => ![1509746511832,105744241752,18235437949,477606310]
    | 12 => ![1289632427342,103146193665,20346444284,589167939]
    | 13 => ![1520035165734,105907372244,19207942247,474028096]
    | 15 => ![3656234968650,105739794135,18235437949,477606310]
    | 16 => ![3656234999420,153500568449,52051955257,332468804]
    | 17 => ![2968263779840,105739794135,18235437949,477606310]
    | 18 => ![3093512434727,144010410421,48539313098,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,126415763983,18116129773,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 99795937, 99795937, 76044245, 76044245, 96502299, 55331001, 55331001, 55331001, 99795937, 55331001, 55331001, 55331001, 99795937, 52915264, 36900977, 87934118, 94570004, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 3971387, 3971387, 5269865, 5269865, 4110680, 7312136, 7312136, 7312136, 3971387, 7312136, 7312136, 7312136, 3971387, 7657110, 11067780, 4528769, 4193455, 2734895, 2239589]⟩,
⟨67524,116749699509,20303323237,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 96104749, 96104749, 73231569, 73231569, 96104749, 53284454, 53284454, 53284454, 96104749, 53284454, 53284454, 53284454, 96104749, 50958068, 36044806, 87508030, 96999646, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 4127493, 4127493, 5480482, 5480482, 4127493, 7604389, 7604389, 7604389, 4127493, 7604389, 7604389, 7604389, 4127493, 7961102, 11334972, 4550299, 4089647, 2737165, 2239589]⟩,
⟨67524,126415763983,18116129773,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 96104749, 96104749, 73231569, 73231569, 96104749, 52934134, 53284454, 53284454, 96104749, 53284454, 53284454, 53284454, 96104749, 50401825, 36044806, 87508030, 94570004, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 4127493, 4127493, 5480482, 5480482, 4127493, 7654416, 7604389, 7604389, 4127493, 7604389, 7604389, 7604389, 4127493, 8048784, 11334972, 4550299, 4193455, 2737165, 2239589]⟩,
⟨52162,105721837130,18231453512,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 112519542, 112519542, 111837808, 111837808, 97096318, 61759600, 61759600, 61759600, 116275838, 61759600, 61759600, 61759600, 116275838, 57781219, 47796436, 93356426, 94698049, 143168014, 170088549],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 3497708, 3497708, 3521423, 3521423, 4085558, 6529796, 6529796, 6529796, 3374513, 6529796, 6529796, 6529796, 3374513, 6996609, 8497238, 4254778, 4186985, 2706016, 2237456]⟩,
⟨53724,105745325847,18245957579,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 112609078, 112609078, 122434012, 122434012, 97171086, 61807157, 61807157, 61807157, 116365374, 61807157, 61807157, 61807157, 116365374, 57825712, 51021891, 94714165, 94714165, 143557151, 170104666],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3494594, 3494594, 3202014, 3202014, 4082396, 6524911, 6524911, 6524911, 3372005, 6524911, 6524911, 6524911, 3372005, 6990882, 7951041, 4186304, 4186304, 2697467, 2237187]⟩,
⟨51492,103714240524,20651514334,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 125087484, 125087484, 109725192, 109725192, 109567901, 69692345, 69692345, 69692345, 131210943, 69692345, 69692345, 69692345, 131210943, 65202958, 47153362, 93036389, 97386368, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 3127686, 3127686, 3594911, 3594911, 3600382, 5764210, 5764210, 5764210, 2968710, 5764210, 5764210, 5764210, 2968710, 6176134, 8619093, 4270949, 4073292, 2707721, 2226240]⟩,
⟨54930,105726284024,18231452048,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519542, 112519542, 122336664, 122336664, 97096318, 61759600, 61759600, 61759600, 116275838, 61759600, 61759600, 61759600, 116275838, 57781219, 50992258, 94698049, 94698049, 143553576, 170088549],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497708, 3497708, 3204741, 3204741, 4085558, 6529796, 6529796, 6529796, 3374513, 6529796, 6529796, 6529796, 3374513, 6996609, 7955712, 4186985, 4186985, 2697546, 2237456]⟩,
⟨51440,103128657975,20342112548,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 123317634, 123317634, 104500552, 104500552, 107973462, 68678177, 68678177, 68678177, 129301554, 68678177, 68678177, 68678177, 129301554, 64254120, 45562996, 92244917, 97042677, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 3177262, 3177262, 3776652, 3776652, 3655845, 5856305, 5856305, 5856305, 3010659, 5856305, 5856305, 5856305, 3010659, 6273588, 8924853, 4310943, 4087827, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759789,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 118520265, 118520265, 123170374, 123170374, 102107231, 64946869, 64946869, 64946869, 122276561, 64946869, 64946869, 64946869, 122276561, 60763173, 51246037, 95073178, 95778179, 143584193, 171168679],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3311643, 3311643, 3181387, 3181387, 3873638, 6202437, 6202437, 6202437, 3206424, 6202437, 6202437, 6202437, 3206424, 6644725, 7915709, 4171120, 4141305, 2696873, 2222720]⟩,
⟨49350,105721837130,18231465445,0,0,0,0,[122313122, 122313122, 122313122, 122313122, 122313122, 122313122, 112519542, 112519542, 126420691, 126420691, 97096318, 61759600, 61759600, 61759600, 116275838, 61759600, 61759600, 61759600, 116275838, 57781219, 103936881, 94698049, 94698049, 149941101, 170088549],[3205400, 3205400, 3205400, 3205400, 3205400, 3205400, 3497708, 3497708, 3090341, 3090341, 4085558, 6529796, 6529796, 6529796, 3374513, 6529796, 6529796, 6529796, 3374513, 6996609, 3796259, 4186985, 4186985, 2573120, 2237456]⟩,
⟨29424,153474852982,52042575270,0,0,0,0,[250671240, 202924353, 170456466, 202924353, 170456466, 250671240, 202924353, 202924353, 202924353, 202924353, 250671240, 172589273, 170456466, 172589273, 202924353, 172589273, 172589273, 172589273, 202924353, 161471557, 103936881, 121295660, 132256993, 149941101, 175564159],[1445636, 1839006, 2231326, 1839006, 2231326, 1445636, 1839006, 1839006, 1839006, 1839006, 1445636, 2205555, 2231326, 2205555, 1839006, 2205555, 2205555, 2205555, 1839006, 2381018, 3796259, 3233901, 2945728, 2573120, 2169608]⟩,
⟨50208,105721837130,18231458121,0,0,0,0,[122313122, 122313122, 122313122, 122313122, 122313122, 122313122, 112519542, 112519542, 126420691, 126420691, 97096318, 61759600, 61759600, 61759600, 116275838, 61759600, 61759600, 61759600, 116275838, 57781219, 86967597, 94698049, 94698049, 147893835, 170088549],[3205400, 3205400, 3205400, 3205400, 3205400, 3205400, 3497708, 3497708, 3090341, 3090341, 4085558, 6529796, 6529796, 6529796, 3374513, 6529796, 6529796, 6529796, 3374513, 6996609, 4577607, 4186985, 4186985, 2607228, 2237456]⟩,
⟨47855,143986236575,48530420124,0,0,0,0,[202924353, 202924353, 202924353, 229082267, 202924353, 202924353, 214802677, 202924353, 250671240, 202924353, 250671240, 161076999, 161076999, 161076999, 170456466, 161076999, 161076999, 161076999, 146945235, 150700871, 90056941, 114388075, 128355612, 148266550, 174418541],[1839006, 1839006, 1839006, 1623500, 1839006, 1839006, 1741144, 1839006, 1445636, 1839006, 1445636, 2387592, 2387592, 2387592, 2231326, 2387592, 2387592, 2387592, 2623032, 2560462, 4421502, 3432711, 3036142, 2601018, 2183451]⟩,
⟨83394,121159282744,34920915678,0,0,0,0,[174027438, 174027438, 174027438, 174027438, 174027438, 174027438, 167974376, 167974376, 174027438, 174027438, 170456466, 116466845, 116466845, 116466845, 202924353, 116466845, 116466845, 116466845, 170456466, 108964377, 66726784, 102777431, 113237726, 145451874, 172492924],[2188177, 2188177, 2188177, 2188177, 2188177, 2188177, 2272679, 2272679, 2188177, 2188177, 2231326, 3369162, 3369162, 3369162, 1839006, 3369162, 3369162, 3369162, 2231326, 3621376, 6033507, 3845294, 3472726, 2655841, 2206719]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_12_12_0 lg mn ≤ 121672212515343923 := by decide +kernel
theorem cert : Cert pk1_30_12_12_0 ![5000000000000,1490000000000,0,0] 121672212515343923 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_12_12_0 121672212515343923 ≤ 124284296807728230 := by decide +kernel
end pk1_30_12_12_0_v

namespace pk1_30_14_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116279948],
![0,0,0,0],
![132099428964,86380944078,507315420,231014344],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1314534265],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13136798342,0,314528441],
![0,0,0,0],
![638476401635,461622998241,67956487002,1272761036],
![5784887057209,0,0,0],
![40388070807897,0,0,0],
![0,992864080837,67943290685,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738243364,112895156096,30622276116,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,133072165285,16618795862,402136946]
    | 3 => ![414342940797,122911673747,18917865961,437541026]
    | 4 => ![414342940797,133072165285,16618795862,437541026]
    | 5 => ![1066035397987,96762587369,16730835651,571110273]
    | 7 => ![1159061011271,96861311690,16829097114,519178491]
    | 9 => ![1046604164656,94996252304,17796694457,605569892]
    | 10 => ![1158657774096,96854076810,16823242625,519403581]
    | 12 => ![1003826429521,94549689733,17362629142,669296425]
    | 13 => ![1180055715947,97238105871,21040211881,509369085]
    | 15 => ![2489175174198,96762587369,16730835651,522595352]
    | 16 => ![3898796908466,137661639047,51502636815,332468804]
    | 17 => ![3068686453247,96762587369,16730835651,522595352]
    | 18 => ![2654608206884,128697717876,44141638185,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133049768294,16615017561,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 83534094, 83534094, 88243716, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 89375579, 94498480, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 5193562, 5193562, 4781905, 4781905, 4513125, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 4455931, 4197069, 2734895, 2239589]⟩,
⟨67524,122890927269,18913714190,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 88949492, 97051985, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 5462638, 5462638, 4985523, 4985523, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4477462, 4087433, 2737165, 2239589]⟩,
⟨67524,133049768294,16615017561,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46215043, 36044806, 88949492, 94498480, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 5462638, 5462638, 4985523, 4985523, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8796894, 11334972, 4477462, 4197069, 2737165, 2239589]⟩,
⟨52162,96746088659,16727095629,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 100451517, 100451517, 115646145, 115646145, 88821012, 56495963, 56495963, 56495963, 106365904, 56495963, 56495963, 56495963, 106365904, 52856650, 45301282, 93556132, 94622919, 142866985, 170084944],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 3943661, 3943661, 3392151, 3392151, 4483954, 7162029, 7162029, 7162029, 3711765, 7162029, 7162029, 7162029, 3711765, 7665481, 8978901, 4244687, 4190781, 2712630, 2237516]⟩,
⟨53724,96844796943,16825336950,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 116305354, 116305354, 89327312, 56818003, 56818003, 56818003, 106972213, 56818003, 56818003, 56818003, 106972213, 53157945, 47595822, 94698049, 94732055, 143143811, 170194080],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 3922404, 3922404, 3373686, 3373686, 4458370, 7120580, 7120580, 7120580, 3690674, 7120580, 7120580, 7120580, 3690674, 7622455, 8535252, 4186985, 4185547, 2706548, 2235698]⟩,
⟨51492,94980040525,17792784263,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 114815244, 114815244, 94312940, 59989189, 59989189, 59989189, 112942657, 59989189, 59989189, 59989189, 112942657, 56124852, 44821994, 93317607, 95806735, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4455852, 4455852, 3417851, 3417851, 4206445, 6733997, 6733997, 6733997, 3482990, 6733997, 6733997, 6733997, 3482990, 7209793, 9077882, 4256739, 4140097, 2713900, 2228565]⟩,
⟨54930,96837563238,16819486127,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 116266078, 116266078, 89297146, 56798815, 56798815, 56798815, 106936089, 56798815, 56798815, 56798815, 106936089, 53139994, 47585877, 94693099, 94725552, 143142611, 170187578],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3923960, 3923960, 3374786, 3374786, 4459895, 7123050, 7123050, 7123050, 3691931, 7123050, 7123050, 7123050, 3691931, 7625018, 8537136, 4187235, 4185822, 2706574, 2235806]⟩,
⟨51440,94533550495,17358782109,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 110648344, 110648344, 92076383, 58566592, 58566592, 58566592, 110264310, 58566592, 58566592, 58566592, 110264310, 54793895, 43766851, 92792497, 95324632, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4849225, 4849225, 3562799, 3562799, 4319459, 6898080, 6898080, 6898080, 3576157, 6898080, 6898080, 6898080, 3576157, 7388836, 9298719, 4283273, 4160486, 2716697, 2229618]⟩,
⟨59598,97221529916,21035731781,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 127814516, 127814516, 111025445, 70619438, 70619438, 70619438, 132956398, 70619438, 70619438, 70619438, 132956398, 66070331, 48113672, 94955765, 99409208, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 3841388, 3841388, 3051298, 3051298, 3549681, 5688513, 5688513, 5688513, 2930363, 5688513, 5688513, 5688513, 2930363, 6093118, 8440916, 4176086, 3987742, 2705176, 2225282]⟩,
⟨49350,96746088659,16727107562,0,0,0,0,[112242699, 112242699, 112242699, 112242699, 112242699, 112242699, 100451517, 100451517, 115646145, 115646145, 88821012, 56495963, 56495963, 56495963, 106365904, 56495963, 56495963, 56495963, 106365904, 52856650, 80404006, 94622919, 94622919, 147101968, 170084944],[3507338, 3507338, 3507338, 3507338, 3507338, 3507338, 3943661, 3943661, 3392151, 3392151, 4483954, 7162029, 7162029, 7162029, 3711765, 7162029, 7162029, 7162029, 3711765, 7665481, 4968150, 4190781, 4190781, 2620421, 2237516]⟩,
⟨29424,137638496522,51493346061,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202487171, 202487171, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476139, 115173298, 128329113, 133242867, 151296723, 176491587],[2231326, 2231326, 1839006, 1839006, 1839006, 1839006, 1844288, 1844288, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2414262, 3405396, 3036884, 2924069, 2550535, 2158402]⟩,
⟨50208,96746088659,16727100238,0,0,0,0,[112242699, 112242699, 112242699, 112242699, 112242699, 112242699, 100451517, 100451517, 115646145, 115646145, 88821012, 56495963, 56495963, 56495963, 106365904, 56495963, 56495963, 56495963, 106365904, 52856650, 94698049, 94622919, 94622919, 148826479, 170084944],[3507338, 3507338, 3507338, 3507338, 3507338, 3507338, 3943661, 3943661, 3392151, 3392151, 4483954, 7162029, 7162029, 7162029, 3711765, 7162029, 7162029, 7162029, 3711765, 7665481, 4186985, 4190781, 4190781, 2591690, 2237516]⟩,
⟨47855,128676031489,44133459588,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 183837715, 183837715, 170456466, 170456466, 202924353, 146331655, 146331655, 146331655, 202924353, 146331655, 146331655, 146331655, 202924353, 136905381, 84484525, 113056330, 125067237, 147594264, 173958607],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2069636, 2069636, 2231326, 2231326, 1839006, 2636512, 2636512, 2636512, 1839006, 2636512, 2636512, 2636512, 1839006, 2843605, 4725353, 3479036, 3128253, 2612219, 2189009]⟩,
⟨75098,112876036743,30616139760,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 149043756, 149043756, 164896072, 164896072, 160397858, 99809100, 99809100, 99809100, 180017393, 99809100, 99809100, 99809100, 180017393, 95451460, 57503469, 99628755, 110051706, 144339123, 171731653],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 2588070, 2588070, 2323964, 2323964, 2398906, 3970830, 3970830, 3970830, 2115798, 3970830, 3970830, 3970830, 2115798, 4155122, 7032357, 3978457, 3583553, 2680287, 2215918]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_12_0 lg mn ≤ 112073849154792803 := by decide +kernel
theorem cert : Cert pk1_30_14_12_0 ![5000000000000,1490000000000,0,0] 112073849154792803 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_12_0 112073849154792803 ≤ 114593057728975666 := by decide +kernel
end pk1_30_14_12_0_v

namespace pk1_30_14_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116301471],
![0,0,0,0],
![474199226012,110588682919,3139383826,109635740],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1216084318],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8188251686,0,197685415],
![0,0,0,0],
![389446978920,442024517710,65673156614,1593417789],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,993203369183,67648143268,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738245235,116350679802,29942354900,378214378]
  | some i => match i.val with
    | 1 => ![449053936078,133309003136,16565205286,402136946]
    | 3 => ![414342916778,123130919186,18868255870,437540956]
    | 4 => ![414342916778,133309003136,16565205286,437540956]
    | 5 => ![1066035434027,96692756069,16690028296,567994362]
    | 7 => ![1159060984952,96861311690,16829097299,519178721]
    | 9 => ![1046604164656,94996252304,17796694123,605548369]
    | 10 => ![1158657774096,96854076810,16823242648,519382202]
    | 12 => ![1003826429521,94549689733,17362629458,669274902]
    | 13 => ![1180055715947,97238105871,21040211814,509369315]
    | 15 => ![2975616090499,96692756069,16690028296,525013945]
    | 16 => ![3275290903737,128697717876,48870573444,332468804]
    | 17 => ![2975616090499,96692756069,16690028296,525013945]
    | 18 => ![2716521414377,128697717876,41119769344,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133286567672,16561435690,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 116857380, 116857380, 101529546, 54538404, 54538404, 54538404, 121584765, 54538404, 54538404, 54538404, 121584765, 54538404, 39196622, 89795764, 94826291, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 5193562, 5193562, 3358223, 3358223, 3898070, 7425321, 7425321, 7425321, 3225802, 7425321, 7425321, 7425321, 3225802, 7425321, 10405782, 4434699, 4181562, 2734895, 2239589]⟩,
⟨67524,123110137093,18864112158,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 113476249, 113476249, 113396214, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 89369676, 97384217, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 5462638, 5462638, 3464429, 3464429, 3467213, 7650665, 7650665, 7650665, 3161446, 7650665, 7650665, 7650665, 3161446, 7650665, 10645157, 4456230, 4073383, 2737165, 2239589]⟩,
⟨67524,133286567672,16561435690,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 113476249, 113476249, 101529546, 52960399, 52960399, 52960399, 121584765, 52960399, 52960399, 52960399, 121584765, 52960399, 38340451, 89369676, 94826291, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 5462638, 5462638, 3464429, 3464429, 3898070, 7650665, 7650665, 7650665, 3225802, 7650665, 7650665, 7650665, 3225802, 7650665, 10645157, 4456230, 4181562, 2737165, 2239589]⟩,
⟨52162,96676268703,16686294902,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 100095376, 100095376, 133030231, 133030231, 102172707, 64988500, 64988500, 64988500, 122354971, 64988500, 64988500, 64988500, 122354971, 60802124, 47596927, 93976317, 94964928, 142866985, 170099142],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 3958723, 3958723, 2928741, 2928741, 3870869, 6198161, 6198161, 6198161, 3204228, 6198161, 6198161, 6198161, 3204228, 6640232, 8535043, 4223454, 4175698, 2712630, 2237279]⟩,
⟨53724,96844796943,16825337135,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 133963207, 133963207, 102889272, 65444282, 65444282, 65444282, 123213078, 65444282, 65444282, 65444282, 123213078, 61228546, 49891467, 95118233, 95119387, 143143811, 170253602],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 3922404, 3922404, 2908243, 2908243, 3840564, 6151348, 6151348, 6151348, 3180191, 6151348, 6151348, 6151348, 3180191, 6591048, 8133011, 4169215, 4169166, 2706548, 2234706]⟩,
⟨51492,94980040525,17792783929,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 140454562, 140454562, 107874900, 68615468, 68615468, 68615468, 129183522, 68615468, 68615468, 68615468, 129183522, 64195453, 47117639, 93737791, 96194067, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4455852, 4455852, 2765630, 2765630, 3659274, 5861999, 5861999, 5861999, 3013252, 5861999, 5861999, 5861999, 3013252, 6279613, 8625862, 4235507, 4123716, 2713900, 2228565]⟩,
⟨54930,96837563238,16819486150,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 133923931, 133923931, 102859106, 65425095, 65425095, 65425095, 123176954, 65425095, 65425095, 65425095, 123176954, 61210595, 49881522, 95112885, 95112885, 143142611, 170247099],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3923960, 3923960, 2909106, 2909106, 3841840, 6153319, 6153319, 6153319, 3181203, 6153319, 6153319, 6153319, 3181203, 6593119, 8134734, 4169441, 4169441, 2706574, 2234814]⟩,
⟨51440,94533550495,17358782425,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 137542534, 137542534, 105638342, 67192871, 67192871, 67192871, 126505176, 67192871, 67192871, 67192871, 126505176, 62864496, 46062496, 93212681, 95711965, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4849225, 4849225, 2829607, 2829607, 3737073, 5991183, 5991183, 5991183, 3087975, 5991183, 5991183, 5991183, 3087975, 6416314, 8825800, 4262041, 4144105, 2716697, 2229618]⟩,
⟨59598,97221529916,21035731714,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 161137802, 161137802, 124587405, 75204480, 75204480, 75204480, 149197263, 75204480, 75204480, 75204480, 149197263, 74140932, 50409317, 95375949, 99796540, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 3841388, 3841388, 2386579, 2386579, 3141694, 5327981, 5327981, 5327981, 2585512, 5327981, 5327981, 5327981, 2585512, 5408060, 8047603, 4158316, 3971361, 2705176, 2225282]⟩,
⟨49350,96676268703,16686306835,0,0,0,0,[111968932, 111968932, 111968932, 111968932, 111968932, 111968932, 100095376, 100095376, 133030231, 133030231, 102172707, 64988500, 64988500, 64988500, 122354971, 64988500, 64988500, 64988500, 122354971, 60802124, 94698049, 94964928, 94964928, 148549520, 170099142],[3516861, 3516861, 3516861, 3516861, 3516861, 3516861, 3958723, 3958723, 2928741, 2928741, 3870869, 6198161, 6198161, 6198161, 3204228, 6198161, 6198161, 6198161, 3204228, 6640232, 4186985, 4175698, 4175698, 2596304, 2237279]⟩,
⟨29424,128676031489,48861710254,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 183837715, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 102089736, 121095576, 130706849, 149441293, 175222223],[2231326, 1839006, 2231326, 1839006, 1839006, 2231326, 2231326, 2069636, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 2231326, 2414262, 3874378, 3239505, 2979785, 2581447, 2173740]⟩,
⟨50208,96676268703,16686299511,0,0,0,0,[111968932, 111968932, 111968932, 111968932, 111968932, 111968932, 100095376, 100095376, 133030231, 133030231, 102172707, 64988500, 64988500, 64988500, 122354971, 64988500, 64988500, 64988500, 122354971, 60802124, 94698049, 94964928, 94964928, 148549520, 170099142],[3516861, 3516861, 3516861, 3516861, 3516861, 3516861, 3958723, 3958723, 2928741, 2928741, 3870869, 6198161, 6198161, 6198161, 3204228, 6198161, 6198161, 6198161, 3204228, 6640232, 4186985, 4175698, 4175698, 2596304, 2237279]⟩,
⟨47855,128676031489,41112081633,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 183837715, 170456466, 202924353, 202924353, 202924353, 145054114, 145054114, 145054114, 202924353, 145054114, 145054114, 145054114, 202924353, 135710137, 88307302, 114236517, 122098274, 147778505, 174084653],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2069636, 2231326, 1839006, 1839006, 1839006, 2664579, 2664579, 2664579, 1839006, 2664579, 2664579, 2664579, 1839006, 2869864, 4509912, 3437983, 3211418, 2609149, 2187486]⟩,
⟨75098,116330999120,29936328993,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 156939764, 156939764, 198219358, 170456466, 170456466, 92510780, 92510780, 92510780, 202924353, 92510780, 92510780, 92510780, 170456466, 92510780, 59799114, 100048939, 109683871, 144339123, 171731653],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 2456519, 2456519, 1895858, 2231326, 2231326, 4297509, 4297509, 4297509, 1839006, 4297509, 4297509, 4297509, 2231326, 4297509, 6755920, 3960687, 3596348, 2680287, 2215918]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_14_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_4_0 lg mn ≤ 113198596449166666 := by decide +kernel
theorem cert : Cert pk1_30_14_4_0 ![5000000000000,1490000000000,0,0] 113198596449166666 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_4_0 113198596449166666 ≤ 115717805023349529 := by decide +kernel
end pk1_30_14_4_0_v

namespace pk1_30_14_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11880761049,0,257153239],
![0,0,0,0],
![207527754680,68812525280,2315937031,3595228],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1181177024],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11544212802,0,282993074],
![0,0,0,0],
![563048075919,467764051687,66121259344,1524088983],
![5785123525760,0,0,0],
![40387834339346,0,0,0],
![0,993056460839,68033545084,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738252022,115037676346,30200705277,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,133353452280,16555147265,402136946]
    | 3 => ![414342918279,123172066629,18858945168,437540881]
    | 4 => ![414342918279,133353452280,16555147265,437541033]
    | 5 => ![1066035401609,96854473610,16823242533,571088405]
    | 7 => ![1159060988969,96861310114,16829096927,519178374]
    | 9 => ![1046604164656,95262478181,17687904968,581935925]
    | 10 => ![1158657785005,96854473610,16823242533,519381879]
    | 12 => ![1003826429521,95706995354,17362629343,605816135]
    | 13 => ![1180055724398,97238104648,21040211923,509368825]
    | 15 => ![3068686453247,96854473610,16823242533,519381879]
    | 16 => ![3443248417497,143349296796,49694015203,274012940]
    | 17 => ![2755277208850,96854473610,16823242533,519381879]
    | 18 => ![2683168907928,128697717398,42520233201,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133331009595,16551379304,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 90881423, 90881423, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 89378482, 94398237, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6741708, 6741708, 4379841, 4379841, 5199313, 7358097, 7358097, 7358097, 5199313, 7358097, 7358097, 7358097, 5199313, 7701103, 11067780, 4455785, 4202135, 2734895, 2239589]⟩,
⟨67524,123151277852,18854802968,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 88952394, 96956993, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 4550690, 4550690, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 4477315, 4091451, 2737165, 2239589]⟩,
⟨67524,133331009595,16551379304,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50548828, 36044806, 88952394, 94398237, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 4550690, 4550690, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8025611, 11334972, 4477315, 4202135, 2737165, 2239589]⟩,
⟨52162,96837959973,16819487500,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 124055345, 124055345, 98616211, 62726361, 62726361, 62726361, 105193848, 62726361, 62726361, 62726361, 105193848, 58685703, 45301282, 93559035, 94696002, 142866985, 170258270],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4522789, 4522789, 3156598, 3156598, 4021279, 6430501, 6430501, 6430501, 3752535, 6430501, 6430501, 6430501, 3752535, 6884342, 8978901, 4244540, 4187089, 2712630, 2234628]⟩,
⟨53724,96844795367,16825336763,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 128438920, 128438920, 98646377, 62745548, 62745548, 62745548, 112877581, 62745548, 62745548, 62745548, 112877581, 58691117, 47595822, 94700951, 94702504, 143143811, 170264772],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4143080, 4143080, 3033808, 3033808, 4020004, 6428531, 6428531, 6428531, 3485254, 6428531, 6428531, 6428531, 3485254, 6883718, 8535252, 4186862, 4186797, 2706548, 2234520]⟩,
⟨51492,95246223155,17684012446,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 122162573, 122162573, 103071459, 65560191, 65560191, 65560191, 103588855, 65560191, 65560191, 65560191, 103588855, 61336986, 44821994, 93320509, 95656355, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4608556, 4608556, 3209617, 3209617, 3832859, 6139443, 6139443, 6139443, 3810978, 6139443, 6139443, 6139443, 3810978, 6578541, 9077882, 4256593, 4146457, 2713900, 2228565]⟩,
⟨54930,96837959973,16819486035,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 112844277, 62726361, 62726361, 62726361, 112844277, 58685703, 47585877, 94696002, 94696002, 143142611, 170258270],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4144489, 4144489, 3034908, 3034908, 4021279, 6430501, 6430501, 6430501, 3486412, 6430501, 6430501, 6430501, 3486412, 6884342, 8537136, 4187089, 4187089, 2706574, 2234628]⟩,
⟨51440,95690668119,17358782310,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 117995673, 117995673, 100055494, 64494137, 64494137, 64494137, 100055494, 64494137, 64494137, 64494137, 100055494, 60339605, 43766851, 92795400, 95295082, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4818796, 4818796, 3326338, 3326338, 3960410, 6248936, 6248936, 6248936, 3960410, 6248936, 6248936, 6248936, 3960410, 6693579, 9298719, 4283127, 4161736, 2716697, 2229618]⟩,
⟨59598,97221528693,21035731823,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 135161845, 135161845, 114611705, 76546984, 76546984, 76546984, 114611705, 76546984, 76546984, 76546984, 114611705, 71616041, 48113672, 94958668, 99379657, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4069741, 4069741, 2881910, 2881910, 3424932, 5235073, 5235073, 5235073, 3424932, 5235073, 5235073, 5235073, 3424932, 5609143, 8440916, 4175963, 3988992, 2705176, 2225282]⟩,
⟨49350,96837959973,16819499433,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 94698049, 94696002, 94696002, 148826479, 170258270],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801805, 3801805, 3034908, 3034908, 4021279, 6430501, 6430501, 6430501, 3323529, 6430501, 6430501, 6430501, 3323529, 6884342, 4186985, 4187089, 4187089, 2591690, 2234628]⟩,
⟨29424,143325230344,49685018250,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 122740024, 131204537, 149941101, 175564159],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 2414262, 3796259, 3193442, 2968851, 2573120, 2169608]⟩,
⟨50208,96837959973,16819492109,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 86967597, 94696002, 94696002, 147893835, 170258270],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801805, 3801805, 3034908, 3034908, 4021279, 6430501, 6430501, 6430501, 3323529, 6430501, 6430501, 6430501, 3323529, 6884342, 4577607, 4187089, 4187089, 2607228, 2234628]⟩,
⟨47855,128676031010,42512317992,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 197874644, 197874644, 170456466, 202924353, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 170456466, 137479435, 85188993, 113409823, 123236843, 147679255, 174016752],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1900023, 1900023, 2231326, 1839006, 1839006, 2623032, 2623032, 2623032, 1839006, 2623032, 2623032, 2623032, 2231326, 2830993, 4683437, 3466739, 3179525, 2610803, 2188306]⟩,
⟨75098,115018208953,30194637403,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 170456466, 172243401, 146055344, 104256327, 104256327, 104256327, 146055344, 104256327, 104256327, 104256327, 146055344, 99704522, 57503469, 99631658, 109553930, 144339123, 171731653],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3020502, 3020502, 2231326, 2209734, 2642583, 3785147, 3785147, 3785147, 2642583, 3785147, 3785147, 3785147, 2642583, 3975253, 7032357, 3978334, 3600868, 2680287, 2215918]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_8_0 lg mn ≤ 112477468468139235 := by decide +kernel
theorem cert : Cert pk1_30_14_8_0 ![5000000000000,1490000000000,0,0] 112477468468139235 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_8_0 112477468468139235 ≤ 114996677042322098 := by decide +kernel
end pk1_30_14_8_0_v

namespace pk1_30_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,24439842921,0,293879437],
![0,0,0,0],
![932869015756,102670652503,5959739635,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,823343141],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,237568743],
![0,0,0,0],
![0,366917471251,65006180311,1787254987],
![4433643455794,0,0,0],
![39988885977660,0,0,0],
![0,1071223985474,61745912023,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738258942,108819786594,31424170314,378214378]
  | some i => match i.val with
    | 1 => ![449053911388,134077407074,16391333964,402136946]
    | 3 => ![414342921612,123842245765,18707300067,437540901]
    | 4 => ![414342921612,134077407074,16391333964,437540901]
    | 5 => ![1066035413245,96852915262,16823466423,571197792]
    | 7 => ![1159060988507,96861310114,16829097266,519178675]
    | 9 => ![1046604164656,95646953776,17796694049,626250216]
    | 10 => ![1158657778299,96854076810,16823242728,519426274]
    | 12 => ![1003826429521,96854125571,17362629148,605984946]
    | 13 => ![1180055738880,97238122575,21040211899,508578566]
    | 15 => ![2794668586329,96852915262,16823466423,519416370]
    | 16 => ![3415237079109,129749662101,45300777660,274012940]
    | 17 => ![3169230543599,96852915262,16823466423,519416370]
    | 18 => ![2904146379584,128697717398,39426393391,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134054846787,16387592613,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 149947395, 149947395, 115165761, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 97024883, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2573015, 2573015, 3405659, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4366723, 4088579, 2831419, 2312176]⟩,
⟨67524,123821348121,18703182501,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 165484602, 165484602, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 99597154, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2314159, 2314159, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4392491, 3979794, 2833689, 2312176]⟩,
⟨67524,134054846787,16387592613,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 149947395, 149947395, 115165761, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 97024883, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2573015, 2573015, 3405659, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4392491, 4088579, 2833689, 2312176]⟩,
⟨52162,96836401879,16819711354,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 96144418, 97504839, 138473479, 166083616],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7787382, 4125816, 4068281, 2809154, 2304179]⟩,
⟨53724,96844795367,16825337102,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152884231, 152884231, 117421372, 74687653, 74687653, 74687653, 140615717, 74687653, 74687653, 74687653, 140615717, 69876485, 54354662, 97511093, 97511093, 138750305, 166089870],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2524086, 2524086, 3342425, 5364519, 5364519, 5364519, 2762090, 5364519, 5364519, 5364519, 2762090, 5747682, 7451560, 4068017, 4068017, 2803072, 2304075]⟩,
⟨51492,95630636294,17792783855,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159375586, 159375586, 122407000, 77858839, 77858839, 77858839, 144103467, 77858839, 77858839, 77858839, 144103467, 72843392, 51580834, 94698049, 94698049, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2415938, 2415938, 3202770, 5144287, 5144287, 5144287, 2685465, 5144287, 5144287, 5144287, 2685465, 5511397, 7862934, 4186985, 4186985, 2810424, 2300106]⟩,
⟨54930,96837563238,16819486230,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152844955, 152844955, 117391207, 74668465, 74668465, 74668465, 140579593, 74668465, 74668465, 74668465, 140579593, 69858533, 54344716, 97504591, 97504591, 138749105, 166083367],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2524740, 2524740, 3343270, 5366047, 5366047, 5366047, 2762883, 5366047, 5366047, 5366047, 2762883, 5749119, 7452980, 4068292, 4068292, 2803099, 2304184]⟩,
⟨51440,96837611991,17358782115,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 156463559, 156463559, 120170443, 76436242, 76436242, 76436242, 141155671, 76436242, 76436242, 76436242, 141155671, 71512435, 50525691, 95230480, 97507712, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2464453, 2464453, 3265419, 5242737, 5242737, 5242737, 2750227, 5242737, 5242737, 5242737, 2750227, 5617394, 8029259, 4164468, 4068160, 2813221, 2301557]⟩,
⟨59598,97221546617,21035731799,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181135492, 181135492, 139119506, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82788871, 54872511, 97819535, 98401235, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2102288, 2102288, 2794961, 4765979, 4765979, 4765979, 2517167, 4765979, 4765979, 4765979, 2517167, 4826247, 7377609, 4054972, 4030371, 2801700, 2295580]⟩,
⟨49350,96836401879,16819723286,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807108, 103807108, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 94698049, 97504839, 97504839, 143617550, 166083616],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801748, 3801748, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 4186985, 4068281, 4068281, 2696140, 2304179]⟩,
⟨29424,129727804832,45292494363,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 168000249, 168000249, 168000249, 202924353, 168000249, 168000249, 168000249, 202924353, 157178147, 110004802, 129133695, 129133695, 145464239, 171150287],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 2272248, 2272248, 2272248, 1839006, 2272248, 2272248, 2272248, 1839006, 2452548, 3585184, 3014346, 3014346, 2655569, 2222943]⟩,
⟨50208,96836401879,16819715963,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807108, 103807108, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 103936881, 97504839, 97504839, 144732172, 166083616],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801748, 3801748, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 3796259, 4068281, 4068281, 2671652, 2304179]⟩,
⟨47855,128676031010,39418980759,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 233855893, 148747643, 148747643, 148747643, 202924353, 148747643, 148747643, 148747643, 170456466, 139165740, 97398397, 122609201, 122609201, 143943334, 170109784],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1584172, 2593003, 2593003, 2593003, 1839006, 2593003, 2593003, 2593003, 2231326, 2793945, 4072783, 3197106, 3197106, 2688983, 2237102]⟩,
⟨75098,108801329262,31417903696,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 202924353, 179532217, 98141933, 98141933, 98141933, 179532217, 98141933, 98141933, 98141933, 170456466, 98141933, 64262309, 103412288, 113721383, 139945617, 167374808],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3403286, 3403286, 1839006, 1839006, 2121661, 4041337, 4041337, 4041337, 2121661, 4041337, 4041337, 4041337, 2231326, 4041337, 6272747, 3818445, 3455902, 2776812, 2282668]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_0_0 lg mn ≤ 113629465531330303 := by decide +kernel
theorem cert : Cert pk1_30_18_0_0 ![5000000000000,1490000000000,0,0] 113629465531330303 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_0_0 113629465531330303 ≤ 116148674105513166 := by decide +kernel
end pk1_30_18_0_0_v

namespace pk1_30_18_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,23360090489,0,293879437],
![0,0,0,0],
![932869015756,103751646552,5959513063,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,823312964],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,237571273],
![0,0,0,0],
![0,316374631078,55783516614,2232274759],
![3201887860683,0,0,0],
![39520873415654,0,0,0],
![0,1145438298343,66648959282,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738259200,108328713556,31520787083,378214378]
  | some i => match i.val with
    | 1 => ![449053911388,134948183345,16194298989,402136946]
    | 3 => ![414342921612,124648340421,18524900599,437540901]
    | 4 => ![414342921612,134948183345,16194298989,437540901]
    | 5 => ![1066035413245,96851639147,16823692844,566251720]
    | 7 => ![1159060988507,96861310114,16829096920,519178867]
    | 9 => ![1046604164656,96726303941,17796694203,578179003]
    | 10 => ![1158657778299,96854418217,16823242664,519474185]
    | 12 => ![1003826429521,97933841385,17362629474,604436555]
    | 13 => ![1180055716111,97238159730,21040211814,508578566]
    | 15 => ![3169230543599,96851639147,16823692844,519451676]
    | 16 => ![3480441292579,130959803387,46050448844,274012940]
    | 17 => ![2794668586329,96851639147,16823692844,519451676]
    | 18 => ![2909618845154,128697717398,39489519769,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134925481606,16190589645,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 148624017, 148624017, 114149352, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 86562480, 86562485, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2595063, 2595063, 3441015, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4601712, 4601712, 2942546, 2395757]⟩,
⟨67524,124627311831,18520812662,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 164259412, 164259412, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 89151011, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2334571, 2334571, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4601712, 4467279, 2944815, 2395757]⟩,
⟨67524,134925481606,16190589645,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 148624017, 148624017, 114149352, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 86562485, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2595063, 2595063, 3441015, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4601712, 4601712, 2944815, 2395757]⟩,
⟨52162,96835125971,16819937737,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 87261528, 87261533, 133415305, 161285953],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7787382, 4562755, 4562755, 2920281, 2384110]⟩,
⟨53724,96844795367,16825336756,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152882711, 152882711, 117420205, 74686910, 74686910, 74686910, 140614319, 74686910, 74686910, 74686910, 140614319, 69875790, 54354662, 87267530, 87267535, 133692131, 161291955],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2524111, 2524111, 3342457, 5364578, 5364578, 5364578, 2762120, 5364578, 5364578, 5364578, 2762120, 5747737, 7451560, 4562452, 4562451, 2914199, 2384010]⟩,
⟨51492,96709811125,17792784009,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159374066, 159374066, 122405833, 77858096, 77858096, 77858096, 144103467, 77858096, 77858096, 77858096, 144103467, 72842698, 51580834, 86967597, 88342215, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2415963, 2415963, 3202803, 5144338, 5144338, 5144338, 2685465, 5144338, 5144338, 5144338, 2685465, 5511452, 7862934, 4577607, 4508148, 2921551, 2383687]⟩,
⟨54930,96837904589,16819486166,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152843435, 152843435, 117390039, 74667723, 74667723, 74667723, 140578195, 74667723, 74667723, 74667723, 140578195, 69857839, 54344716, 87261028, 87261033, 133690931, 161285453],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2524766, 2524766, 3343302, 5366107, 5366107, 5366107, 2762914, 5366107, 5366107, 5366107, 2762914, 5749182, 7452980, 4562780, 4562780, 2914225, 2384119]⟩,
⟨51440,97917152411,17358782441,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 156462039, 146945235, 120169276, 76435499, 76435499, 76435499, 141155671, 76435499, 76435499, 76435499, 141155671, 71511740, 50525691, 87860108, 87860113, 133230183, 161224265],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2464478, 2623032, 3265452, 5242788, 5242788, 5242788, 2750227, 5242788, 5242788, 5242788, 2750227, 5617450, 8029259, 4532509, 4532508, 2924348, 2385138]⟩,
⟨59598,97221583766,21035731714,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181133972, 181133972, 139118338, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82788176, 54872511, 88168004, 91944688, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2102306, 2102306, 2794987, 4765979, 4765979, 4765979, 2517167, 4765979, 4765979, 4765979, 2517167, 4826288, 7377609, 4516950, 4326113, 2912826, 2379161]⟩,
⟨49350,96835125971,16819949670,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 103808506, 103808506, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 103936881, 87261528, 87261533, 139673998, 161285953],[3486240, 3486240, 3486240, 3486240, 3486240, 3486240, 3801689, 3801689, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 3796259, 4562755, 4562755, 2782779, 2384110]⟩,
⟨29424,130937749537,46042043767,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476141, 111613107, 119722769, 119722773, 140600100, 166266278],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2414262, 3529239, 3277959, 3277959, 2762433, 2301136]⟩,
⟨50208,96835125971,16819942346,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 103808506, 103808506, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 94698049, 87261528, 87261533, 138559376, 161285953],[3486240, 3486240, 3486240, 3486240, 3486240, 3486240, 3801689, 3801689, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 4186985, 4562755, 4562755, 2807267, 2384110]⟩,
⟨47855,128676031010,39482096882,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 148953789, 148953789, 148953789, 170456466, 148953789, 148953789, 148953789, 170456466, 139358606, 97533379, 112435751, 112435755, 138901445, 165104170],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 2589569, 2589569, 2589569, 2231326, 2589569, 2589569, 2589569, 2231326, 2789708, 4067074, 3500623, 3500623, 2799752, 2320497]⟩,
⟨75098,108310335995,31514504769,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 202924353, 179532217, 98141933, 98141933, 98141933, 170456466, 98141933, 98141933, 98141933, 170456466, 98141933, 64262309, 101815467, 103585134, 134887443, 162358053],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3403286, 3403286, 1839006, 1839006, 2121661, 4041337, 4041337, 4041337, 2231326, 4041337, 4041337, 4041337, 2231326, 4041337, 6272747, 3885978, 3811135, 2887938, 2366249]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_16_0 lg mn ≤ 111744916720769564 := by decide +kernel
theorem cert : Cert pk1_30_18_16_0 ![5000000000000,1490000000000,0,0] 111744916720769564 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_16_0 111744916720769564 ≤ 114264125294952427 := by decide +kernel
end pk1_30_18_16_0_v

namespace pk1_30_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80919287153,0,0,535400940],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![248398382838,35177076704,0,309424410],
![0,0,0,0],
![991691090925,101724665469,5103110246,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,748292919],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,237566246],
![0,0,0,0],
![0,365711151802,62479062575,1894099514],
![4433643455794,0,0,0],
![39988885977660,0,0,0],
![0,1071057687068,64780833275,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102369577,95082947346,27699234002,453014303]
  | some i => match i.val with
    | 1 => ![449053911388,132535808938,16740160096,402136946]
    | 3 => ![414342921612,122415158169,19030215000,437540770]
    | 4 => ![414342921612,130895070813,17111418637,437540770]
    | 5 => ![763265959145,90802335219,16740160096,664233082]
    | 7 => ![822603311478,89591671225,17791607031,574199157]
    | 9 => ![749996634997,90498821610,16795619186,659198941]
    | 10 => ![822792695960,87512733632,18278931408,574050598]
    | 12 => ![725767119142,91985777033,16740160096,664233082]
    | 13 => ![850368143758,87235712609,23154321565,563527207]
    | 15 => ![2526993607220,87061626601,17680095723,578913434]
    | 16 => ![3284945503477,124567304574,46906851574,332468804]
    | 17 => ![2100418898999,87061626601,17680095723,578913434]
    | 18 => ![1827117648732,110140026717,30150841873,332468804]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132513499075,16736362080,140361184,2767682,103142248,3829866,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 53637224, 53637224, 146540690, 146540690, 112549259, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 93654092, 137460021, 165603660],[6091506, 6091506, 6091506, 6091506, 6091506, 6091506, 7554012, 7554012, 2631920, 2631920, 3496675, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4366723, 4239737, 2831419, 2312176]⟩,
⟨67524,122394492347,19026044978,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 161904067, 161904067, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96197584, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7915824, 7915824, 2373812, 2373812, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4392491, 4123567, 2833689, 2312176]⟩,
⟨67524,130873027478,17107560312,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 149031368, 149031368, 114462202, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 94066437, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7915824, 7915824, 2588276, 2588276, 3430132, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4392491, 4218901, 2833689, 2312176]⟩,
⟨52162,90786804717,16736418559,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69713321, 69713321, 146540690, 146540690, 112549259, 71588669, 71588669, 71588669, 134781212, 71588669, 71588669, 71588669, 134781212, 66977129, 49414143, 93654092, 93654092, 138154254, 165603660],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5762305, 5762305, 2631920, 2631920, 3496675, 5611323, 5611323, 5611323, 2890272, 5611323, 5611323, 5611323, 2890272, 6010774, 8215681, 4239737, 4239737, 2816167, 2312176]⟩,
⟨53724,89576337389,17787690513,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73802224, 73802224, 153594572, 153594572, 117966932, 75034664, 75034664, 75034664, 141269042, 75034664, 75034664, 75034664, 141269042, 70201143, 50877737, 94821901, 94821901, 138330830, 166270077],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5435035, 5435035, 2512252, 2512252, 3327143, 5339733, 5339733, 5339733, 2747736, 5339733, 5339733, 5339733, 2747736, 5721826, 7973765, 4181747, 4181747, 2812288, 2301073]⟩,
⟨51492,90483340413,16791871611,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68798938, 68798938, 146912750, 146912750, 112835017, 71770430, 71770430, 71770430, 135123416, 71770430, 71770430, 71770430, 135123416, 67147181, 49086846, 93715688, 93715688, 138114767, 165665257],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5845339, 5845339, 2623746, 2623746, 3486734, 5596847, 5596847, 5596847, 2882754, 5596847, 5596847, 5596847, 2882754, 5995332, 8272367, 4236624, 4236624, 2817035, 2311149]⟩,
⟨54930,87497737508,18274938442,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73815272, 73815272, 146945235, 156863902, 120477912, 76631812, 76631812, 76631812, 142152246, 76631812, 76631812, 76631812, 142152246, 71695407, 50882408, 95363157, 94825810, 138331394, 166270462],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5433996, 5433996, 2623032, 2457783, 3256807, 5229203, 5229203, 5229203, 2728333, 5229203, 5229203, 5229203, 2728333, 5602822, 7973028, 4158857, 4181582, 2812276, 2301067]⟩,
⟨51440,91970054288,16736414180,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66983255, 67129293, 146540690, 146540690, 112549259, 71588669, 71588669, 71588669, 134781212, 71588669, 71588669, 71588669, 134781212, 66977129, 48489208, 93654092, 93654092, 138042665, 165603660],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 6010218, 5996956, 2631920, 2631920, 3496675, 5611323, 5611323, 5611323, 2890272, 5611323, 5611323, 5611323, 2890272, 6010774, 8375875, 4239737, 4239737, 2818619, 2312176]⟩,
⟨59598,87220761485,23149498041,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75715477, 75715477, 189571612, 189571612, 144052452, 78746791, 78746791, 78746791, 144052452, 78746791, 78746791, 78746791, 144052452, 78746791, 51562573, 95102284, 95102284, 138413452, 166326602],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5292617, 5292617, 2000351, 2000351, 2686586, 5082836, 5082836, 5082836, 2686586, 5082836, 5082836, 5082836, 2686586, 5082836, 7865812, 4169889, 4169889, 2810473, 2300131]⟩,
⟨49350,87046703756,17676213432,0,0,0,0,[105379413, 105379413, 105379413, 105379413, 105379413, 105379413, 109092838, 109092838, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 92917701, 94698049, 94698049, 143402759, 166647617],[3746080, 3746080, 3746080, 3746080, 3746080, 3746080, 3616907, 3616907, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 4276947, 4186985, 4186985, 2700859, 2294783]⟩,
⟨29424,124546289149,46898307379,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476141, 111613107, 127159289, 127159289, 145658274, 171283033],[1839006, 2231326, 1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2414262, 3529239, 3069652, 3069652, 2651306, 2221338]⟩,
⟨50208,87046703756,17676206108,0,0,0,0,[105379413, 105379413, 105379413, 105379413, 105379413, 105379413, 109092838, 109092838, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 82395941, 94698049, 94698049, 142133357, 166647617],[3746080, 3746080, 3746080, 3746080, 3746080, 3746080, 3616907, 3616907, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 4849627, 4186985, 4186985, 2728747, 2294783]⟩,
⟨47855,110121354919,30144936001,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 143022848, 143022848, 170456466, 202924353, 170456466, 115540608, 115540608, 115540608, 202924353, 115540608, 115540608, 115540608, 202924353, 108097808, 75654779, 108548915, 108548915, 141320066, 168315116],[2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2709206, 2709206, 2231326, 1839006, 2231326, 3395107, 3395107, 3395107, 1839006, 3395107, 3395107, 3395107, 1839006, 3651520, 5296818, 3635828, 3635828, 2746615, 2267002]⟩,
⟨66114,95066721483,27693619655,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 87963072, 87963072, 202924353, 170456466, 156300046, 85441983, 85441983, 85441983, 156300046, 85441983, 85441983, 85441983, 156300046, 85441983, 55946514, 98459233, 105825991, 138942355, 166688442],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4527306, 4527306, 1839006, 2231326, 2467177, 4668383, 4668383, 4668383, 2467177, 4668383, 4668383, 4668383, 2467177, 4668383, 7232746, 4027918, 3730546, 2798853, 2294103]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_2_0 lg mn ≤ 104884069488690546 := by decide +kernel
theorem cert : Cert pk1_30_18_2_0 ![5000000000000,1490000000000,0,0] 104884069488690546 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_2_0 104884069488690546 ≤ 107302700018958055 := by decide +kernel
end pk1_30_18_2_0_v

namespace pk1_30_22_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10414331664,0,257153239],
![0,0,0,0],
![939825673375,121605447074,4492335163,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,976931275],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8942223479,65586486,247996694],
![0,0,0,0],
![8078746161,310926760226,57185558231,2105026628],
![3298577125807,0,0,0],
![39520873415654,0,0,0],
![0,1145438298342,66648959282,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738259200,108328713556,31520787124,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,134950172968,16193848787,402136946]
    | 3 => ![414342918279,124650182252,18524483839,437540843]
    | 4 => ![414342918279,134950172968,16193848787,437540843]
    | 5 => ![1066035397987,96854106255,16823242641,566251720]
    | 7 => ![1159060988969,96861310114,16829097285,519178177]
    | 9 => ![1046604164656,96728771049,17796694189,578179003]
    | 10 => ![1158657774096,96854106255,16823242641,519382273]
    | 12 => ![1003826429521,97173423452,17362629451,604436555]
    | 13 => ![1180055715947,97238145421,21040211873,508578566]
    | 15 => ![2891357805069,96854106255,16823242641,519382273]
    | 16 => ![3585209341005,133750086436,47517626710,274012940]
    | 17 => ![3265919808724,96854106255,16823242641,519382273]
    | 18 => ![2902541746664,128697717398,39671170176,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134927470905,16190139516,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 138778087, 138778087, 106587284, 62731061, 62731061, 62731061, 127641562, 62731061, 62731061, 62731061, 128046256, 62731061, 41274909, 86562480, 86562485, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6741708, 6741708, 2802462, 2802462, 3704064, 6430019, 6430019, 6430019, 3056143, 6430019, 6430019, 6430019, 3044807, 6430019, 9874559, 4601712, 4601712, 2942546, 2395757]⟩,
⟨67524,124629153364,18520395970,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 154413706, 154413706, 118596084, 61423510, 61423510, 61423510, 134683050, 61423510, 61423510, 61423510, 134683050, 61423510, 40418738, 86562480, 89151048, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 2498604, 2498604, 3309519, 6568561, 6568561, 6568561, 2892429, 6568561, 6568561, 6568561, 2892429, 6568561, 10085601, 4601712, 4467277, 2944815, 2395757]⟩,
⟨67524,134927470905,16190139516,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 138778087, 138778087, 106587284, 61423510, 61423510, 61423510, 127641562, 61423510, 61423510, 61423510, 128046256, 61423510, 40418738, 86562480, 86562485, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 2802462, 2802462, 3704064, 6568561, 6568561, 6568561, 3056143, 6568561, 6568561, 6568561, 3044807, 6568561, 10085601, 4601712, 4601712, 2944815, 2395757]⟩,
⟨52162,96837592678,16819487608,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 143000525, 143000525, 109830291, 69859219, 69859219, 69859219, 131525163, 69859219, 69859219, 69859219, 131929857, 65560191, 49675214, 87261528, 87261533, 133415305, 161285953],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4522789, 4522789, 2709696, 2709696, 3591255, 5749057, 5749057, 5749057, 2961806, 5749057, 5749057, 5749057, 2952915, 6139443, 8170465, 4562755, 4562755, 2920281, 2384110]⟩,
⟨53724,96844795367,16825337121,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 143039801, 143039801, 109860456, 69878406, 69878406, 69878406, 131561287, 69878406, 69878406, 69878406, 131965981, 65578142, 51969754, 87268031, 87268035, 133692131, 161292456],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4143080, 4143080, 2708833, 2708833, 3590206, 5747529, 5747529, 5747529, 2961013, 5747529, 5747529, 5747529, 2952122, 6137813, 7801627, 4562426, 4562426, 2914199, 2384002]⟩,
⟨51492,96712277832,17792783995,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 149531156, 149531156, 114846084, 73049593, 73049593, 73049593, 137531731, 73049593, 73049593, 73049593, 137936424, 68545050, 49195926, 86967597, 88342715, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4608556, 4608556, 2579950, 2579950, 3416779, 5494975, 5494975, 5494975, 2829844, 5494975, 5494975, 5494975, 2820953, 5868394, 8253475, 4577607, 4508122, 2921551, 2383687]⟩,
⟨54930,96837592678,16819486143,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 143000525, 143000525, 109830291, 69859219, 69859219, 69859219, 131525163, 69859219, 69859219, 69859219, 131929857, 65560191, 51959809, 87261528, 87261533, 133690931, 161285953],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4144489, 4144489, 2709696, 2709696, 3591255, 5749057, 5749057, 5749057, 2961806, 5749057, 5749057, 5749057, 2952915, 6139443, 7803195, 4562755, 4562755, 2914225, 2384110]⟩,
⟨51440,97156858004,17358782418,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 146619128, 146619128, 112609527, 71626996, 71626996, 71626996, 134853384, 71626996, 71626996, 71626996, 135258078, 67214092, 48140783, 87860608, 87860613, 133230183, 161224265],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4818796, 4818796, 2630196, 2630196, 3494578, 5608271, 5608271, 5608271, 2888686, 5608271, 5608271, 5608271, 2879795, 5989256, 8436220, 4532483, 4532483, 2924348, 2385138]⟩,
⟨59598,97221569460,21035731773,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 171291062, 171291062, 131558590, 79855182, 79855182, 79855182, 157545472, 79855182, 79855182, 79855182, 157950165, 78490528, 52487604, 88162218, 91945188, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4069741, 4069741, 2221241, 2221241, 2961072, 5006131, 5006131, 5006131, 2446428, 5006131, 5006131, 5006131, 2439686, 5100571, 7719997, 4517243, 4326088, 2912826, 2379161]⟩,
⟨49350,96837592678,16819499541,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98633704, 98633704, 143000525, 143000525, 109830291, 69859219, 69859219, 69859219, 131525163, 69859219, 69859219, 69859219, 131929857, 65560191, 94698049, 87261528, 87261533, 138847104, 161285953],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4020540, 4020540, 2709696, 2709696, 3591255, 5749057, 5749057, 5749057, 2961806, 5749057, 5749057, 5749057, 2952915, 6139443, 4186985, 4562755, 4562755, 2800946, 2384110]⟩,
⟨29424,133727579321,47508983298,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 205600895, 170456466, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159677247, 111812375, 121352817, 121352822, 140911869, 166479570],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1816954, 2231326, 2231326, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2410912, 3522307, 3232299, 3232299, 2755583, 2297583]⟩,
⟨50208,96837592678,16819492217,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98633704, 98633704, 143000525, 143000525, 109830291, 69859219, 69859219, 69859219, 131525163, 69859219, 69859219, 69859219, 131929857, 65560191, 103936881, 87261528, 87261533, 139961726, 161285953],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4020540, 4020540, 2709696, 2709696, 3591255, 5749057, 5749057, 5749057, 2961806, 5749057, 5749057, 5749057, 2952915, 6139443, 3796259, 4562755, 4562755, 2776458, 2384110]⟩,
⟨47855,128676031010,39663717781,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 194601392, 194601392, 202924353, 202924353, 202924353, 144740623, 144740623, 144740623, 170456466, 144740623, 144740623, 144740623, 202924353, 135617946, 94973910, 112638004, 112638009, 138880385, 165089762],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1939575, 1939575, 1839006, 1839006, 1839006, 2671467, 2671467, 2671467, 2231326, 2671467, 2671467, 2671467, 1839006, 2871889, 4175319, 3493587, 3493587, 2800214, 2320737]⟩,
⟨75098,108310335995,31514504810,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 202924353, 202924353, 185560659, 94195359, 94195359, 94195359, 170456466, 94195359, 94195359, 94195359, 170456466, 94195359, 61877401, 101815467, 103585634, 134887443, 162358053],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3020502, 3020502, 1839006, 1839006, 2048817, 4212386, 4212386, 4212386, 2231326, 4212386, 4212386, 4212386, 2231326, 4212386, 6517697, 3885978, 3811114, 2887938, 2366249]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_22_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_22_16_0 lg mn ≤ 111223406724434964 := by decide +kernel
theorem cert : Cert pk1_30_22_16_0 ![5000000000000,1490000000000,0,0] 111223406724434964 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_22_16_0 111223406724434964 ≤ 113742615298617827 := by decide +kernel
end pk1_30_22_16_0_v

namespace pk1_30_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11257423334,0,228611133],
![0,0,0,0],
![445849082445,85725440422,3080135367,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047347386],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,254730303],
![0,0,0,0],
![204810551498,388399744965,60926615975,1912644708],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1069666723027,67717367328,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2147657839737,121179747881,34927795156,326039576]
  | some i => match i.val with
    | 1 => ![449053924003,129712315198,17379047226,402137103]
    | 3 => ![414342919659,119801394698,19621645607,437540780]
    | 4 => ![414342919659,129712315198,17379047226,437540780]
    | 5 => ![1380180865694,105744515068,18235437682,524693522]
    | 7 => ![1510947868519,105763286668,18249948359,477101402]
    | 9 => ![1354109285683,105944582338,20655888715,535643274]
    | 10 => ![1509746511832,105744515068,18235437682,477508044]
    | 12 => ![1289632445769,106561294884,20346444291,562722740]
    | 13 => ![1520035165734,105907372244,19207941942,474028096]
    | 15 => ![3367172804280,105744515068,18235437682,477508044]
    | 16 => ![3128528660896,132511832635,46500802497,274012940]
    | 17 => ![3563164594317,105744515068,18235437682,477508044]
    | 18 => ![3713128096982,138942925796,49169972170,332468804]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129690463995,17375145427,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 112171962, 112171962, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62733167, 39196622, 84937980, 90392575, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 3509799, 3509799, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 6409360, 6409360, 4157646, 6429802, 10405782, 4698372, 4404542, 2831419, 2312176]⟩,
⟨67524,119781153467,19617379511,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 92883359, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 3607639, 3607639, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4728715, 4278682, 2833689, 2312176]⟩,
⟨67524,129690463995,17375145427,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 90392575, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 3607639, 3607639, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4728715, 4404542, 2833689, 2312176]⟩,
⟨52162,105726557296,18231453245,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 125830878, 69859219, 69859219, 69859219, 125830878, 65359085, 50092081, 91343741, 91343741, 138774508, 166554826],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 3106863, 5749057, 5749057, 5749057, 3106863, 6160099, 8098266, 4356479, 4356479, 2802540, 2296329]⟩,
⟨53724,105745325847,18245957386,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 143097829, 143097829, 109905022, 69906776, 69906776, 69906776, 131614656, 69906776, 69906776, 69906776, 131614656, 65403579, 53317536, 91359858, 91359858, 139163645, 166570942],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2707558, 2707558, 3588655, 5745269, 5745269, 5745269, 2959840, 5745269, 5745269, 5745269, 2959840, 6155529, 7599665, 4355665, 4355665, 2793991, 2296060]⟩,
⟨51492,105926592066,20651514061,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 145852910, 145852910, 122301837, 77791963, 77791963, 77791963, 124034295, 77791963, 77791963, 77791963, 124034295, 72780825, 49449007, 91044509, 94032060, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2647030, 2647030, 3205716, 5148915, 5148915, 5148915, 3157188, 5148915, 5148915, 5148915, 3157188, 5516379, 8209643, 4371600, 4220638, 2804245, 2296900]⟩,
⟨54930,105726557296,18231451781,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 53287903, 91343741, 91343741, 139160070, 166554826],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 7603896, 4356479, 4356479, 2794070, 2296329]⟩,
⟨51440,106543204431,20342112555,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 140628270, 140628270, 119591226, 76777796, 76777796, 76777796, 119591226, 76777796, 76777796, 76777796, 119591226, 71831987, 47858641, 90097255, 93688370, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2761814, 2761814, 3281644, 5219100, 5219100, 5219100, 3281644, 5219100, 5219100, 5219100, 3281644, 5591945, 8485451, 4419465, 4238005, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759485,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 149524756, 149524756, 114841167, 73046488, 73046488, 73046488, 135468169, 73046488, 73046488, 73046488, 135468169, 68341039, 53541682, 92423871, 92423871, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2580056, 2580056, 3416950, 5495222, 5495222, 5495222, 2875180, 5495222, 5495222, 5495222, 2875180, 5886920, 7567656, 4301900, 4301900, 2793397, 2291272]⟩,
⟨49350,105726557296,18231465178,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 99102608, 91343741, 91343741, 144687403, 166554826],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 4000709, 4356479, 4356479, 2672636, 2296329]⟩,
⟨29424,132489526667,46492324262,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 194588145, 170456466, 170456466, 202924353, 170456466, 162495639, 162495639, 162495639, 202924353, 162495639, 162495639, 162495639, 170456466, 152028129, 93216283, 117113183, 122737195, 143977245, 170132984],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1939735, 2231326, 2231326, 1839006, 2231326, 2363956, 2363956, 2363956, 1839006, 2363956, 2363956, 2363956, 2231326, 2538349, 4261859, 3351057, 3193521, 2688238, 2236716]⟩,
⟨50208,105726557296,18231457854,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 103936881, 91343741, 91343741, 145270636, 166554826],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 3796259, 4356479, 4356479, 2659822, 2296329]⟩,
⟨47855,138919575133,49160976750,0,0,0,0,[170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 146945235, 170456466, 202924353, 250671240, 146945235, 171243530, 171243530, 171243530, 146945235, 171243530, 171243530, 171243530, 250671240, 160212505, 107635831, 125701758, 125701758, 145716898, 171323140],[2231326, 2231326, 2231326, 1839006, 1839006, 1839006, 2623032, 2231326, 1839006, 1445636, 2623032, 2221816, 2221816, 2221816, 2623032, 2221816, 2221816, 2221816, 1445636, 2401994, 3667590, 3110480, 3110480, 2650018, 2220854]⟩,
⟨83394,121159282744,34920915829,0,0,0,0,[174027438, 174027438, 174027438, 174027438, 174027438, 174027438, 147994104, 147994104, 202924353, 202924353, 178717358, 117904038, 117904038, 117904038, 170456466, 117904038, 117904038, 117904038, 178717358, 116542244, 69022429, 102702835, 109883419, 141058368, 168136079],[2188177, 2188177, 2188177, 2188177, 2188177, 2188177, 2605557, 2605557, 1839006, 1839006, 2131507, 3328905, 3328905, 3328905, 2231326, 3328905, 3328905, 3328905, 2131507, 3367050, 5825044, 3848449, 3589407, 2752365, 2269985]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_24_0_0 lg mn ≤ 121963794354792300 := by decide +kernel
theorem cert : Cert pk1_30_24_0_0 ![5000000000000,1490000000000,0,0] 121963794354792300 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_24_0_0 121963794354792300 ≤ 124575878647176607 := by decide +kernel
end pk1_30_24_0_0_v

namespace pk1_30_26_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![547110984531,80784383107,4492061854,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,940163646],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,254733501],
![0,0,0,0],
![204810551498,390476817453,60889627698,1914509799],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1070564614439,67211478399,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738258942,108328713556,31520787279,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,133552984310,16509997945,402136946]
    | 3 => ![414342916038,123356777337,18817149662,437540901]
    | 4 => ![414342916038,133552984310,16509997945,437540901]
    | 5 => ![1066035404417,96852630986,16823511422,581331191]
    | 7 => ![1159060988743,96861310114,16829097247,519178539]
    | 9 => ![1046604164656,94996675656,17796694109,594314362]
    | 10 => ![1158657778956,96854119569,16823242594,519447746]
    | 12 => ![1003826429521,96203810832,17362629180,622894444]
    | 13 => ![1180055738880,97238104648,21040212014,508578566]
    | 15 => ![2975616090499,96852630986,16823511422,519423437]
    | 16 => ![3350178023327,129400592293,47517895491,332468804]
    | 17 => ![2975616090499,96852630986,16823511422,519423437]
    | 18 => ![2770079419730,128697717398,43071132577,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133530509212,16506237318,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 84937980, 90954450, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2888926, 2888926, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 10405782, 4698372, 4376150, 2831419, 2312176]⟩,
⟨67524,123335958554,18813014252,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 93516931, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2963209, 2963209, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4728715, 4246667, 2833689, 2312176]⟩,
⟨67524,133530509212,16506237318,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 90954450, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2963209, 2963209, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4728715, 4376150, 2833689, 2312176]⟩,
⟨52162,96836117649,16819756345,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 89941372, 91302660, 138473479, 165951869],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 3302125, 5749057, 5749057, 5749057, 3302125, 6160099, 8535043, 4427342, 4358555, 2809154, 2306374]⟩,
⟨53724,96844795367,16825337083,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 143037968, 143037968, 109859036, 69869305, 69877526, 69877526, 125270416, 69877526, 69877526, 69877526, 125270416, 65376213, 49891467, 91308047, 91308864, 138750305, 165958073],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2708873, 2708873, 3590255, 5748253, 5747599, 5747599, 3122562, 5747599, 5747599, 5747599, 3122562, 6158339, 8133011, 4358283, 4358242, 2803072, 2306271]⟩,
⟨51492,94980463808,17792783915,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 149529322, 149529322, 114844664, 73048712, 73048712, 73048712, 117521059, 73048712, 73048712, 73048712, 117521059, 68343120, 47117639, 89655899, 92383543, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2579980, 2579980, 3416828, 5495045, 5495045, 5495045, 3339632, 5495045, 5495045, 5495045, 3339632, 5886731, 8625862, 4441767, 4303938, 2810424, 2300106]⟩,
⟨54930,96837605990,16819486096,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 142998692, 142998692, 109828870, 69858338, 69858338, 69858338, 125242631, 69858338, 69858338, 69858338, 125242631, 65358261, 49881522, 91302123, 91302361, 138749105, 165951571],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2709736, 2709736, 3591304, 5749137, 5749137, 5749137, 3123340, 5749137, 5749137, 5749137, 3123340, 6160183, 8134734, 4358582, 4358570, 2803099, 2306379]⟩,
⟨51440,96187402892,17358782147,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 146617295, 146617295, 112608106, 71626115, 71626115, 71626115, 114573263, 71626115, 71626115, 71626115, 114573263, 67012163, 46062496, 89027434, 91901441, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2630237, 2630237, 3494628, 5608341, 5608341, 5608341, 3426269, 5608341, 5608341, 5608341, 3426269, 6007592, 8825800, 4473523, 4328299, 2813221, 2301557]⟩,
⟨59598,97221528693,21035731914,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 171289229, 171289229, 126717152, 83598281, 83598281, 83598281, 126717152, 83598281, 83598281, 83598281, 126717152, 78288599, 50409317, 91616489, 95986017, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2221264, 2221264, 3082037, 4778086, 4778086, 4778086, 3082037, 4778086, 4778086, 4778086, 3082037, 5114545, 8047603, 4342697, 4132515, 2801700, 2295580]⟩,
⟨49350,96836117649,16819768278,0,0,0,0,[112854638, 112854638, 112854638, 112854638, 112854638, 112854638, 103807386, 103807386, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 94698049, 91302660, 91302660, 144156014, 165951869],[3486052, 3486052, 3486052, 3486052, 3486052, 3486052, 3801736, 3801736, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 4186985, 4358555, 4358555, 2684310, 2306374]⟩,
⟨29424,129378791728,47509252035,0,0,0,0,[204463469, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 103936881, 123498588, 125393949, 145270636, 171017837],[1826325, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3796259, 3172193, 3119102, 2659822, 2224543]⟩,
⟨50208,96836117649,16819760954,0,0,0,0,[112854638, 112854638, 112854638, 112854638, 112854638, 112854638, 103807386, 103807386, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 94698049, 91302660, 91302660, 144156014, 165951869],[3486052, 3486052, 3486052, 3486052, 3486052, 3486052, 3801736, 3801736, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 4186985, 4358555, 4358555, 2684310, 2306374]⟩,
⟨47855,128676031010,43063127878,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 198583771, 198583771, 202924353, 202924353, 170456466, 155882721, 155882721, 155882721, 202924353, 155882721, 155882721, 155882721, 236284936, 145841196, 89628343, 114976134, 120455069, 143544377, 169836844],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1891454, 1891454, 1839006, 1839006, 2231326, 2474130, 2474130, 2474130, 1839006, 2474130, 2474130, 2474130, 1564160, 2647287, 4443159, 3412255, 3257447, 2697748, 2241649]⟩,
⟨75098,108310335995,31514504965,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 216204438, 202924353, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 59799114, 97209242, 107626463, 139945617, 167374808],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3403286, 3403286, 1729596, 1839006, 2522993, 3924500, 3924500, 3924500, 2522993, 3924500, 3924500, 3924500, 2522993, 3924500, 6755920, 4080783, 3667916, 2776812, 2282668]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_26_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_0_0 lg mn ≤ 112545565730851976 := by decide +kernel
theorem cert : Cert pk1_30_26_0_0 ![5000000000000,1490000000000,0,0] 112545565730851976 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_0_0 112545565730851976 ≤ 115064774305034839 := by decide +kernel
end pk1_30_26_0_0_v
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

namespace pk1_30_26_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![255723686635,34664095605,0,299766193],
![0,0,0,0],
![221562033997,53803552225,2061911867,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1018142241],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757954,0,274481866],
![0,0,0,0],
![496111202867,412390995091,58298247802,1972840553],
![4098754113262,0,0,0],
![40597793174252,0,0,0],
![0,1070152460418,72018709794,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102326356,93758170020,27961078003,453014303]
  | some i => match i.val with
    | 1 => ![449053924003,132605915367,16724296433,402136946]
    | 3 => ![414342935622,122480057064,19015530359,437540788]
    | 4 => ![414342935622,130984886396,17091095857,437540788]
    | 5 => ![763266007770,90875916399,16724296478,695969964]
    | 7 => ![822603282864,89776397804,17751285576,574199774]
    | 9 => ![749996645107,90646722563,16766173975,690582298]
    | 10 => ![822792578197,87742113082,18227076880,574050315]
    | 12 => ![725767212971,92061741095,16724296478,695969964]
    | 13 => ![850368040205,87235398046,23154321509,554735543]
    | 15 => ![2498944537686,87240890991,17941930200,554626137]
    | 16 => ![2865865360348,145991811768,53529053078,332468804]
    | 17 => ![2074369753571,87240890991,17941930200,554626137]
    | 18 => ![1618236109676,124065629434,35636237034,276045662]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132583594115,16720500995,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 53637224, 53637224, 124692537, 124692537, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 82195337, 85615209, 137460021, 165603660],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7554012, 7554012, 3138749, 3138749, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 4861563, 4658076, 2831419, 2312176]⟩,
⟨67524,122459380699,19011362723,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 81685385, 88160011, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7915824, 7915824, 3259996, 3259996, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4891906, 4517354, 2833689, 2312176]⟩,
⟨67524,130962828471,17087240834,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 81685385, 86022602, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7915824, 7915824, 3259996, 3259996, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4891906, 4633836, 2833689, 2312176]⟩,
⟨52162,90860373945,16720557518,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70218104, 70218104, 126031668, 126031668, 85485842, 61569539, 61569539, 61569539, 85485842, 61569539, 61569539, 61569539, 85485842, 57603401, 42835987, 85615209, 85615209, 138176053, 165603660],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5720475, 5720475, 3101238, 3101238, 4665774, 6551718, 6551718, 6551718, 4665774, 6551718, 6551718, 6551718, 4665774, 7019495, 9507488, 4658076, 4658076, 2815688, 2312176]⟩,
⟨53724,89761033960,17747375609,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74307007, 74307007, 132921467, 132921467, 89574744, 64935375, 64935375, 64935375, 89574744, 64935375, 64935375, 64935375, 89574744, 60752419, 44299582, 86602096, 86755854, 138352629, 166284990],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5394834, 5394834, 2931130, 2931130, 4445867, 6203617, 6203617, 6203617, 4445867, 6203617, 6203617, 6203617, 4445867, 6645965, 9185768, 4599355, 4590206, 2811809, 2300825]⟩,
⟨51492,90631217340,16762431182,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69303721, 69303721, 126312613, 126312613, 84571458, 61706788, 61706788, 61706788, 84571458, 61706788, 61706788, 61706788, 84571458, 57731808, 42508690, 85535405, 85661721, 138136566, 165650172],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5799500, 5799500, 3093369, 3093369, 4720181, 6535887, 6535887, 6535887, 4720181, 6535887, 6535887, 6535887, 4720181, 7002968, 9580892, 4662825, 4655309, 2816556, 2311401]⟩,
⟨54930,87727079696,18223092337,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74320055, 74320055, 136113426, 136113426, 89587792, 66494726, 66494726, 64940125, 89587792, 66494726, 66494726, 66494726, 89587792, 62211321, 44304252, 86604878, 87284300, 138353192, 166285375],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5393795, 5393795, 2861004, 2861004, 4445208, 6054580, 6054580, 6203129, 4445208, 6054580, 6054580, 6054580, 4445208, 6483400, 9184803, 4599190, 4561604, 2811797, 2300818]⟩,
⟨51440,92046006010,16720553139,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67634077, 67634077, 126031668, 126031668, 82901814, 61569539, 61569539, 61569539, 82901814, 61569539, 61569539, 61569539, 82901814, 57603401, 41911053, 85179440, 85615209, 138064464, 165603660],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5951118, 5951118, 3101238, 3101238, 4819527, 6551718, 6551718, 6551718, 4819527, 6551718, 6551718, 6551718, 4819527, 7019495, 9720125, 4684005, 4658076, 2818140, 2312176]⟩,
⟨59598,87220446973,23149497985,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76220260, 76220260, 165559493, 165559493, 91487998, 78277981, 78277981, 78277981, 91487998, 78277981, 78277981, 78277981, 91487998, 74860384, 44984417, 87009998, 92756836, 138435251, 166341515],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5257684, 5257684, 2312912, 2312912, 4349190, 5115280, 5115280, 5115280, 4349190, 5115280, 5115280, 5115280, 4349190, 5351794, 9044339, 4575465, 4285075, 2809994, 2299883]⟩,
⟨49350,87225939025,17938005375,0,0,0,0,[106062707, 106062707, 106062707, 106062707, 106062707, 106062707, 110708457, 110708457, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 85647697, 86967597, 86967597, 143341089, 166956047],[3722312, 3722312, 3722312, 3722312, 3722312, 3722312, 3560708, 3560708, 2903031, 2903031, 3832860, 6139443, 6139443, 6139443, 3174080, 6139443, 6139443, 6139443, 3174080, 6578541, 4656143, 4577607, 4577607, 2702214, 2289644]⟩,
⟨29424,145967316055,53519433145,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 182192815, 182192815, 182192815, 202924353, 182192815, 182192815, 170456466, 202924353, 170456466, 94698049, 116620442, 126493097, 144432973, 170444762],[2231326, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2089512, 2089512, 2089512, 1839006, 2089512, 2089512, 2231326, 1839006, 2231326, 4186985, 3364860, 3088313, 2678226, 2231521]⟩,
⟨50208,87225939025,17937998051,0,0,0,0,[106062707, 106062707, 106062707, 106062707, 106062707, 106062707, 110708457, 110708457, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 75175267, 86967597, 86967597, 142077638, 166956047],[3722312, 3722312, 3722312, 3722312, 3722312, 3722312, 3560708, 3560708, 2903031, 2903031, 3832860, 6139443, 6139443, 6139443, 3174080, 6139443, 6139443, 6139443, 3174080, 6578541, 5330002, 4577607, 4577607, 2729972, 2289644]⟩,
⟨47855,124044695503,35629440091,0,0,0,0,[201795352, 201795352, 201795352, 201795352, 201795352, 201795352, 129133695, 129133695, 202924353, 202924353, 144401433, 123551208, 123551208, 123551208, 144401433, 123551208, 123551208, 123551208, 144401433, 115592385, 63924414, 98291043, 106620108, 140720275, 167904778],[1852648, 1852648, 1852648, 1852648, 1852648, 1852648, 3014346, 3014346, 1839006, 1839006, 2678919, 3170720, 3170720, 3170720, 2678919, 3170720, 3170720, 3170720, 2678919, 3393657, 6307451, 4035031, 3702922, 2759792, 2273838]⟩,
⟨66114,93742159360,27955421120,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88467855, 88467855, 187723117, 187723117, 103735592, 88757137, 88757137, 88757137, 103735592, 88757137, 88757137, 88757137, 103735592, 84882023, 49368359, 89621162, 98095550, 138964153, 166703355],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4501799, 4501799, 2022687, 2022687, 3804772, 4487181, 4487181, 4487181, 3804772, 4487181, 4487181, 4487181, 3804772, 4701702, 8223611, 4443522, 4043299, 2798374, 2293854]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_10_0 lg mn ≤ 102618667589333934 := by decide +kernel
theorem cert : Cert pk1_30_26_10_0 ![5000000000000,1490000000000,0,0] 102618667589333934 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_10_0 102618667589333934 ≤ 105037298119601443 := by decide +kernel
end pk1_30_26_10_0_v

namespace pk1_30_26_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![547110984531,80782910309,4492330613,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,940205077],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,254730302],
![0,0,0,0],
![204810551498,340388495912,57290702390,2096295179],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1145406875524,66293256612,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738259200,108328713556,31520787334,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,133552984310,16509997945,402137230]
    | 3 => ![414342916038,123356777337,18817149662,437540901]
    | 4 => ![414342916038,133552984310,16509997945,437540901]
    | 5 => ![1066035404417,96854208497,16823242594,566252183]
    | 7 => ![1159060988743,96861310114,16829097302,519178177]
    | 9 => ![1046604164656,94996294524,17796694099,578179003]
    | 10 => ![1158657778956,96854208497,16823242782,519382217]
    | 12 => ![1003826429521,96203810832,17362629152,604436555]
    | 13 => ![1180055718462,97238104648,21040212069,508578566]
    | 15 => ![3350178023327,96854208497,16823242782,519382217]
    | 16 => ![3348815978884,139105045301,51098638668,332468804]
    | 17 => ![2975616090499,96854208497,16823242782,519382217]
    | 18 => ![2770086005545,128697717398,43070957963,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133530509212,16506237318,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 80968007, 86957552, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2888926, 2888926, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 10405782, 4934591, 4578205, 2942546, 2395757]⟩,
⟨67524,123335958554,18813014252,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 80359434, 89520033, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2963209, 2963209, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4971234, 4448632, 2944815, 2395757]⟩,
⟨67524,133530509212,16506237318,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 80359434, 86957552, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2963209, 2963209, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4971234, 4578205, 2944815, 2395757]⟩,
⟨52162,96837694904,16819487561,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 86379283, 87305463, 133415305, 160934816],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 3302125, 5749057, 5749057, 5749057, 3302125, 6160099, 8535043, 4612613, 4560535, 2920281, 2389960]⟩,
⟨53724,96844795367,16825337138,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 143039771, 143039771, 109860420, 69878406, 69878406, 69878406, 125270416, 69878406, 69878406, 69878406, 125270416, 65377037, 49891467, 87311961, 87311966, 133692131, 160941318],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2708834, 2708834, 3590207, 5747529, 5747529, 5747529, 3122562, 5747529, 5747529, 5747529, 3122562, 6158255, 8133011, 4560207, 4560206, 2914199, 2389852]⟩,
⟨51492,94980082738,17792783905,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 149531125, 149531125, 114846048, 73049593, 73049593, 73049593, 117521059, 73049593, 73049593, 73049593, 117521059, 68343944, 47117639, 86598328, 88386645, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2579950, 2579950, 3416780, 5494975, 5494975, 5494975, 3339632, 5494975, 5494975, 5494975, 3339632, 5886656, 8625862, 4599579, 4505902, 2921551, 2383687]⟩,
⟨54930,96837694904,16819486284,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 125242631, 69859219, 69859219, 69859219, 125242631, 65359085, 49881522, 87305459, 87305463, 133690931, 160934816],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 3123340, 5749057, 5749057, 5749057, 3123340, 6160099, 8134734, 4560535, 4560535, 2914225, 2389960]⟩,
⟨51440,96187402892,17358782119,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 146619098, 146619098, 112609491, 71626996, 71626996, 71626996, 114573263, 71626996, 71626996, 71626996, 114573263, 67012987, 46062496, 85848324, 87904543, 133230183, 161224265],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2630197, 2630197, 3494579, 5608271, 5608271, 5608271, 3426269, 5608271, 5608271, 5608271, 3426269, 6007518, 8825800, 4644206, 4530263, 2924348, 2385138]⟩,
⟨59598,97221528693,21035731969,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 171291032, 171291032, 126717152, 83598281, 83598281, 83598281, 126717152, 83598281, 83598281, 83598281, 126717152, 78289423, 50409317, 88938079, 91989119, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2221242, 2221242, 3082037, 4778086, 4778086, 4778086, 3082037, 4778086, 4778086, 4778086, 3082037, 5114488, 8047603, 4478038, 4323868, 2912826, 2379161]⟩,
⟨49350,96837694904,16819499682,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 103936881, 87305459, 87305463, 140212462, 160934816],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 3796259, 4560535, 4560535, 2770949, 2389960]⟩,
⟨29424,139081668304,51089413542,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 182192813, 182192813, 170456466, 202924353, 182192813, 182192813, 182192813, 202924353, 170456466, 103903285, 125374065, 125374070, 140208409, 165998309],[2231326, 1839006, 2231326, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 2231326, 2089512, 2089512, 2231326, 1839006, 2089512, 2089512, 2089512, 1839006, 2231326, 3797680, 3119659, 3119659, 2771038, 2305601]⟩,
⟨50208,96837694904,16819492358,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 94698049, 87305459, 87305463, 139097840, 160934816],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 4186985, 4560535, 4560535, 2795437, 2389960]⟩,
⟨47855,128676031010,43062953292,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 198584240, 198584240, 202924353, 250671240, 202924353, 155883030, 155883030, 155883030, 202924353, 155883030, 155883030, 155883030, 170456466, 145841485, 89628511, 116457972, 116457977, 138486223, 164820102],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1891449, 1891449, 1839006, 1445636, 1839006, 2474125, 2474125, 2474125, 1839006, 2474125, 2474125, 2474125, 2231326, 2647281, 4443151, 3369411, 3369411, 2808874, 2325230]⟩,
⟨75098,108310335995,31514505020,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 216204438, 202924353, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 59799114, 95612421, 103629565, 134887443, 162358053],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3403286, 3403286, 1729596, 1839006, 2522993, 3924500, 3924500, 3924500, 2522993, 3924500, 3924500, 3924500, 2522993, 3924500, 6755920, 4148315, 3809256, 2887938, 2366249]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_26_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_16_0 lg mn ≤ 110706102940774546 := by decide +kernel
theorem cert : Cert pk1_30_26_16_0 ![5000000000000,1490000000000,0,0] 110706102940774546 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_16_0 110706102940774546 ≤ 113225311514957409 := by decide +kernel
end pk1_30_26_16_0_v

namespace pk1_30_26_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![162739958828,55818301660,2214774746,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1158432145],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11608964953,0,284270508],
![0,0,0,0],
![496111202867,361611640105,53701208176,2194758625],
![2802823421706,0,0,0],
![40193955708692,0,0,0],
![0,1144930530685,72160306692,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738266719,108328713556,31520787083,378214378]
  | some i => match i.val with
    | 1 => ![449053926596,133552984308,16509997962,402136946]
    | 3 => ![414342921996,123356777337,18817149680,437541495]
    | 4 => ![414342921996,133552984308,16509997962,437541495]
    | 5 => ![1066035403761,96854208497,16823242611,566251720]
    | 7 => ![1159060988087,96861310114,16829097255,519178177]
    | 9 => ![1046604164656,94996292533,17796694102,578179003]
    | 10 => ![1158657778299,96854208497,16823242611,519382583]
    | 12 => ![1003826429521,96203810832,17362629421,604436555]
    | 13 => ![1180055725981,97238104648,21040211814,508578566]
    | 15 => ![3068686453247,96854208497,16823242611,519382583]
    | 16 => ![3350134921305,153551036896,53376190539,332468804]
    | 17 => ![3068686453247,96854208497,16823242611,519382583]
    | 18 => ![2728419699474,128123065295,44140422216,276492840]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133530509210,16506237335,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 75370193, 80441204, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 4072647, 4072647, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 5316512, 4965936, 2942546, 2395757]⟩,
⟨67524,123335958554,18813014270,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74761620, 83003685, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 5358629, 4813465, 2944815, 2395757]⟩,
⟨67524,133530509210,16506237335,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74761620, 80441204, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 5358629, 4965936, 2944815, 2395757]⟩,
⟨52162,96837694904,16819487578,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 80789110, 80789115, 133415305, 160934816],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 3053919, 3053919, 4304459, 6464554, 6464554, 6464554, 4304459, 6464554, 6464554, 6464554, 4304459, 6920120, 8978901, 4945235, 4945235, 2920281, 2389960]⟩,
⟨53724,96844795367,16825337091,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 80795613, 80795617, 133692131, 160941318],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 3052818, 3052818, 4042049, 6462583, 6462583, 6462583, 4014201, 6462583, 6462583, 6462583, 4014201, 6918049, 8535252, 4944848, 4944848, 2914199, 2389852]⟩,
⟨51492,94980080748,17792783908,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65585187, 65585187, 65585187, 91034230, 65585187, 65585187, 65585187, 91034230, 61360372, 44821994, 81000514, 81870297, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 3026977, 3026977, 4372119, 6137174, 6137174, 6137174, 4372119, 6137174, 6137174, 6137174, 4372119, 6575843, 9077882, 4932657, 4880903, 2921551, 2383687]⟩,
⟨54930,96837694904,16819486113,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 80789110, 80789115, 133690931, 160934816],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 4015376, 6464554, 6464554, 6464554, 4015376, 6920120, 8537136, 4945235, 4945235, 2914225, 2389960]⟩,
⟨51440,96187402892,17358782388,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 80250510, 81388195, 133230183, 161224265],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 3143698, 3143698, 4521072, 6282989, 6282989, 6282989, 4521072, 6282989, 6282989, 6282989, 4521072, 6729357, 9298719, 4978772, 4909589, 2924348, 2385138]⟩,
⟨59598,97221528693,21035731714,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 83340265, 85472770, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2738663, 2738663, 3953016, 5258018, 5258018, 5258018, 3953016, 5258018, 5258018, 5258018, 3953016, 5633847, 8440916, 4793438, 4666552, 2912826, 2379161]⟩,
⟨49350,96837694904,16819499511,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 94698049, 80789110, 80789115, 139374799, 160934816],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 4186985, 4945235, 4945235, 2789352, 2389960]⟩,
⟨29424,153525313231,53366595438,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 182192815, 182192815, 182192815, 202924353, 182192815, 182192815, 182192815, 202924353, 170456466, 101640171, 121387322, 121387327, 140212334, 166000994],[1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2089512, 2089512, 2089512, 1839006, 2089512, 2089512, 2089512, 1839006, 2231326, 3893391, 3231333, 3231333, 2770952, 2305556]⟩,
⟨50208,96837694904,16819492187,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 94698049, 80789110, 80789115, 139374799, 160934816],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 4186985, 4945235, 4945235, 2789352, 2389960]⟩,
⟨47855,128101472256,44132243816,0,0,0,0,[201546986, 201546986, 201546986, 201546986, 201546986, 201546986, 195713033, 195713033, 202924353, 170456466, 202924353, 151923667, 151923667, 151923667, 202924353, 151923667, 151923667, 151923667, 202924353, 142137171, 86305138, 110487059, 111129449, 138362232, 164735276],[1855649, 1855649, 1855649, 1855649, 1855649, 1855649, 1926142, 1926142, 1839006, 2231326, 1839006, 2540089, 2540089, 2540089, 1839006, 2540089, 2540089, 2540089, 1839006, 2728664, 4617025, 3568409, 3546063, 2811598, 2326643]⟩,
⟨75098,108310335995,31514504769,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 178763593, 178763593, 126462980, 108202901, 108202901, 108202901, 126462980, 108202901, 108202901, 108202901, 126462980, 103442051, 57503469, 90014607, 97113216, 134887443, 162358053],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3403286, 3403286, 2130948, 2130948, 3089157, 3647864, 3647864, 3647864, 3089157, 3647864, 3647864, 3647864, 3089157, 3817187, 7032357, 4423641, 4084844, 2887938, 2366249]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_24_0 lg mn ≤ 109564057959575047 := by decide +kernel
theorem cert : Cert pk1_30_26_24_0 ![5000000000000,1490000000000,0,0] 109564057959575047 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_24_0 109564057959575047 ≤ 112083266533757910 := by decide +kernel
end pk1_30_26_24_0_v

namespace pk1_30_26_26_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![255723686635,34893880300,0,299766193],
![0,0,0,0],
![221562033997,53552372198,2091885156,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1009169746],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,273378298],
![0,0,0,0],
![496111202867,362476751290,52388651098,2325432614],
![2780272819464,0,0,0],
![40216506310934,0,0,0],
![0,1144840566295,73381454873,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102326356,93758170020,27961078334,453014303]
  | some i => match i.val with
    | 1 => ![449053924003,132605915367,16724296433,402136946]
    | 3 => ![414342921106,122480057064,19015529971,437540788]
    | 4 => ![414342921106,130984886396,17091095556,437540788]
    | 5 => ![763266007770,90876005328,16724296482,702189868]
    | 7 => ![822603282864,89513335687,17808705859,574199218]
    | 9 => ![749996650501,90416830042,16808105410,691407362]
    | 10 => ![822792562328,87512507997,18278931370,574050208]
    | 12 => ![725767212971,92061741095,16724296482,702189868]
    | 13 => ![850368040205,87235486974,23154321509,554735543]
    | 15 => ![2498757640139,87262323026,17911957206,563599162]
    | 16 => ![2859862273392,135596330627,49918067367,274012940]
    | 17 => ![2074147885451,87262323026,17911957206,563599162]
    | 18 => ![1625955605177,124493377336,35745135836,274312549]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132583594115,16720500995,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 53637224, 53637224, 124692537, 124692537, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 74974823, 79084913, 132401847, 160586905],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7554012, 7554012, 3138749, 3138749, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 5343874, 5059437, 2942546, 2395757]⟩,
⟨67524,122459380699,19011362334,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74366250, 81629714, 132298554, 160586905],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7915824, 7915824, 3259996, 3259996, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 5390116, 4895218, 2944815, 2395757]⟩,
⟨67524,130962828471,17087240533,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74366250, 79492305, 132298554, 160586905],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7915824, 7915824, 3259996, 3259996, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 5390116, 5031243, 2944815, 2395757]⟩,
⟨52162,90860462859,16720557522,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70218104, 70218104, 126232751, 126232751, 85485842, 61667773, 61667773, 61667773, 85485842, 61667773, 61667773, 61667773, 85485842, 57695307, 42835987, 79084908, 79084913, 133117879, 160586905],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5720475, 5720475, 3095606, 3095606, 4665774, 6540387, 6540387, 6540387, 4665774, 6540387, 6540387, 6540387, 4665774, 7007666, 9507488, 5059437, 5059437, 2926815, 2395757]⟩,
⟨53724,89498014576,17804786563,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74307007, 74307007, 133507768, 133507768, 89574744, 65221798, 65221798, 65221798, 89574744, 65221798, 65221798, 65221798, 89574744, 61020391, 44299582, 80233809, 80289332, 133294455, 161268235],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5394834, 5394834, 2918249, 2918249, 4445867, 6174199, 6174199, 6174199, 4445867, 6174199, 6174199, 6174199, 4445867, 6615057, 9185768, 4979928, 4976086, 2922936, 2384405]⟩,
⟨51492,90401362164,16804355806,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69303721, 69303721, 126795003, 126795003, 84571458, 61942447, 61942447, 61942447, 84571458, 61942447, 61942447, 61942447, 84571458, 57952287, 42508690, 78960830, 79177997, 133078392, 160679989],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5799500, 5799500, 3079856, 3079856, 4720181, 6511016, 6511016, 6511016, 4720181, 6511016, 6511016, 6511016, 4720181, 6974591, 9580892, 5068024, 5052995, 2927682, 2394206]⟩,
⟨54930,87497511909,18274938404,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74320055, 74320055, 136662386, 136662386, 89587792, 66762907, 66762907, 66762907, 89587792, 66762907, 66762907, 66762907, 89587792, 62462226, 44304252, 80237129, 80811597, 133295018, 161268620],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5393795, 5393795, 2848943, 2848943, 4445208, 6030227, 6030227, 6030227, 4445208, 6030227, 6030227, 6030227, 4445208, 6457630, 9184803, 4979698, 4943897, 2922923, 2384399]⟩,
⟨51440,92046006010,16720553143,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67634077, 67634077, 126232751, 126232751, 82901814, 61667773, 61667773, 61667773, 82901814, 61667773, 61667773, 61667773, 82901814, 57695307, 41911053, 78536024, 79084913, 133006290, 160586905],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5951118, 5951118, 3095606, 3095606, 4819527, 6540387, 6540387, 6540387, 4819527, 6540387, 6540387, 6540387, 4819527, 7007666, 9720125, 5097422, 5059437, 2929267, 2395757]⟩,
⟨59598,87220535887,23149497985,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76220260, 76220260, 165559493, 165559493, 91487998, 78277981, 78277981, 78277981, 91487998, 78277981, 78277981, 78277981, 91487998, 74860384, 44984417, 80720596, 86226540, 133377077, 161324760],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5257684, 5257684, 2312912, 2312912, 4349190, 5115280, 5115280, 5115280, 4349190, 5115280, 5115280, 5115280, 4349190, 5351794, 9044339, 4949312, 4621701, 2921120, 2383464]⟩,
⟨49350,87247367579,17908037250,0,0,0,0,[106144252, 106144252, 106144252, 106144252, 106144252, 106144252, 110523511, 110523511, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 85643085, 80404006, 80404010, 138282359, 161906002],[3719475, 3719475, 3719475, 3719475, 3719475, 3719475, 3567141, 3567141, 2903031, 2903031, 3832860, 6139443, 6139443, 6139443, 3174080, 6139443, 6139443, 6139443, 3174080, 6578541, 4656418, 4968150, 4968149, 2813353, 2373780]⟩,
⟨29424,135573523600,49909034017,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 214693579, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94549979, 115952188, 115952192, 139356935, 165415786],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1742043, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 4194467, 3383579, 3383578, 2789745, 2315306]⟩,
⟨50208,87247367579,17908029927,0,0,0,0,[106144252, 106144252, 106144252, 106144252, 106144252, 106144252, 110523511, 110523511, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 75169794, 80404006, 80404010, 137018804, 161906002],[3719475, 3719475, 3719475, 3719475, 3719475, 3719475, 3567141, 3567141, 2903031, 2903031, 3832860, 6139443, 6139443, 6139443, 3174080, 6139443, 6139443, 6139443, 3174080, 6578541, 5330381, 4968150, 4968149, 2841113, 2373780]⟩,
⟨47855,124472373919,35738321203,0,0,0,0,[202757976, 202757976, 202757976, 202757976, 202757976, 202757976, 129665640, 129665640, 170456466, 202924353, 144933377, 124006345, 124006345, 124006345, 144933377, 124006345, 124006345, 124006345, 144933377, 116018203, 64114819, 94318636, 100210762, 135685072, 162903739],[1841016, 1841016, 1841016, 1841016, 1841016, 1841016, 3002660, 3002660, 2231326, 1839006, 2667232, 3157970, 3157970, 3157970, 2667232, 3157970, 3157970, 3157970, 2667232, 3381729, 6287895, 4206157, 3953843, 2870414, 2357157]⟩,
⟨66114,93742159360,27955421451,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88467855, 88467855, 187723117, 170456466, 103735592, 88757137, 88757137, 88757137, 103735592, 88757137, 88757137, 88757137, 103735592, 84882023, 49368359, 83836736, 91565254, 133905979, 161686600],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4501799, 4501799, 2022687, 2231326, 3804772, 4487181, 4487181, 4487181, 3804772, 4487181, 4487181, 4487181, 3804772, 4701702, 8223611, 4763898, 4345286, 2909501, 2377435]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_26_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_26_0 lg mn ≤ 100819379320090093 := by decide +kernel
theorem cert : Cert pk1_30_26_26_0 ![5000000000000,1490000000000,0,0] 100819379320090093 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_26_0 100819379320090093 ≤ 103238009850357602 := by decide +kernel
end pk1_30_26_26_0_v

namespace pk1_30_26_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80919287153,0,0,535400940],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![248398382838,35177076704,0,309424410],
![0,0,0,0],
![605933059700,80459559655,3523966033,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,869842871],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155658,0,254730303],
![0,0,0,0],
![204810551498,388675295664,59029460583,2008470565],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1070372354793,69809579481,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102369577,93871924404,27938592958,453014303]
  | some i => match i.val with
    | 1 => ![449053924003,132535808938,16740159896,402136946]
    | 3 => ![414342916038,122415158169,19030215424,437540770]
    | 4 => ![414342916038,130895070813,17111418968,437540770]
    | 5 => ![763265975467,90802335219,16740159896,682148818]
    | 7 => ![822603311478,89591671225,17791607016,574199487]
    | 9 => ![749996635483,90498821610,16795619186,676454916]
    | 10 => ![822792695960,87512733632,18278931336,574050928]
    | 12 => ![725767125826,91985784956,16740159896,682148818]
    | 13 => ![850368143758,87235712609,23154321509,555626891]
    | 15 => ![2502532976930,87090505865,17791607016,574199487]
    | 16 => ![3280586076965,124567317914,50305048990,332468804]
    | 17 => ![2078006614026,87090505865,17791607016,574199487]
    | 18 => ![1640275581827,124567304574,31079254985,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132513499075,16736361880,140361184,2767682,103142248,3829866,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 53637224, 53637224, 135946628, 135946628, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62135072, 39196622, 84937980, 88068821, 137460021, 165603660],[6091506, 6091506, 6091506, 6091506, 6091506, 6091506, 7554012, 7554012, 2864668, 2864668, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 6409360, 6409360, 4157646, 6491232, 10405782, 4698372, 4521962, 2831419, 2312176]⟩,
⟨67524,122394492347,19026045402,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 151310005, 151310005, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 90612314, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7915824, 7915824, 2550313, 2550313, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4728715, 4393439, 2833689, 2312176]⟩,
⟨67524,130873027478,17107560643,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 138437305, 138437305, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 88481167, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7915824, 7915824, 2809949, 2809949, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4728715, 4501126, 2833689, 2312176]⟩,
⟨52162,90786804717,16736418359,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69713321, 69713321, 135946628, 135946628, 104412582, 66413224, 66413224, 66413224, 111467888, 66413224, 66413224, 66413224, 111467888, 62135072, 44950949, 88068821, 88068821, 138154254, 165603660],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5762305, 5762305, 2864668, 2864668, 3779712, 6061981, 6061981, 6061981, 3534290, 6061981, 6061981, 6061981, 3534290, 6491232, 9051250, 4521962, 4521962, 2816167, 2312176]⟩,
⟨53724,89576337389,17787690498,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73802224, 73802224, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 115556791, 69859219, 69859219, 69859219, 115556791, 65359085, 46414543, 89236630, 89236630, 138330830, 166270077],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5435035, 5435035, 2709696, 2709696, 3591256, 5749057, 5749057, 5749057, 3394654, 5749057, 5749057, 5749057, 3394654, 6160099, 8759091, 4462952, 4462952, 2812288, 2301073]⟩,
⟨51492,90483340413,16791871611,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68798938, 68798938, 136318688, 136318688, 104698340, 66594985, 66594985, 66594985, 110553505, 66594985, 66594985, 66594985, 110553505, 62305124, 44623651, 88130418, 88130418, 138114767, 165665257],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5845339, 5845339, 2856494, 2856494, 3769772, 6045476, 6045476, 6045476, 3566098, 6045476, 6045476, 6045476, 3566098, 6473766, 9118842, 4518850, 4518850, 2817035, 2311149]⟩,
⟨54930,87497737508,18274938370,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73815272, 73815272, 146269840, 146269840, 112341235, 71456367, 71456367, 71456367, 115569839, 71456367, 71456367, 71456367, 115569839, 66853350, 46419213, 89239902, 89777886, 138331394, 166270462],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5433996, 5433996, 2637870, 2637870, 3503911, 5621860, 5621860, 5621860, 3394289, 5621860, 5621860, 5621860, 3394289, 6022014, 8758206, 4462787, 4435603, 2812276, 2301067]⟩,
⟨51440,91970062210,16736413980,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66741763, 67129293, 135946628, 135946628, 104412582, 66413224, 66413224, 66413224, 108883860, 66413224, 66413224, 66413224, 108883860, 62135072, 44026014, 87814464, 88068821, 138042665, 165603660],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 6032147, 5996956, 2864668, 2864668, 3779712, 6061981, 6061981, 6061981, 3624177, 6061981, 6061981, 6061981, 3624177, 6491232, 9242264, 4534815, 4521962, 2818619, 2312176]⟩,
⟨59598,87220761485,23149497985,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75715477, 75715477, 170456466, 178977549, 117470044, 77497747, 77497747, 77497747, 117470044, 77497747, 77497747, 77497747, 117470044, 77497747, 47099379, 89645022, 95192829, 138413452, 166326602],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5292617, 5292617, 2231326, 2128363, 3341061, 5169276, 5169276, 5169276, 3341061, 5169276, 5169276, 5169276, 3341061, 5169276, 8629322, 4442316, 4166060, 2810473, 2300131]⟩,
⟨49350,87075578329,17787706610,0,0,0,0,[105489436, 105489436, 105489436, 105489436, 105489436, 105489436, 109780906, 109780906, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 87851169, 89236630, 89236630, 143329969, 166771469],[3742253, 3742253, 3742253, 3742253, 3742253, 3742253, 3592973, 3592973, 2709696, 2709696, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 4532960, 4462952, 4462952, 2702458, 2292720]⟩,
⟨29424,124546302486,50295952778,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 176418214, 176418214, 176418214, 202924353, 176418214, 176418214, 176418214, 170456466, 165053851, 107042386, 125348290, 125348290, 145645301, 171274158],[1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 2159288, 2159288, 2159288, 1839006, 2159288, 2159288, 2159288, 2231326, 2321336, 3688233, 3120381, 3120381, 2651591, 2221446]⟩,
⟨50208,87075578329,17787699287,0,0,0,0,[105489436, 105489436, 105489436, 105489436, 105489436, 105489436, 109780906, 109780906, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 77379934, 89236630, 89236630, 142066662, 166771469],[3742253, 3742253, 3742253, 3742253, 3742253, 3742253, 3592973, 3592973, 2709696, 2709696, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 5177429, 4462952, 4462952, 2730213, 2292720]⟩,
⟨47855,124546289149,31073198297,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 130147648, 130147648, 202924353, 170456466, 171902215, 113407928, 113407928, 113407928, 171902215, 113407928, 113407928, 113407928, 171902215, 106102509, 66582996, 101249859, 103994804, 140764061, 167934734],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2992070, 2992070, 1839006, 2231326, 2213857, 3466805, 3466805, 3466805, 2213857, 3466805, 3466805, 3466805, 2213857, 3720927, 6046564, 3909898, 3794244, 2758831, 2273339]⟩,
⟨66114,93855895266,27932939728,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 87963072, 87963072, 202924353, 202924353, 129717639, 85577772, 85577772, 85577772, 129717639, 85577772, 85577772, 85577772, 129717639, 85577772, 51483320, 92256187, 100506569, 138942355, 166688442],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4527306, 4527306, 1839006, 1839006, 3001517, 4660304, 4660304, 4660304, 3001517, 4660304, 4660304, 4660304, 3001517, 4660304, 7878305, 4310373, 3941333, 2798853, 2294103]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_2_0 lg mn ≤ 103808803756463890 := by decide +kernel
theorem cert : Cert pk1_30_26_2_0 ![5000000000000,1490000000000,0,0] 103808803756463890 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_2_0 103808803756463890 ≤ 106227434286731399 := by decide +kernel
end pk1_30_26_2_0_v

namespace pk1_30_26_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![162739958828,55818301660,2214774746,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1158432145],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11608964953,0,284270508],
![0,0,0,0],
![496111202867,412415137534,59727661489,1840476960],
![4025446555408,0,0,0],
![40671100732106,0,0,0],
![0,1069374566511,70650731716,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738244498,108328713556,31520787083,378214378]
  | some i => match i.val with
    | 1 => ![449053925001,133552984308,16509998208,402137169]
    | 3 => ![414342921106,123356777337,18817149926,437540901]
    | 4 => ![414342921106,133552984308,16509998208,437540901]
    | 5 => ![1066035422733,96854119569,16823242594,588094821]
    | 7 => ![1159060988087,96861310114,16829096997,519178177]
    | 9 => ![1046604164656,94996675656,17789067395,603382009]
    | 10 => ![1158657778299,96854119569,16823242594,519382156]
    | 12 => ![1003826429521,96203810832,17362629120,637037412]
    | 13 => ![1180055723697,97238104648,21040211814,508578566]
    | 15 => ![3068686453247,96854119569,16823242594,519382156]
    | 16 => ![3443248397660,143134160423,49795177555,332468804]
    | 17 => ![2755277208850,96854119569,16823242594,519382156]
    | 18 => ![2732629683458,128697717398,44032365028,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133530509210,16506237581,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 81118348, 87134580, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 4072647, 4072647, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 4925645, 4569170, 2831419, 2312176]⟩,
⟨67524,123335958554,18813014516,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80608395, 89697061, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4955988, 4439687, 2833689, 2312176]⟩,
⟨67524,133530509210,16506237581,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80608395, 87134580, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4955988, 4569170, 2833689, 2312176]⟩,
⟨52162,96837605990,16819487561,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 86121740, 87482490, 138473479, 165951571],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 3053919, 3053919, 4304459, 6464554, 6464554, 6464554, 4304459, 6464554, 6464554, 6464554, 4304459, 6920120, 8978901, 4627937, 4551590, 2809154, 2306379]⟩,
⟨53724,96844795367,16825336833,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 87488414, 87488993, 138750305, 165958073],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 3052818, 3052818, 4042049, 6462583, 6462583, 6462583, 4014201, 6462583, 6462583, 6462583, 4014201, 6918049, 8535252, 4551290, 4551261, 2803072, 2306271]⟩,
⟨51492,94980463808,17785158439,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65560191, 65560191, 65560191, 91034230, 65560191, 65560191, 65560191, 91034230, 61336986, 44821994, 85836266, 88555202, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 3026977, 3026977, 4372119, 6139443, 6139443, 6139443, 4372119, 6139443, 6139443, 6139443, 4372119, 6578541, 9077882, 4644923, 4497385, 2810424, 2300106]⟩,
⟨54930,96837605990,16819486096,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 87482490, 87482490, 138749105, 165951571],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 4015376, 6464554, 6464554, 6464554, 4015376, 6920120, 8537136, 4551590, 4551590, 2803099, 2306379]⟩,
⟨51440,96187402892,17358782087,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 85207801, 88081570, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 3143698, 3143698, 4521072, 6282989, 6282989, 6282989, 4521072, 6282989, 6282989, 6282989, 4521072, 6729357, 9298719, 4682318, 4521318, 2813221, 2301557]⟩,
⟨59598,97221528693,21035731714,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 87796856, 92166146, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2738663, 2738663, 3953016, 5258018, 5258018, 5258018, 3953016, 5258018, 5258018, 5258018, 3953016, 5633847, 8440916, 4535705, 4314923, 2801700, 2295580]⟩,
⟨49350,96837605990,16819499494,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 94698049, 87482490, 87482490, 144432973, 165951571],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 4186985, 4551590, 4551590, 2678226, 2306379]⟩,
⟨29424,143110128919,49786164168,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 121046288, 124103384, 145547595, 171207314],[1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3796259, 3240886, 3155252, 2653738, 2222253]⟩,
⟨50208,96837605990,16819492170,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 86967597, 87482490, 87482490, 143500329, 165951571],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 4577607, 4551590, 4551590, 2698716, 2306379]⟩,
⟨47855,128676031010,44024204182,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 196003136, 196003136, 202924353, 202924353, 202924353, 151569523, 151569523, 151569523, 202924353, 151569523, 151569523, 151569523, 202924353, 141805839, 86408978, 110606315, 117702809, 143432934, 169760602],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1922637, 1922637, 1839006, 1839006, 1839006, 2545990, 2545990, 2545990, 1839006, 2545990, 2545990, 2545990, 1839006, 2735943, 4610846, 3564261, 3334541, 2700196, 2242920]⟩,
⟨75098,108310335995,31514504769,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 178763593, 178763593, 126462980, 108202901, 108202901, 108202901, 126462980, 108202901, 108202901, 108202901, 126462980, 103442051, 57503469, 93389609, 103806592, 139945617, 167374808],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3403286, 3403286, 2130948, 2130948, 3089157, 3647864, 3647864, 3647864, 3089157, 3647864, 3647864, 3647864, 3089157, 3817187, 7032357, 4253101, 3801769, 2776812, 2282668]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_8_0 lg mn ≤ 111350613992446013 := by decide +kernel
theorem cert : Cert pk1_30_26_8_0 ![5000000000000,1490000000000,0,0] 111350613992446013 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_8_0 111350613992446013 ≤ 113869822566628876 := by decide +kernel
end pk1_30_26_8_0_v

namespace pk1_30_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![932869015756,102019148891,5959963265,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,823369266],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861432,0,237566246],
![0,0,0,0],
![0,422925072305,68437542774,1642205849],
![6050426972463,0,0,0],
![39848513038582,0,0,0],
![0,994884876261,62024682762,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738257882,108328713556,31520787083,378214378]
  | some i => match i.val with
    | 1 => ![449053936078,133138879075,16603700116,402136946]
    | 3 => ![414342921612,122973432010,18903891314,437540901]
    | 4 => ![414342921612,133138879075,16603700116,437540901]
    | 5 => ![1066035434027,96854439413,16823242648,566251720]
    | 7 => ![1159060988507,96861310114,16829096998,519178928]
    | 9 => ![1046604164656,94996409907,17796694123,578179003]
    | 10 => ![1158657778299,96854439413,16823242648,519382409]
    | 12 => ![1003826429521,96203810832,17362629458,604436555]
    | 13 => ![1180055716111,97238104648,21040211938,509369522]
    | 15 => ![2481259354789,96854439413,16823242648,519382409]
    | 16 => ![3480441292579,128697717398,46049998555,332468804]
    | 17 => ![2481259354789,96854439413,16823242648,519382409]
    | 18 => ![2909631041844,128697717398,39489208617,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133116471247,16599924268,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 151373602, 151373602, 116261147, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 101072092, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2549254, 2549254, 3374924, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4131974, 3917416, 2734895, 2239589]⟩,
⟨67524,122952675500,18899741813,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 166804981, 166804981, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 103626842, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2292161, 2292161, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 3809371, 2737165, 2239589]⟩,
⟨67524,133116471247,16599924268,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 151373602, 151373602, 116261147, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 101072092, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2549254, 2549254, 3374924, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 3917416, 2737165, 2239589]⟩,
⟨52162,96837925782,16819487615,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 100179363, 101315931, 142866985, 170204344],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7787382, 3955171, 3907104, 2712630, 2235527]⟩,
⟨53724,96844795367,16825336834,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152885732, 146945235, 117422524, 74688386, 74688386, 74688386, 140617097, 74688386, 74688386, 74688386, 140617097, 69877170, 54354662, 101321279, 101322433, 143143811, 170210846],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2524061, 2623032, 3342392, 5364461, 5364461, 5364461, 2762059, 5364461, 5364461, 5364461, 2762059, 5747627, 7451560, 3906878, 3906829, 2706548, 2235418]⟩,
⟨51492,94980198103,17792783929,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159377086, 159377086, 122408152, 77859572, 77859572, 77859572, 144103467, 77859572, 77859572, 77859572, 144103467, 72844078, 51580834, 99940837, 102397113, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2415913, 2415913, 3202738, 5144236, 5144236, 5144236, 2685465, 5144236, 5144236, 5144236, 2685465, 5511342, 7862934, 3965259, 3861379, 2713900, 2228565]⟩,
⟨54930,96837925782,16819486150,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54344716, 101315931, 101315931, 143142611, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7452980, 3907104, 3907104, 2706574, 2235527]⟩,
⟨51440,96187402892,17358782425,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 156465059, 156465059, 120171595, 76436975, 76436975, 76436975, 141155671, 76436975, 76436975, 76436975, 141155671, 71513121, 50525691, 99415727, 101915011, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2464428, 2464428, 3265387, 5242686, 5242686, 5242686, 2750227, 5242686, 5242686, 5242686, 2750227, 5617340, 8029259, 3987467, 3881768, 2716697, 2229618]⟩,
⟨59598,97221528693,21035731838,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181136993, 170456466, 139120658, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82789557, 54872511, 101578995, 105999586, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2102270, 2231326, 2794936, 4765979, 4765979, 4765979, 2517167, 4765979, 4765979, 4765979, 2517167, 4826206, 7377609, 3895978, 3724507, 2705176, 2225282]⟩,
⟨49350,96837925782,16819499548,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 86967597, 101315931, 101315931, 147078412, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 4577607, 3907104, 3907104, 2620813, 2235527]⟩,
⟨29424,128676031010,46041593551,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 111613107, 129816904, 133777171, 150051780, 175639878],[1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3529239, 2999336, 2912330, 2571276, 2168693]⟩,
⟨50208,96837925782,16819492224,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 86967597, 101315931, 101315931, 147078412, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 4577607, 3907104, 3907104, 2620813, 2235527]⟩,
⟨47855,128676031010,39481785781,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 148954245, 148954245, 148954245, 202924353, 148954245, 148954245, 148954245, 202924353, 139359033, 97533678, 122810040, 126490308, 148353161, 174477795],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2589561, 2589561, 2589561, 1839006, 2589561, 2589561, 2589561, 1839006, 2789699, 4067062, 3191481, 3088391, 2599575, 2182735]⟩,
⟨75098,108310335995,31514504769,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 202924353, 170456466, 98141933, 98141933, 98141933, 170456466, 98141933, 98141933, 98141933, 170456466, 98141933, 64262309, 106251985, 117640032, 144339123, 171731653],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3403286, 3403286, 1839006, 1839006, 2231326, 4041337, 4041337, 4041337, 2231326, 4041337, 4041337, 4041337, 2231326, 4041337, 6272747, 3715728, 3336300, 2680287, 2215918]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_0_0 lg mn ≤ 115273694501218104 := by decide +kernel
theorem cert : Cert pk1_30_2_0_0 ![5000000000000,1490000000000,0,0] 115273694501218104 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_0_0 115273694501218104 ≤ 117792903075400967 := by decide +kernel
end pk1_30_2_0_0_v

namespace pk1_30_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![78410871682,0,0,540776693],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![250906798309,35217761259,0,304048658],
![0,0,0,0],
![991691090925,102336977150,4940043788,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,758382813],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,237566246],
![0,0,0,0],
![0,421201155003,66316768670,1731861390],
![6050426972463,0,0,0],
![39848513038582,0,0,0],
![0,993887768176,64935809000,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102486552,94895055833,27736370802,453014444]
  | some i => match i.val with
    | 1 => ![449053936078,132124331075,16833267155,402136946]
    | 3 => ![414342921612,122034245052,19116406302,437540841]
    | 4 => ![414342921612,130367913399,17230701526,437540841]
    | 5 => ![763266043856,90370424732,16833267261,665869341]
    | 7 => ![822603432025,89355480625,17843161919,574199124]
    | 9 => ![749996681192,90333168930,16833267261,665869341]
    | 10 => ![822792579598,87413315810,18301353933,574050208]
    | 12 => ![725767249056,91539930436,16833267261,665869341]
    | 13 => ![850367945987,87262528815,23148657538,554735543]
    | 15 => ![2017153102706,86408617448,17843161919,574199124]
    | 16 => ![3413170348943,124567304574,47069918033,332468804]
    | 17 => ![2103758990322,86408617448,17843161919,574199124]
    | 18 => ![1823598701098,110140026717,30302292847,332468804]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132102088054,16829454014,140361184,2767682,103142248,3829866,[65775288, 65775288, 65775288, 65775288, 65775288, 65775288, 53637224, 53637224, 146071353, 146071353, 112188789, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 97838795, 141853527, 169960505],[6119911, 6119911, 6119911, 6119911, 6119911, 6119911, 7554012, 7554012, 2642231, 2642231, 3509214, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4131974, 4054158, 2734895, 2239589]⟩,
⟨67524,122013641107,19112222278,129511539,3006045,95169554,4167044,[61446799, 61446799, 61446799, 61446799, 61446799, 61446799, 51245306, 51245306, 161388332, 161388332, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 100374606, 141750234, 169960505],[6565875, 6565875, 6565875, 6565875, 6565875, 6565875, 7915824, 7915824, 2382405, 2382405, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 3946914, 2737165, 2239589]⟩,
⟨67524,130345955698,17226823825,129511539,3006045,95169554,4167044,[61446799, 61446799, 61446799, 61446799, 61446799, 61446799, 51245306, 51245306, 148737635, 148737635, 114236603, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 98280213, 141750234, 169960505],[6565875, 6565875, 6565875, 6565875, 6565875, 6565875, 7915824, 7915824, 2593170, 2593170, 3437980, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 4035489, 2737165, 2239589]⟩,
⟨52162,90354964392,16829510599,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69886175, 69886175, 146071353, 146071353, 112188789, 71359387, 71359387, 71359387, 134349538, 71359387, 71359387, 71359387, 134349538, 66762616, 49476015, 97838795, 97838795, 142555225, 169960505],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5746910, 5746910, 2642231, 2642231, 3509214, 5629583, 5629583, 5629583, 2899756, 5629583, 5629583, 5629583, 2899756, 6030253, 8204965, 4054158, 4054158, 2719479, 2239589]⟩,
⟨53724,89340185157,17839237026,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73975077, 73975077, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 50939609, 98960453, 98960453, 142731801, 170632029],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5421269, 5421269, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7964012, 4006721, 4006721, 2715600, 2229205]⟩,
⟨51492,90317714642,16829513569,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68971792, 68971792, 146071353, 146071353, 112188789, 71359387, 71359387, 71359387, 134349538, 71359387, 71359387, 71359387, 134349538, 66762616, 49148718, 97838795, 97838795, 142515738, 169960505],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5829642, 5829642, 2642231, 2642231, 3509214, 5629583, 5629583, 5629583, 2899756, 5629583, 5629583, 5629583, 2899756, 6030253, 8261651, 4054158, 4054158, 2720347, 2239589]⟩,
⟨54930,87398335835,18297357324,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73988125, 73988125, 155920360, 155920360, 119753232, 76170869, 76170869, 76170869, 142325100, 76170869, 76170869, 76170869, 142325100, 71264156, 50944280, 99469353, 99469353, 142732364, 170632414],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5420230, 5420230, 2473503, 2473503, 3277106, 5261102, 5261102, 5261102, 2724535, 5261102, 5261102, 5261102, 2724535, 5637167, 7963275, 3985199, 3985199, 2715587, 2229200]⟩,
⟨51440,91524280117,16829506220,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67302147, 67302147, 146071353, 146071353, 112188789, 71359387, 71359387, 71359387, 134349538, 71359387, 71359387, 71359387, 134349538, 66762616, 48551080, 97838795, 97838795, 142443636, 169960505],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5981260, 5981260, 2642231, 2642231, 3509214, 5629583, 5629583, 5629583, 2899756, 5629583, 5629583, 5629583, 2899756, 6030253, 8365159, 4054158, 4054158, 2721931, 2239589]⟩,
⟨59598,87247573334,23143834934,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75888331, 75888331, 188439641, 188439641, 144225305, 78841282, 78841282, 78841282, 144225305, 78841282, 78841282, 78841282, 144225305, 78841282, 51624445, 99962541, 104853101, 142814423, 170688553],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5280655, 5280655, 2014029, 2014029, 2682788, 5076297, 5076297, 5076297, 2682788, 5076297, 5076297, 5076297, 2682788, 5076297, 7856059, 3964341, 3764388, 2713785, 2228522]⟩,
⟨49350,86393800680,17839253138,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 110099020, 110099020, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 80404006, 98960453, 98960453, 146286545, 171082163],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 3581907, 3581907, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 4968150, 4006721, 4006721, 2637503, 2223766]⟩,
⟨29424,124546289149,47061347348,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476141, 114837735, 131421694, 131421694, 150440816, 175906031],[1839006, 1839006, 2231326, 1839006, 2231326, 1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 2414262, 3417069, 2964080, 2964080, 2564794, 2165477]⟩,
⟨50208,86393800680,17839245814,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 110099020, 110099020, 146945235, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 82540199, 98960453, 98960453, 146544267, 171082163],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 3581907, 3581907, 2623032, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 4841043, 4006721, 4006721, 2631841, 2223766]⟩,
⟨47855,110121354919,30296362372,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 142953208, 142953208, 202924353, 202924353, 181589106, 115502539, 115502539, 115502539, 202924353, 115502539, 115502539, 115502539, 202924353, 108062192, 75629852, 111909234, 112798419, 145710565, 172669904],[2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2710736, 2710736, 1839006, 1839006, 2096807, 3396174, 3396174, 3396174, 1839006, 3396174, 3396174, 3396174, 1839006, 3652759, 5298543, 3518938, 3488007, 2650157, 2204580]⟩,
⟨66114,94878860493,27730750422,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88135926, 88135926, 202924353, 219217403, 156472900, 85536474, 85536474, 85536474, 156472900, 85536474, 85536474, 85536474, 156472900, 85536474, 56008386, 102144283, 109948530, 143343325, 171050394],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4518571, 4518571, 1839006, 1704773, 2464298, 4662761, 4662761, 4662761, 2464298, 4662761, 4662761, 4662761, 2464298, 4662761, 7224783, 3872071, 3587142, 2702165, 2224150]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_2_0 lg mn ≤ 106536334055285517 := by decide +kernel
theorem cert : Cert pk1_30_2_2_0 ![5000000000000,1490000000000,0,0] 106536334055285517 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_2_0 106536334055285517 ≤ 108954964585553026 := by decide +kernel
end pk1_30_2_2_0_v

namespace pk1_30_30_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10089947763,0,257153239],
![0,0,0,0],
![572023811706,99262048111,3318431014,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1083488603],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7928857533,0,268694467],
![0,0,0,0],
![291622393227,384404742293,62063044310,1794015899],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1070564614440,67587036380,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738258942,108328713556,31520787222,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,135211775345,16134654230,402136946]
    | 3 => ![414342918279,124892352699,18469686597,437540843]
    | 4 => ![414342918279,135211775345,16134654230,437540843]
    | 5 => ![1066035397987,97016228020,16793730285,581265364]
    | 7 => ![1159060984087,96861310114,16829097190,519178177]
    | 9 => ![1046604164656,97053557216,17796694091,594248535]
    | 10 => ![1158657774096,96854442199,16823242461,519381919]
    | 12 => ![1003826429521,97497807353,17362629158,622828617]
    | 13 => ![1180055738880,97238104648,21040211957,508578566]
    | 15 => ![3350178023327,96854442199,16823242461,519381919]
    | 16 => ![3350178023327,132750820675,48691526329,332468804]
    | 17 => ![2975616090499,96854442199,16823242461,519381919]
    | 18 => ![2770852070437,132750820675,43051297708,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135189030787,16130954575,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 100233638, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 84937980, 90537330, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6741708, 6741708, 3091305, 3091305, 3952876, 6849748, 6849748, 6849748, 3683780, 6849748, 6849748, 6849748, 3683780, 6849748, 10405782, 4698372, 4397228, 2831419, 2312176]⟩,
⟨67524,124871284471,18465607630,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 93130777, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 3186015, 3186015, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4728715, 4266180, 2833689, 2312176]⟩,
⟨67524,135189030787,16130954575,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 100233638, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 90537330, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 3186015, 3186015, 3952876, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4728715, 4397228, 2833689, 2312176]⟩,
⟨52162,96999688108,16789980046,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 134927122, 134927122, 103629584, 65915178, 65915178, 65915178, 124099626, 65915178, 65915178, 65915178, 124099626, 61669108, 47596927, 89941372, 91269345, 138473479, 166335675],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4522789, 4522789, 2887066, 2887066, 3809255, 6107208, 6107208, 6107208, 3155358, 6107208, 6107208, 6107208, 3155358, 6540233, 8535043, 4427342, 4360239, 2809154, 2299980]⟩,
⟨53724,96844795367,16825337026,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 94785847, 94785847, 135164388, 135164388, 103811814, 66031088, 66031088, 66031088, 124317851, 66031088, 66031088, 66031088, 124317851, 61777552, 49891467, 91308047, 91308626, 138750305, 166374956],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4183272, 4183272, 2881854, 2881854, 3801549, 6096682, 6096682, 6096682, 3149245, 6096682, 6096682, 6096682, 3149245, 6527952, 8133011, 4358283, 4358254, 2803072, 2299326]⟩,
⟨51492,97037011240,17792783897,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 141655742, 141655742, 108797442, 69202274, 69202274, 69202274, 130288295, 69202274, 69202274, 69202274, 130288295, 64744459, 47117639, 89655899, 92383305, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4608556, 4608556, 2739241, 2739241, 3627183, 5808713, 5808713, 5808713, 2988980, 5808713, 5808713, 5808713, 2988980, 6223226, 8625862, 4441767, 4303950, 2810424, 2300106]⟩,
⟨54930,96837928568,16819485963,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49881522, 91302123, 91302123, 138749105, 166368453],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4186985, 4186985, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 8134734, 4358582, 4358582, 2803099, 2299434]⟩,
⟨51440,97481189211,17358782125,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 138743715, 138743715, 106560885, 67779677, 67779677, 67779677, 127609948, 67779677, 67779677, 67779677, 127609948, 63413502, 46062496, 89027434, 91901203, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4818796, 4818796, 2803217, 2803217, 3704982, 5937896, 5937896, 5937896, 3057029, 5937896, 5937896, 5937896, 3057029, 6359926, 8825800, 4473523, 4328311, 2813221, 2301557]⟩,
⟨59598,97221528693,21035731857,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 163415649, 163415649, 125509947, 79651707, 79651707, 79651707, 144718373, 79651707, 79651707, 79651707, 144718373, 74689938, 50409317, 91616489, 95985779, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4069741, 4069741, 2348629, 2348629, 3115853, 5020212, 5020212, 5020212, 2671955, 5020212, 5020212, 5020212, 2671955, 5364337, 8047603, 4342697, 4132525, 2801700, 2295580]⟩,
⟨49350,96837928568,16819499361,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 103936881, 91302123, 91302123, 145270636, 166368453],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4186985, 4186985, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 3796259, 4358582, 4358582, 2659822, 2299434]⟩,
⟨29424,132728475884,48682692224,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 103936881, 123498588, 126697226, 145270636, 171017837],[2231326, 2231326, 1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3796259, 3172193, 3082595, 2659822, 2224543]⟩,
⟨50208,96837928568,16819492037,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 94698049, 91302123, 91302123, 144156014, 166368453],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4186985, 4186985, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 4186985, 4358582, 4358582, 2684310, 2299434]⟩,
⟨47855,132728475884,43043296231,0,0,0,0,[211799686, 202924353, 211799686, 202924353, 202924353, 211799686, 202924353, 202924353, 202924353, 202924353, 202924353, 151971278, 151971278, 151971278, 202924353, 151971278, 151971278, 151971278, 202924353, 142181717, 89647404, 114987487, 120432801, 143546676, 169838417],[1765885, 1839006, 1765885, 1839006, 1839006, 1765885, 1839006, 1839006, 1839006, 1839006, 1839006, 2539296, 2539296, 2539296, 1839006, 2539296, 2539296, 2539296, 1839006, 2727685, 4442196, 3411860, 3258070, 2697697, 2241623]⟩,
⟨75098,108310335995,31514504908,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 202924353, 202924353, 176162012, 96958007, 96958007, 96958007, 176162012, 96958007, 96958007, 96958007, 176162012, 96958007, 59799114, 97209242, 107626225, 139945617, 167374808],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3020502, 3020502, 1839006, 1839006, 2162384, 4091408, 4091408, 4091408, 2162384, 4091408, 4091408, 4091408, 2162384, 4091408, 6755920, 4080783, 3667924, 2776812, 2282668]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_0_0 lg mn ≤ 112079782593048529 := by decide +kernel
theorem cert : Cert pk1_30_30_0_0 ![5000000000000,1490000000000,0,0] 112079782593048529 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_0_0 112079782593048529 ≤ 114598991167231392 := by decide +kernel
end pk1_30_30_0_0_v

namespace pk1_30_30_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84399759630,14370624631,0,403955327],
![0,0,0,0],
![325949087950,69537348381,2535709152,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1050356358],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11873831924,0,293585133],
![0,0,0,0],
![563048075919,408998424773,59756342364,1819604668],
![4095867991335,0,0,0],
![40600679296180,0,0,0],
![0,1070146915547,71470859703,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102326356,95515753112,27613702135,453014303]
  | some i => match i.val with
    | 1 => ![449053924003,138722537908,15340254678,402136946]
    | 3 => ![414342944121,128142334385,17734295402,437540892]
    | 4 => ![414342944121,138722537908,15340254678,437540892]
    | 5 => ![763266007770,97215022472,15474500577,640846550]
    | 7 => ![822603282864,97853320787,15988281688,574199174]
    | 9 => ![749996652962,97191957051,15478729044,640242884]
    | 10 => ![822792586696,94864167496,16619880022,574050387]
    | 12 => ![725767212971,98684660936,15341250474,659867423]
    | 13 => ![850368040205,94310114083,21659063565,554735543]
    | 15 => ![2472684822251,94266723771,16308491276,537280643]
    | 16 => ![3240427304760,140134610113,49474243197,332468804]
    | 17 => ![2033610813130,94266723771,16308491276,537280643]
    | 18 => ![1650607323779,124567304574,34540609820,332468804]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138699223046,15336684069,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 82152936, 86223689, 137460021, 165603660],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 8089905, 8089905, 3372563, 3372563, 5199313, 7358097, 7358097, 7358097, 5199313, 7358097, 7358097, 7358097, 5199313, 7701103, 11067780, 4864086, 4621871, 2831419, 2312176]⟩,
⟨67524,128120738216,17730335895,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 81642984, 88882675, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 8596253, 8596253, 3515191, 3515191, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 4894429, 4480838, 2833689, 2312176]⟩,
⟨67524,138699223046,15336684069,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 81642984, 86223689, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 8596253, 8596253, 3515191, 3515191, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 4894429, 4621871, 2833689, 2312176]⟩,
⟨52162,97198450266,15470964639,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 120825697, 120825697, 92799096, 59026294, 59026294, 59026294, 96938308, 59026294, 59026294, 59026294, 96938308, 55223984, 42835987, 85687948, 86372792, 138176053, 165752762],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5736607, 5736607, 3247065, 3247065, 4282940, 6845058, 6845058, 6845058, 4092241, 6845058, 6845058, 6845058, 4092241, 7327418, 9507488, 4653748, 4612999, 2815688, 2309692]⟩,
⟨53724,97836644894,15984658110,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74916687, 74916687, 124272520, 124272520, 95446399, 60710152, 60710152, 60710152, 101839450, 60710152, 60710152, 60710152, 101839450, 56799373, 44299582, 86559695, 86943432, 138352629, 166284990],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5347897, 5347897, 3150515, 3150515, 4155336, 6650840, 6650840, 6650840, 3884963, 6650840, 6650840, 6650840, 3884963, 7122978, 9185768, 4601878, 4579045, 2811809, 2300825]⟩,
⟨51492,97175388592,15475195389,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 120854065, 120854065, 92820885, 59040153, 59040153, 59040153, 95842287, 59040153, 59040153, 59040153, 95842287, 55236950, 42508690, 85493004, 86377488, 138136566, 165757459],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5834389, 5834389, 3246270, 3246270, 4281839, 6843460, 6843460, 6843460, 4138593, 6843460, 6843460, 6843460, 4138593, 7325566, 9580892, 4665348, 4612720, 2816556, 2309613]⟩,
⟨54930,94847977173,16616156559,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 128509746, 128509746, 98700763, 62780141, 62780141, 62780141, 101855090, 62780141, 62780141, 62780141, 101855090, 58736019, 44304252, 86562477, 87644929, 138353192, 166285375],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5346815, 5346815, 3031824, 3031824, 4017704, 6424978, 6424978, 6424978, 3884302, 6424978, 6424978, 6424978, 3884302, 6878539, 9184803, 4601713, 4543382, 2811797, 2300818]⟩,
⟨51440,98667849996,15337731803,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 119931757, 119931757, 92112514, 58589583, 58589583, 58589583, 93840977, 58589583, 58589583, 58589583, 93840977, 54815405, 41911053, 85137039, 86224795, 138064464, 165604766],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 6016124, 6016124, 3272105, 3272105, 4317633, 6895429, 6895429, 6895429, 4230293, 6895429, 6895429, 6895429, 4230293, 7385764, 9720125, 4686528, 4621805, 2818140, 2312157]⟩,
⟨59598,94294013764,21654482937,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 157212411, 157212411, 104132762, 74331407, 74331407, 74331407, 104132762, 74331407, 74331407, 74331407, 104132762, 71086117, 44984417, 86967597, 93241792, 138435251, 166341515],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5189190, 5189190, 2451977, 2451977, 3789446, 5392891, 5392891, 5392891, 3789446, 5392891, 5392891, 5392891, 3789446, 5651346, 9044339, 4577607, 4260570, 2809994, 2299883]⟩,
⟨49350,94250630500,16304831793,0,0,0,0,[109409315, 109409315, 109409315, 109409315, 109409315, 109409315, 100629530, 100629530, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 84999983, 87299079, 87299079, 143262945, 166679050],[3605899, 3605899, 3605899, 3605899, 3605899, 3605899, 3936133, 3936133, 3090341, 3090341, 4085559, 6529796, 6529796, 6529796, 3374513, 6529796, 6529796, 6529796, 3374513, 6996609, 4694683, 4560858, 4560858, 2703931, 2294259]⟩,
⟨29424,140111065869,49465281944,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 122080876, 124135239, 145547595, 171207314],[1839006, 2231326, 1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 2414262, 3796259, 3211906, 3154360, 2653738, 2222253]⟩,
⟨50208,94250630500,16304824470,0,0,0,0,[109409315, 109409315, 109409315, 109409315, 109409315, 109409315, 100629530, 100629530, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 74169918, 87299079, 87299079, 141956348, 166679050],[3605899, 3605899, 3605899, 3605899, 3605899, 3605899, 3936133, 3936133, 3090341, 3090341, 4085559, 6529796, 6529796, 6529796, 3374513, 6529796, 6529796, 6529796, 3374513, 6996609, 5405752, 4560858, 4560858, 2732636, 2294259]⟩,
⟨47855,124546289149,34533990855,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 143308220, 143308220, 248735203, 202924353, 170230983, 121513233, 121513233, 121513233, 170230983, 121513233, 121513233, 121513233, 170230983, 113685691, 64722874, 98724221, 107548921, 140816605, 167970681],[1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2702936, 2702936, 1461586, 1839006, 2235083, 3227806, 3227806, 3227806, 2235083, 3227806, 3227806, 3227806, 2235083, 3457143, 6225443, 4016712, 3670613, 2757676, 2272740]⟩,
⟨66114,95499456943,27608101682,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 91890515, 91890515, 179376035, 179376035, 118813278, 84810563, 84810563, 84810563, 118813278, 84810563, 84810563, 84810563, 118813278, 81107755, 49368359, 89578761, 99855422, 138964153, 166703355],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4328851, 4328851, 2123548, 2123548, 3303435, 4705954, 4705954, 4705954, 3303435, 4705954, 4705954, 4705954, 3303435, 4926276, 8223611, 4445664, 3968871, 2798374, 2293854]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_10_0 lg mn ≤ 102223527166858221 := by decide +kernel
theorem cert : Cert pk1_30_30_10_0 ![5000000000000,1490000000000,0,0] 102223527166858221 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_10_0 102223527166858221 ≤ 104642157697125730 := by decide +kernel
end pk1_30_30_10_0_v

namespace pk1_30_30_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116301471],
![0,0,0,0],
![132099428964,86432003718,489264044,230450237],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1315076849],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13141577751,0,314626284],
![0,0,0,0],
![638476401635,406271499435,61453172192,1600604210],
![4025446555408,0,0,0],
![40671100732106,0,0,0],
![0,1069338469478,70593605783,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738243759,112803413552,30640327307,378214378]
  | some i => match i.val with
    | 1 => ![449053925001,133300522441,16567124159,402137169]
    | 3 => ![414342918667,123123068442,18870032487,437541026]
    | 4 => ![414342918667,133300522441,16567124159,437541026]
    | 5 => ![1066035422733,96736514818,16741943799,588094821]
    | 7 => ![1159060983541,96861311690,16829096989,519178178]
    | 9 => ![1046604164656,94996252304,17796694332,605548369]
    | 10 => ![1158657774096,96854076810,16823242576,519382156]
    | 12 => ![1003826429521,94549734223,17362629157,669274902]
    | 13 => ![1180055723697,97238105871,21040211882,508578566]
    | 15 => ![3068686453247,96736514818,16741943799,523488692]
    | 16 => ![3443248397660,137610579407,51520688191,274012940]
    | 17 => ![3068686453247,96736514818,16741943799,523488692]
    | 18 => ![2648092989133,127594404229,44346906193,278774045]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133278088355,16563354252,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 83534094, 83534094, 87884462, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 81118348, 87198028, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 5193562, 5193562, 4781905, 4781905, 4531278, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 4925645, 4565964, 2831419, 2312176]⟩,
⟨67524,123102287624,18865888486,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 80608395, 89755796, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 5462638, 5462638, 4985523, 4985523, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4955988, 4436719, 2833689, 2312176]⟩,
⟨67524,133278088355,16563354252,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46213459, 36044806, 80608395, 87198028, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 5462638, 5462638, 4985523, 4985523, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8797194, 11334972, 4955988, 4565964, 2833689, 2312176]⟩,
⟨52162,96720020343,16738201972,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 45301282, 86121740, 87392194, 138473479, 165797827],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 3949308, 3949308, 3393456, 3393456, 4485762, 7164958, 7164958, 7164958, 3713255, 7164958, 7164958, 7164958, 3713255, 7668521, 8978901, 4627937, 4556152, 2809154, 2308941]⟩,
⟨53724,96844796943,16825336825,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100947072, 100954150, 116184252, 116184252, 89234301, 56758841, 56758841, 56758841, 106860829, 56758841, 56758841, 56758841, 106860829, 53102595, 47595822, 87488414, 87488993, 138750305, 165894625],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 3922703, 3922404, 3377078, 3377078, 4463070, 7128195, 7128195, 7128195, 3694549, 7128195, 7128195, 7128195, 3694549, 7630359, 8535252, 4551290, 4551261, 2803072, 2307328]⟩,
⟨51492,94980040525,17792784138,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 114815244, 114815244, 94219929, 59930028, 59930028, 59930028, 112831273, 59930028, 59930028, 59930028, 112831273, 56069502, 44821994, 85836266, 88563673, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4455852, 4455852, 3417851, 3417851, 4211145, 6740820, 6740820, 6740820, 3486865, 6740820, 6740820, 6740820, 3486865, 7216917, 9077882, 4644923, 4496957, 2810424, 2300106]⟩,
⟨54930,96837563238,16819486078,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 116144976, 116144976, 89204135, 56739654, 56739654, 56739654, 106824705, 56739654, 56739654, 56739654, 106824705, 53084643, 47585877, 87482490, 87482490, 138749105, 165888123],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3923960, 3923960, 3378178, 3378178, 4464594, 7130664, 7130664, 7130664, 3695805, 7130664, 7130664, 7130664, 3695805, 7632923, 8537136, 4551590, 4551590, 2803099, 2307436]⟩,
⟨51440,94533594978,17358782124,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 110648344, 110648344, 91983371, 58507431, 58507431, 58507431, 110152926, 58507431, 58507431, 58507431, 110152926, 54738545, 43766851, 85207801, 88081570, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4849225, 4849225, 3562799, 3562799, 4324159, 6904904, 6904904, 6904904, 3580032, 6904904, 6904904, 6904904, 3580032, 7396740, 9298719, 4682318, 4521318, 2813221, 2301557]⟩,
⟨59598,97221529916,21035731782,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 127814516, 127814516, 110932434, 70560277, 70560277, 70560277, 132845014, 70560277, 70560277, 70560277, 132845014, 66014981, 48113672, 87796856, 92166146, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 3841388, 3841388, 3051298, 3051298, 3552916, 5693224, 5693224, 5693224, 2932810, 5693224, 5693224, 5693224, 2932810, 6098145, 8440916, 4535705, 4314923, 2801700, 2295580]⟩,
⟨49350,96720020343,16738213905,0,0,0,0,[112222775, 112222775, 112222775, 112222775, 112222775, 112222775, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 94698049, 87392194, 87392194, 144432973, 165797827],[3508031, 3508031, 3508031, 3508031, 3508031, 3508031, 3949308, 3949308, 3393456, 3393456, 4485762, 7164958, 7164958, 7164958, 3713255, 7164958, 7164958, 7164958, 3713255, 7668521, 4186985, 4556152, 4556152, 2678226, 2308941]⟩,
⟨29424,137587445176,51511394505,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202380941, 170456466, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 121046288, 126019854, 145547595, 171207314],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1845572, 2231326, 2231326, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3796259, 3240886, 3101569, 2653738, 2222253]⟩,
⟨50208,96720020343,16738206581,0,0,0,0,[112222775, 112222775, 112222775, 112222775, 112222775, 112222775, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 94698049, 87392194, 87392194, 144432973, 165797827],[3508031, 3508031, 3508031, 3508031, 3508031, 3508031, 3949308, 3949308, 3393456, 3393456, 4485762, 7164958, 7164958, 7164958, 3713255, 7164958, 7164958, 7164958, 3713255, 7668521, 4186985, 4556152, 4556152, 2678226, 2308941]⟩,
⟨47855,127572897068,44338694252,0,0,0,0,[200279894, 200279894, 200279894, 200279894, 200279894, 200279894, 181542274, 181542274, 170456466, 202924353, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 202924353, 137479435, 84323821, 109364353, 118052160, 143181370, 169588498],[1870959, 1870959, 1870959, 1870959, 1870959, 1870959, 2097373, 2097373, 2231326, 1839006, 1839006, 2623032, 2623032, 2623032, 1839006, 2623032, 2623032, 2623032, 1839006, 2830993, 4734916, 3607463, 3324755, 2705723, 2245787]⟩,
⟨75098,112784309102,30634188019,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 148834124, 148834124, 164896072, 164896072, 160397858, 99809100, 99809100, 99809100, 170456466, 99809100, 99809100, 99809100, 180017393, 95451460, 57503469, 93389609, 102828693, 139945617, 167374808],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 2591562, 2591562, 2323964, 2323964, 2398906, 3970830, 3970830, 3970830, 2231326, 3970830, 3970830, 3970830, 2115798, 4155122, 7032357, 4253101, 3843126, 2776812, 2282668]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_12_0 lg mn ≤ 110536956209527957 := by decide +kernel
theorem cert : Cert pk1_30_30_12_0 ![5000000000000,1490000000000,0,0] 110536956209527957 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_12_0 110536956209527957 ≤ 113056164783710820 := by decide +kernel
end pk1_30_30_12_0_v
end
end Band78A1.Early80
