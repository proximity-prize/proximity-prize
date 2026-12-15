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
theorem pk1_18_2_0_0_seedLimit_eq : pk1_18_2_0_0.seedLimit = (325989234723156052381 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0.history pk1_18_2_0_0_seedTab pk1_18_2_0_0_seedRun]; decide +kernel
private def pk1_18_2_0_0_pointTab (i : ℕ) : Mass := ML379.getD i (fun _ => 0)
private theorem pk1_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 2) i k = pk1_18_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 2) pk1_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_pointLimit_eq : pk1_18_2_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 2) (fun _ => pk1_18_2_0_0.initialMass) pk1_18_2_0_0_pointTab pk1_18_2_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_18_2_0_0

section Prof_pk1_18_2_2_0
def pk1_18_2_2_0 : Profile := ⟨HS180, ML380, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_18_2_2_0_seedTab (i : ℕ) : Mass := ML381.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 0) i k = pk1_18_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_seedLimit_eq : pk1_18_2_2_0.seedLimit = (4921943160320373803239 / 4821352136685 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0.history pk1_18_2_2_0_seedTab pk1_18_2_2_0_seedRun]; decide +kernel
private def pk1_18_2_2_0_pointTab (i : ℕ) : Mass := ML382.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 2) i k = pk1_18_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 2) pk1_18_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_pointLimit_eq : pk1_18_2_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 2) (fun _ => pk1_18_2_2_0.initialMass) pk1_18_2_2_0_pointTab pk1_18_2_2_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_18_2_2_0

section Prof_pk1_22_18_0_0
def pk1_22_18_0_0 : Profile := ⟨HS181, ML383, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_22_18_0_0_seedTab (i : ℕ) : Mass := ML384.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 0) i k = pk1_22_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_seedLimit_eq : pk1_22_18_0_0.seedLimit = (321739439675458846381 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0.history pk1_22_18_0_0_seedTab pk1_22_18_0_0_seedRun]; decide +kernel
private def pk1_22_18_0_0_pointTab (i : ℕ) : Mass := ML385.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 2) i k = pk1_22_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 2) pk1_22_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_pointLimit_eq : pk1_22_18_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 2) (fun _ => pk1_22_18_0_0.initialMass) pk1_22_18_0_0_pointTab pk1_22_18_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_22_18_0_0

section Prof_pk1_22_22_4_0
def pk1_22_22_4_0 : Profile := ⟨HS182, ML386, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_22_22_4_0_seedTab (i : ℕ) : Mass := ML387.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 0) i k = pk1_22_22_4_0_seedTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_seedLimit_eq : pk1_22_22_4_0.seedLimit = (705955980742075635179 / 668942701875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0.history pk1_22_22_4_0_seedTab pk1_22_22_4_0_seedRun]; decide +kernel
private def pk1_22_22_4_0_pointTab (i : ℕ) : Mass := ML388.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 2) i k = pk1_22_22_4_0_pointTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 2) pk1_22_22_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_pointLimit_eq : pk1_22_22_4_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 2) (fun _ => pk1_22_22_4_0.initialMass) pk1_22_22_4_0_pointTab pk1_22_22_4_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_22_22_4_0

section Prof_pk1_26_10_0_0
def pk1_26_10_0_0 : Profile := ⟨HS183, ML389, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_26_10_0_0_seedTab (i : ℕ) : Mass := ML390.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 0) i k = pk1_26_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_seedLimit_eq : pk1_26_10_0_0.seedLimit = (19512658013023993247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0.history pk1_26_10_0_0_seedTab pk1_26_10_0_0_seedRun]; decide +kernel
private def pk1_26_10_0_0_pointTab (i : ℕ) : Mass := ML391.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 2) i k = pk1_26_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 2) pk1_26_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_pointLimit_eq : pk1_26_10_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 2) (fun _ => pk1_26_10_0_0.initialMass) pk1_26_10_0_0_pointTab pk1_26_10_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_26_10_0_0

section Prof_pk1_26_10_2_0
def pk1_26_10_2_0 : Profile := ⟨HS184, ML392, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_26_10_2_0_seedTab (i : ℕ) : Mass := ML393.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 0) i k = pk1_26_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_seedLimit_eq : pk1_26_10_2_0.seedLimit = (293493668206956672713 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0.history pk1_26_10_2_0_seedTab pk1_26_10_2_0_seedRun]; decide +kernel
private def pk1_26_10_2_0_pointTab (i : ℕ) : Mass := ML394.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 2) i k = pk1_26_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 2) pk1_26_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_pointLimit_eq : pk1_26_10_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 2) (fun _ => pk1_26_10_2_0.initialMass) pk1_26_10_2_0_pointTab pk1_26_10_2_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_26_10_2_0

section Prof_pk1_26_10_8_0
def pk1_26_10_8_0 : Profile := ⟨HS185, ML395, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_26_10_8_0_seedTab (i : ℕ) : Mass := ML159.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 0) i k = pk1_26_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_seedLimit_eq : pk1_26_10_8_0.seedLimit = (22658001231678833 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0.history pk1_26_10_8_0_seedTab pk1_26_10_8_0_seedRun]; decide +kernel
private def pk1_26_10_8_0_pointTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 2) i k = pk1_26_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 2) pk1_26_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_pointLimit_eq : pk1_26_10_8_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 2) (fun _ => pk1_26_10_8_0.initialMass) pk1_26_10_8_0_pointTab pk1_26_10_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_26_10_8_0

section Prof_pk1_26_18_0_0
def pk1_26_18_0_0 : Profile := ⟨HS186, ML396, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_26_18_0_0_seedTab (i : ℕ) : Mass := ML397.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 0) i k = pk1_26_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_seedLimit_eq : pk1_26_18_0_0.seedLimit = (12343689836077201891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0.history pk1_26_18_0_0_seedTab pk1_26_18_0_0_seedRun]; decide +kernel
private def pk1_26_18_0_0_pointTab (i : ℕ) : Mass := ML398.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 2) i k = pk1_26_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 2) pk1_26_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_pointLimit_eq : pk1_26_18_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 2) (fun _ => pk1_26_18_0_0.initialMass) pk1_26_18_0_0_pointTab pk1_26_18_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_26_18_0_0

section Prof_pk1_26_18_16_0
def pk1_26_18_16_0 : Profile := ⟨HS187, ML399, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_26_18_16_0_seedTab (i : ℕ) : Mass := ML400.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 0) i k = pk1_26_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_seedLimit_eq : pk1_26_18_16_0.seedLimit = (12343689836077201891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0.history pk1_26_18_16_0_seedTab pk1_26_18_16_0_seedRun]; decide +kernel
private def pk1_26_18_16_0_pointTab (i : ℕ) : Mass := ML401.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 2) i k = pk1_26_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 2) pk1_26_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_pointLimit_eq : pk1_26_18_16_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 2) (fun _ => pk1_26_18_16_0.initialMass) pk1_26_18_16_0_pointTab pk1_26_18_16_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_26_18_16_0

section Prof_pk1_26_18_18_0
def pk1_26_18_18_0 : Profile := ⟨HS188, ML402, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_26_18_18_0_seedTab (i : ℕ) : Mass := ML403.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 0) i k = pk1_26_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_seedLimit_eq : pk1_26_18_18_0.seedLimit = (185961785597362950109 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0.history pk1_26_18_18_0_seedTab pk1_26_18_18_0_seedRun]; decide +kernel
private def pk1_26_18_18_0_pointTab (i : ℕ) : Mass := ML404.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 2) i k = pk1_26_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 2) pk1_26_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_pointLimit_eq : pk1_26_18_18_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 2) (fun _ => pk1_26_18_18_0.initialMass) pk1_26_18_18_0_pointTab pk1_26_18_18_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_26_18_18_0

section Prof_pk1_26_18_2_0
def pk1_26_18_2_0 : Profile := ⟨HS189, ML405, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_26_18_2_0_seedTab (i : ℕ) : Mass := ML406.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 0) i k = pk1_26_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_seedLimit_eq : pk1_26_18_2_0.seedLimit = (185961785597362950109 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0.history pk1_26_18_2_0_seedTab pk1_26_18_2_0_seedRun]; decide +kernel
private def pk1_26_18_2_0_pointTab (i : ℕ) : Mass := ML407.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 2) i k = pk1_26_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 2) pk1_26_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_pointLimit_eq : pk1_26_18_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 2) (fun _ => pk1_26_18_2_0.initialMass) pk1_26_18_2_0_pointTab pk1_26_18_2_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_26_18_2_0

section Prof_pk1_26_26_10_0
def pk1_26_26_10_0 : Profile := ⟨HS190, ML408, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_26_26_10_0_seedTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 0) i k = pk1_26_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_seedLimit_eq : pk1_26_26_10_0.seedLimit = (339916998865443707 / 360960705 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0.history pk1_26_26_10_0_seedTab pk1_26_26_10_0_seedRun]; decide +kernel
private def pk1_26_26_10_0_pointTab (i : ℕ) : Mass := ML200.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 2) i k = pk1_26_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 2) pk1_26_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_pointLimit_eq : pk1_26_26_10_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 2) (fun _ => pk1_26_26_10_0.initialMass) pk1_26_26_10_0_pointTab pk1_26_26_10_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_26_26_10_0

section Prof_pk1_26_26_18_0
def pk1_26_26_18_0 : Profile := ⟨HS191, ML409, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_26_26_18_0_seedTab (i : ℕ) : Mass := ML202.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 0) i k = pk1_26_26_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_seedLimit_eq : pk1_26_26_18_0.seedLimit = (293493668206956672713 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0.history pk1_26_26_18_0_seedTab pk1_26_26_18_0_seedRun]; decide +kernel
private def pk1_26_26_18_0_pointTab (i : ℕ) : Mass := ML203.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 2) i k = pk1_26_26_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 2) pk1_26_26_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_pointLimit_eq : pk1_26_26_18_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 2) (fun _ => pk1_26_26_18_0.initialMass) pk1_26_26_18_0_pointTab pk1_26_26_18_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_26_26_18_0

section Prof_pk1_26_26_24_0
def pk1_26_26_24_0 : Profile := ⟨HS192, ML410, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_26_26_24_0_seedTab (i : ℕ) : Mass := ML193.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 0) i k = pk1_26_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_seedLimit_eq : pk1_26_26_24_0.seedLimit = (22638512863053833 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0.history pk1_26_26_24_0_seedTab pk1_26_26_24_0_seedRun]; decide +kernel
private def pk1_26_26_24_0_pointTab (i : ℕ) : Mass := ML194.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 2) i k = pk1_26_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 2) pk1_26_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_pointLimit_eq : pk1_26_26_24_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 2) (fun _ => pk1_26_26_24_0.initialMass) pk1_26_26_24_0_pointTab pk1_26_26_24_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_26_26_24_0

section Prof_pk1_26_26_2_0
def pk1_26_26_2_0 : Profile := ⟨HS193, ML411, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_26_26_2_0_seedTab (i : ℕ) : Mass := ML205.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 0) i k = pk1_26_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_seedLimit_eq : pk1_26_26_2_0.seedLimit = (293493668206956672713 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0.history pk1_26_26_2_0_seedTab pk1_26_26_2_0_seedRun]; decide +kernel
private def pk1_26_26_2_0_pointTab (i : ℕ) : Mass := ML206.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 2) i k = pk1_26_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 2) pk1_26_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_pointLimit_eq : pk1_26_26_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 2) (fun _ => pk1_26_26_2_0.initialMass) pk1_26_26_2_0_pointTab pk1_26_26_2_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_26_26_2_0

section Prof_pk1_26_26_8_0
def pk1_26_26_8_0 : Profile := ⟨HS194, ML412, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_26_26_8_0_seedTab (i : ℕ) : Mass := ML413.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 0) i k = pk1_26_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_seedLimit_eq : pk1_26_26_8_0.seedLimit = (22638512863053833 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0.history pk1_26_26_8_0_seedTab pk1_26_26_8_0_seedRun]; decide +kernel
private def pk1_26_26_8_0_pointTab (i : ℕ) : Mass := ML414.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 2) i k = pk1_26_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 2) pk1_26_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_pointLimit_eq : pk1_26_26_8_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 2) (fun _ => pk1_26_26_8_0.initialMass) pk1_26_26_8_0_pointTab pk1_26_26_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_26_26_8_0

section Prof_pk1_26_2_0_0
def pk1_26_2_0_0 : Profile := ⟨HS195, ML415, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_26_2_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 0) i k = pk1_26_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_seedLimit_eq : pk1_26_2_0_0.seedLimit = (12343689836077201891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0.history pk1_26_2_0_0_seedTab pk1_26_2_0_0_seedRun]; decide +kernel
private def pk1_26_2_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 2) i k = pk1_26_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 2) pk1_26_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_pointLimit_eq : pk1_26_2_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 2) (fun _ => pk1_26_2_0_0.initialMass) pk1_26_2_0_0_pointTab pk1_26_2_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_26_2_0_0

section Prof_pk1_2_2_0_0
def pk1_2_2_0_0 : Profile := ⟨HS196, ML416, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_2_2_0_0_seedTab (i : ℕ) : Mass := ML417.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 0) i k = pk1_2_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_seedLimit_eq : pk1_2_2_0_0.seedLimit = (325989234723156052381 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0.history pk1_2_2_0_0_seedTab pk1_2_2_0_0_seedRun]; decide +kernel
private def pk1_2_2_0_0_pointTab (i : ℕ) : Mass := ML418.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 2) i k = pk1_2_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 2) pk1_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_pointLimit_eq : pk1_2_2_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 2) (fun _ => pk1_2_2_0_0.initialMass) pk1_2_2_0_0_pointTab pk1_2_2_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_2_2_0_0

section Prof_pk1_2_2_2_0
def pk1_2_2_2_0 : Profile := ⟨HS197, ML419, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_2_2_2_0_seedTab (i : ℕ) : Mass := ML420.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 0) i k = pk1_2_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_seedLimit_eq : pk1_2_2_2_0.seedLimit = (4921943160320373803239 / 4821352136685 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0.history pk1_2_2_2_0_seedTab pk1_2_2_2_0_seedRun]; decide +kernel
private def pk1_2_2_2_0_pointTab (i : ℕ) : Mass := ML421.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 2) i k = pk1_2_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 2) pk1_2_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_pointLimit_eq : pk1_2_2_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 2) (fun _ => pk1_2_2_2_0.initialMass) pk1_2_2_2_0_pointTab pk1_2_2_2_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_2_2_2_0

section Prof_pk1_30_10_0_0
def pk1_30_10_0_0 : Profile := ⟨HS198, ML422, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_10_0_0_seedTab (i : ℕ) : Mass := ML236.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 0) i k = pk1_30_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_seedLimit_eq : pk1_30_10_0_0.seedLimit = (19244652919925971247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0.history pk1_30_10_0_0_seedTab pk1_30_10_0_0_seedRun]; decide +kernel
private def pk1_30_10_0_0_pointTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 2) i k = pk1_30_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 2) pk1_30_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_pointLimit_eq : pk1_30_10_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 2) (fun _ => pk1_30_10_0_0.initialMass) pk1_30_10_0_0_pointTab pk1_30_10_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_10_0_0

section Prof_pk1_30_10_10_0
def pk1_30_10_10_0 : Profile := ⟨HS199, ML423, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_10_10_0_seedTab (i : ℕ) : Mass := ML424.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 0) i k = pk1_30_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_seedLimit_eq : pk1_30_10_10_0.seedLimit = (120819649014431511803 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0.history pk1_30_10_10_0_seedTab pk1_30_10_10_0_seedRun]; decide +kernel
private def pk1_30_10_10_0_pointTab (i : ℕ) : Mass := ML425.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 2) i k = pk1_30_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 2) pk1_30_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_pointLimit_eq : pk1_30_10_10_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 2) (fun _ => pk1_30_10_10_0.initialMass) pk1_30_10_10_0_pointTab pk1_30_10_10_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_10_10_0

section Prof_pk1_30_10_2_0
def pk1_30_10_2_0 : Profile := ⟨HS200, ML426, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_10_2_0_seedTab (i : ℕ) : Mass := ML427.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 0) i k = pk1_30_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_seedLimit_eq : pk1_30_10_2_0.seedLimit = (289160561861747853017 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0.history pk1_30_10_2_0_seedTab pk1_30_10_2_0_seedRun]; decide +kernel
private def pk1_30_10_2_0_pointTab (i : ℕ) : Mass := ML428.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 2) i k = pk1_30_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 2) pk1_30_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_pointLimit_eq : pk1_30_10_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 2) (fun _ => pk1_30_10_2_0.initialMass) pk1_30_10_2_0_pointTab pk1_30_10_2_0_pointRun]; decide +kernel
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
theorem pk1_30_10_8_0_seedLimit_eq : pk1_30_10_8_0.seedLimit = (8055581596308990713 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0.history pk1_30_10_8_0_seedTab pk1_30_10_8_0_seedRun]; decide +kernel
private def pk1_30_10_8_0_pointTab (i : ℕ) : Mass := ML241.getD i (fun _ => 0)
private theorem pk1_30_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 2) i k = pk1_30_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 2) pk1_30_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_pointLimit_eq : pk1_30_10_8_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 2) (fun _ => pk1_30_10_8_0.initialMass) pk1_30_10_8_0_pointTab pk1_30_10_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_10_8_0

section Prof_pk1_30_12_12_0
def pk1_30_12_12_0 : Profile := ⟨HS202, ML430, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_12_12_0_seedTab (i : ℕ) : Mass := ML431.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 0) i k = pk1_30_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_seedLimit_eq : pk1_30_12_12_0.seedLimit = (190464550570686847943 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0.history pk1_30_12_12_0_seedTab pk1_30_12_12_0_seedRun]; decide +kernel
private def pk1_30_12_12_0_pointTab (i : ℕ) : Mass := ML432.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 2) i k = pk1_30_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 2) pk1_30_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_pointLimit_eq : pk1_30_12_12_0.pointLimit = 668418128150 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 2) (fun _ => pk1_30_12_12_0.initialMass) pk1_30_12_12_0_pointTab pk1_30_12_12_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_12_12_0

section Prof_pk1_30_14_12_0
def pk1_30_14_12_0 : Profile := ⟨HS203, ML433, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_14_12_0_seedTab (i : ℕ) : Mass := ML434.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 0) i k = pk1_30_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_seedLimit_eq : pk1_30_14_12_0.seedLimit = (7888305008578752713 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0.history pk1_30_14_12_0_seedTab pk1_30_14_12_0_seedRun]; decide +kernel
private def pk1_30_14_12_0_pointTab (i : ℕ) : Mass := ML435.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 2) i k = pk1_30_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 2) pk1_30_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_pointLimit_eq : pk1_30_14_12_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 2) (fun _ => pk1_30_14_12_0.initialMass) pk1_30_14_12_0_pointTab pk1_30_14_12_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_14_12_0

section Prof_pk1_30_14_4_0
def pk1_30_14_4_0 : Profile := ⟨HS204, ML436, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_14_4_0_seedTab (i : ℕ) : Mass := ML437.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 0) i k = pk1_30_14_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_seedLimit_eq : pk1_30_14_4_0.seedLimit = (18854340881888749247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0.history pk1_30_14_4_0_seedTab pk1_30_14_4_0_seedRun]; decide +kernel
private def pk1_30_14_4_0_pointTab (i : ℕ) : Mass := ML438.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 2) i k = pk1_30_14_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 2) pk1_30_14_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_pointLimit_eq : pk1_30_14_4_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 2) (fun _ => pk1_30_14_4_0.initialMass) pk1_30_14_4_0_pointTab pk1_30_14_4_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_14_4_0

section Prof_pk1_30_14_8_0
def pk1_30_14_8_0 : Profile := ⟨HS205, ML439, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_14_8_0_seedTab (i : ℕ) : Mass := ML440.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 0) i k = pk1_30_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_seedLimit_eq : pk1_30_14_8_0.seedLimit = (7976824659978498713 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0.history pk1_30_14_8_0_seedTab pk1_30_14_8_0_seedRun]; decide +kernel
private def pk1_30_14_8_0_pointTab (i : ℕ) : Mass := ML441.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 2) i k = pk1_30_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 2) pk1_30_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_pointLimit_eq : pk1_30_14_8_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 2) (fun _ => pk1_30_14_8_0.initialMass) pk1_30_14_8_0_pointTab pk1_30_14_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_14_8_0

section Prof_pk1_30_18_0_0
def pk1_30_18_0_0 : Profile := ⟨HS206, ML442, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_18_0_0_seedTab (i : ℕ) : Mass := ML261.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 0) i k = pk1_30_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_seedLimit_eq : pk1_30_18_0_0.seedLimit = (12177781921302235891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0.history pk1_30_18_0_0_seedTab pk1_30_18_0_0_seedRun]; decide +kernel
private def pk1_30_18_0_0_pointTab (i : ℕ) : Mass := ML262.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 2) i k = pk1_30_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 2) pk1_30_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_pointLimit_eq : pk1_30_18_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 2) (fun _ => pk1_30_18_0_0.initialMass) pk1_30_18_0_0_pointTab pk1_30_18_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_18_0_0

section Prof_pk1_30_18_16_0
def pk1_30_18_16_0 : Profile := ⟨HS207, ML443, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_18_16_0_seedTab (i : ℕ) : Mass := ML264.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 0) i k = pk1_30_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_seedLimit_eq : pk1_30_18_16_0.seedLimit = (12177781921302235891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0.history pk1_30_18_16_0_seedTab pk1_30_18_16_0_seedRun]; decide +kernel
private def pk1_30_18_16_0_pointTab (i : ℕ) : Mass := ML265.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 2) i k = pk1_30_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 2) pk1_30_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_pointLimit_eq : pk1_30_18_16_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 2) (fun _ => pk1_30_18_16_0.initialMass) pk1_30_18_16_0_pointTab pk1_30_18_16_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_18_16_0

section Prof_pk1_30_18_2_0
def pk1_30_18_2_0 : Profile := ⟨HS208, ML444, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_18_2_0_seedTab (i : ℕ) : Mass := ML269.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 0) i k = pk1_30_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_seedLimit_eq : pk1_30_18_2_0.seedLimit = (183279386431281299821 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0.history pk1_30_18_2_0_seedTab pk1_30_18_2_0_seedRun]; decide +kernel
private def pk1_30_18_2_0_pointTab (i : ℕ) : Mass := ML270.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 2) i k = pk1_30_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 2) pk1_30_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_pointLimit_eq : pk1_30_18_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 2) (fun _ => pk1_30_18_2_0.initialMass) pk1_30_18_2_0_pointTab pk1_30_18_2_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_18_2_0

section Prof_pk1_30_22_16_0
def pk1_30_22_16_0 : Profile := ⟨HS209, ML445, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_22_16_0_seedTab (i : ℕ) : Mass := ML446.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 0) i k = pk1_30_22_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_seedLimit_eq : pk1_30_22_16_0.seedLimit = (12064021902158191891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0.history pk1_30_22_16_0_seedTab pk1_30_22_16_0_seedRun]; decide +kernel
private def pk1_30_22_16_0_pointTab (i : ℕ) : Mass := ML447.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 2) i k = pk1_30_22_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 2) pk1_30_22_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_pointLimit_eq : pk1_30_22_16_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 2) (fun _ => pk1_30_22_16_0.initialMass) pk1_30_22_16_0_pointTab pk1_30_22_16_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_22_16_0

section Prof_pk1_30_24_0_0
def pk1_30_24_0_0 : Profile := ⟨HS210, ML448, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_24_0_0_seedTab (i : ℕ) : Mass := ML278.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 0) i k = pk1_30_24_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_seedLimit_eq : pk1_30_24_0_0.seedLimit = (463369823202876702317 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0.history pk1_30_24_0_0_seedTab pk1_30_24_0_0_seedRun]; decide +kernel
private def pk1_30_24_0_0_pointTab (i : ℕ) : Mass := ML279.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 2) i k = pk1_30_24_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 2) pk1_30_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_pointLimit_eq : pk1_30_24_0_0.pointLimit = 668418128150 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 2) (fun _ => pk1_30_24_0_0.initialMass) pk1_30_24_0_0_pointTab pk1_30_24_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_24_0_0

section Prof_pk1_30_26_0_0
def pk1_30_26_0_0 : Profile := ⟨HS211, ML449, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_26_0_0_seedTab (i : ℕ) : Mass := ML450.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 0) i k = pk1_30_26_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_seedLimit_eq : pk1_30_26_0_0.seedLimit = (19244652919925971247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0.history pk1_30_26_0_0_seedTab pk1_30_26_0_0_seedRun]; decide +kernel
private def pk1_30_26_0_0_pointTab (i : ℕ) : Mass := ML451.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 2) i k = pk1_30_26_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 2) pk1_30_26_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_pointLimit_eq : pk1_30_26_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 2) (fun _ => pk1_30_26_0_0.initialMass) pk1_30_26_0_0_pointTab pk1_30_26_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_26_0_0

section Prof_pk1_30_26_10_0
def pk1_30_26_10_0 : Profile := ⟨HS212, ML452, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_26_10_0_seedTab (i : ℕ) : Mass := ML453.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 0) i k = pk1_30_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_seedLimit_eq : pk1_30_26_10_0.seedLimit = (120657319896147189803 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0.history pk1_30_26_10_0_seedTab pk1_30_26_10_0_seedRun]; decide +kernel
private def pk1_30_26_10_0_pointTab (i : ℕ) : Mass := ML454.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 2) i k = pk1_30_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 2) pk1_30_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_pointLimit_eq : pk1_30_26_10_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 2) (fun _ => pk1_30_26_10_0.initialMass) pk1_30_26_10_0_pointTab pk1_30_26_10_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_26_10_0

section Prof_pk1_30_26_16_0
def pk1_30_26_16_0 : Profile := ⟨HS213, ML455, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_26_16_0_seedTab (i : ℕ) : Mass := ML456.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 0) i k = pk1_30_26_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_seedLimit_eq : pk1_30_26_16_0.seedLimit = (19244652919925971247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0.history pk1_30_26_16_0_seedTab pk1_30_26_16_0_seedRun]; decide +kernel
private def pk1_30_26_16_0_pointTab (i : ℕ) : Mass := ML457.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 2) i k = pk1_30_26_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 2) pk1_30_26_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_pointLimit_eq : pk1_30_26_16_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 2) (fun _ => pk1_30_26_16_0.initialMass) pk1_30_26_16_0_pointTab pk1_30_26_16_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_26_16_0

section Prof_pk1_30_26_24_0
def pk1_30_26_24_0 : Profile := ⟨HS214, ML458, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_26_24_0_seedTab (i : ℕ) : Mass := ML285.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 0) i k = pk1_30_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_seedLimit_eq : pk1_30_26_24_0.seedLimit = (2681791170799413571 / 2686516875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0.history pk1_30_26_24_0_seedTab pk1_30_26_24_0_seedRun]; decide +kernel
private def pk1_30_26_24_0_pointTab (i : ℕ) : Mass := ML286.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 2) i k = pk1_30_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 2) pk1_30_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_pointLimit_eq : pk1_30_26_24_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 2) (fun _ => pk1_30_26_24_0.initialMass) pk1_30_26_24_0_pointTab pk1_30_26_24_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_26_24_0

section Prof_pk1_30_26_26_0
def pk1_30_26_26_0 : Profile := ⟨HS215, ML459, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_26_26_0_seedTab (i : ℕ) : Mass := ML460.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 0) i k = pk1_30_26_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_seedLimit_eq : pk1_30_26_26_0.seedLimit = (40218201571254168601 / 43435604835 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0.history pk1_30_26_26_0_seedTab pk1_30_26_26_0_seedRun]; decide +kernel
private def pk1_30_26_26_0_pointTab (i : ℕ) : Mass := ML461.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 2) i k = pk1_30_26_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 2) pk1_30_26_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_pointLimit_eq : pk1_30_26_26_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 2) (fun _ => pk1_30_26_26_0.initialMass) pk1_30_26_26_0_pointTab pk1_30_26_26_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_26_26_0

section Prof_pk1_30_26_2_0
def pk1_30_26_2_0 : Profile := ⟨HS216, ML462, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_26_2_0_seedTab (i : ℕ) : Mass := ML288.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 0) i k = pk1_30_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_seedLimit_eq : pk1_30_26_2_0.seedLimit = (289160561861747853017 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0.history pk1_30_26_2_0_seedTab pk1_30_26_2_0_seedRun]; decide +kernel
private def pk1_30_26_2_0_pointTab (i : ℕ) : Mass := ML289.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 2) i k = pk1_30_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 2) pk1_30_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_pointLimit_eq : pk1_30_26_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 2) (fun _ => pk1_30_26_2_0.initialMass) pk1_30_26_2_0_pointTab pk1_30_26_2_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_26_2_0

section Prof_pk1_30_26_8_0
def pk1_30_26_8_0 : Profile := ⟨HS217, ML463, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_26_8_0_seedTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 0) i k = pk1_30_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_seedLimit_eq : pk1_30_26_8_0.seedLimit = (8045541447973740713 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0.history pk1_30_26_8_0_seedTab pk1_30_26_8_0_seedRun]; decide +kernel
private def pk1_30_26_8_0_pointTab (i : ℕ) : Mass := ML292.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 2) i k = pk1_30_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 2) pk1_30_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_pointLimit_eq : pk1_30_26_8_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 2) (fun _ => pk1_30_26_8_0.initialMass) pk1_30_26_8_0_pointTab pk1_30_26_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_26_8_0

section Prof_pk1_30_2_0_0
def pk1_30_2_0_0 : Profile := ⟨HS218, ML464, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_2_0_0_seedTab (i : ℕ) : Mass := ML320.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 0) i k = pk1_30_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_seedLimit_eq : pk1_30_2_0_0.seedLimit = (12177781921302235891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0.history pk1_30_2_0_0_seedTab pk1_30_2_0_0_seedRun]; decide +kernel
private def pk1_30_2_0_0_pointTab (i : ℕ) : Mass := ML321.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 2) i k = pk1_30_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 2) pk1_30_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_pointLimit_eq : pk1_30_2_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 2) (fun _ => pk1_30_2_0_0.initialMass) pk1_30_2_0_0_pointTab pk1_30_2_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_2_0_0

section Prof_pk1_30_2_2_0
def pk1_30_2_2_0 : Profile := ⟨HS219, ML465, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_2_2_0_seedTab (i : ℕ) : Mass := ML324.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 0) i k = pk1_30_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_seedLimit_eq : pk1_30_2_2_0.seedLimit = (183279386431281299821 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0.history pk1_30_2_2_0_seedTab pk1_30_2_2_0_seedRun]; decide +kernel
private def pk1_30_2_2_0_pointTab (i : ℕ) : Mass := ML325.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 2) i k = pk1_30_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 2) pk1_30_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_pointLimit_eq : pk1_30_2_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 2) (fun _ => pk1_30_2_2_0.initialMass) pk1_30_2_2_0_pointTab pk1_30_2_2_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_2_2_0

section Prof_pk1_30_30_0_0
def pk1_30_30_0_0 : Profile := ⟨HS220, ML466, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_0_0_seedTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 0) i k = pk1_30_30_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_seedLimit_eq : pk1_30_30_0_0.seedLimit = (19060886735154823247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0.history pk1_30_30_0_0_seedTab pk1_30_30_0_0_seedRun]; decide +kernel
private def pk1_30_30_0_0_pointTab (i : ℕ) : Mass := ML295.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 2) i k = pk1_30_30_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 2) pk1_30_30_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_pointLimit_eq : pk1_30_30_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 2) (fun _ => pk1_30_30_0_0.initialMass) pk1_30_30_0_0_pointTab pk1_30_30_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_30_0_0

section Prof_pk1_30_30_10_0
def pk1_30_30_10_0 : Profile := ⟨HS221, ML467, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_10_0_seedTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 0) i k = pk1_30_30_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_seedLimit_eq : pk1_30_30_10_0.seedLimit = (119383977749555795147 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0.history pk1_30_30_10_0_seedTab pk1_30_30_10_0_seedRun]; decide +kernel
private def pk1_30_30_10_0_pointTab (i : ℕ) : Mass := ML298.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 2) i k = pk1_30_30_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 2) pk1_30_30_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_pointLimit_eq : pk1_30_30_10_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 2) (fun _ => pk1_30_30_10_0.initialMass) pk1_30_30_10_0_pointTab pk1_30_30_10_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_30_30_10_0

section Prof_pk1_30_30_12_0
def pk1_30_30_12_0 : Profile := ⟨HS222, ML468, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_12_0_seedTab (i : ℕ) : Mass := ML469.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 0) i k = pk1_30_30_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_seedLimit_eq : pk1_30_30_12_0.seedLimit = (7878264860243502713 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0.history pk1_30_30_12_0_seedTab pk1_30_30_12_0_seedRun]; decide +kernel
private def pk1_30_30_12_0_pointTab (i : ℕ) : Mass := ML470.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 2) i k = pk1_30_30_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 2) pk1_30_30_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_pointLimit_eq : pk1_30_30_12_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 2) (fun _ => pk1_30_30_12_0.initialMass) pk1_30_30_12_0_pointTab pk1_30_30_12_0_pointRun]; decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,43222661946,0,221432255],
![0,0,0,0],
![1451007582143,112401877943,7708194614,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,774270071],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9983323338,0,221136809],
![0,0,0,0],
![0,392462166623,69586329814,1660594696],
![5963871125021,0,0,0],
![39109023650308,0,0,0],
![0,996136883764,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416707996,108306396042,31514293655,378136459]
  | some i => match i.val with
    | 1 => ![448961405522,132141405468,16819776576,402054099]
    | 3 => ![414257554518,122050107977,19103189833,437450698]
    | 4 => ![414257554518,132141405468,16819776576,437450698]
    | 5 => ![1065815785806,96834566289,16819776679,568661411]
    | 7 => ![1158822214549,96841355076,16825629903,519071926]
    | 9 => ![1046388546821,94976737029,17793027688,579053928]
    | 10 => ![1158419071238,96834566289,16819776679,519275365]
    | 12 => ![1003619468656,95279163473,17359052217,604980533]
    | 13 => ![1179812614552,97218071984,21035877563,509535595]
    | 15 => ![2351988337511,96834566289,16819776679,519275365]
    | 16 => ![3790068811637,123921229579,44291058902,294454187]
    | 17 => ![1977503553801,96834566289,16819776679,519275365]
    | 18 => ![3003587183534,128671203531,37054080294,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132119283626,16815981605,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 164585535, 164585535, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 104551248, 104551248, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2328660, 2328660, 3090050, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5325494, 6318346, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,122029615954,19099026074,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 179907510, 179907510, 138176346, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 104551248, 107087886, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2116691, 2116691, 2815104, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 3774113, 3685893, 2736602, 2239129]⟩,
⟨67524,132119283626,16815981605,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 164585535, 164585535, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 104551248, 104551248, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2328660, 2328660, 3090050, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5325494, 6406264, 3774113, 3774113, 2736602, 2239129]⟩,
⟨52162,96818146763,16816038175,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 72206010, 104551248, 104551248, 142866985, 169960505],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5561016, 3774113, 3774113, 2712073, 2239129]⟩,
⟨53724,96824934454,16821886276,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 164624811, 164624811, 126438603, 80423193, 80423193, 80423193, 151414130, 80423193, 80423193, 80423193, 151414130, 75242558, 74500551, 104557750, 104557750, 143143811, 169967007],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2328006, 2328006, 3089205, 4965988, 4965988, 4965988, 2548055, 4965988, 4965988, 4965988, 2548055, 5324252, 5378315, 3773887, 3773887, 2705992, 2239021]⟩,
⟨51492,94960617556,17789134967,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 171116166, 171116166, 131424231, 83594379, 83594379, 83594379, 157384574, 83594379, 83594379, 83594379, 157384574, 78209465, 71726722, 104551248, 104551248, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2222898, 2222898, 2963415, 4777337, 4777337, 4777337, 2448606, 4777337, 4777337, 4777337, 2448606, 5118970, 5599178, 3774113, 3774113, 2713343, 2228108]⟩,
⟨54930,96818146763,16816036711,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 146945235, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74490605, 104551248, 104551248, 143142611, 169960505],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2622493, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5379107, 3774113, 3774113, 2706019, 2239129]⟩,
⟨51440,95262995155,17355222238,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 168204138, 168204138, 129187674, 82171782, 82171782, 82171782, 154706227, 82171782, 82171782, 82171782, 154706227, 76878508, 70671579, 105150328, 105150328, 142681863, 170559585],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2268385, 2268385, 3012542, 4861966, 4861966, 4861966, 2493219, 4861966, 4861966, 4861966, 2493219, 5211060, 5683193, 3753278, 3753278, 2716139, 2229622]⟩,
⟨59598,97201590519,21031418092,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 192876072, 192876072, 148136737, 91721345, 91721345, 91721345, 168787236, 91721345, 91721345, 91721345, 168787236, 88154944, 75018400, 109234904, 109234904, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 1960020, 1960020, 2602646, 4336508, 4336508, 4336508, 2258672, 4336508, 4336508, 4336508, 2258672, 4516683, 5339761, 3611224, 3611224, 2704620, 2224825]⟩,
⟨49350,96818146763,16816050106,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 103936881, 104551248, 104551248, 146695169, 169960505],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801026, 3801026, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 3795480, 3774113, 3774113, 2627986, 2239129]⟩,
⟨29424,123900435356,44282981310,0,0,0,0,[191537062, 191537062, 191537062, 191537062, 191537062, 191537062, 202924353, 233134657, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 139415437, 135069026, 135069026, 150975494, 176271823],[1976196, 1976196, 1976196, 1976196, 1976196, 1976196, 1838628, 1589787, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 2787887, 2883357, 2883357, 2555361, 2160613]⟩,
⟨50208,96818146763,16816042783,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 104551248, 104551248, 145580547, 169960505],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801026, 3801026, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4186125, 3774113, 3774113, 2652469, 2239129]⟩,
⟨47855,128649642152,37047087950,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 189478738, 189478738, 202924353, 202924353, 202924353, 146733229, 146733229, 146733229, 202924353, 146733229, 146733229, 146733229, 202924353, 137281088, 120012328, 127029485, 127029485, 148634598, 174670335],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2001062, 2001062, 1838628, 1838628, 1838628, 2627150, 2627150, 2627150, 1838628, 2627150, 2627150, 2627150, 1838628, 2834768, 3269177, 3072657, 3072657, 2594354, 2179961]⟩,
⟨75098,108288123730,31508042158,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 250671240, 250671240, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 84408197, 115230511, 120875350, 144339123, 171731653],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3606476, 3606476, 1445339, 1445339, 1995807, 3826561, 3826561, 3826561, 1995807, 3826561, 3826561, 3826561, 1995807, 3826561, 4728924, 3403095, 3245007, 2679737, 2215463]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_18_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_0_0 lg mn ≤ 117756532523129018 := by decide +kernel
theorem cert : Cert pk1_18_2_0_0 ![5000000000000,1490000000000,0,0] 117756532523129018 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_0_0 117756532523129018 ≤ 120275079336986782 := by decide +kernel
end pk1_18_2_0_0_v

namespace pk1_18_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111374007625,0,0,477140014],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![501920396199,57550671822,0,933068776],
![0,0,0,0],
![1524031499328,109386104160,6421139480,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9921878771,0,221136810],
![0,0,0,0],
![0,390418316136,70394658523,1627293881],
![5963871125021,0,0,0],
![39109023650308,0,0,0],
![0,994629710454,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890528778,94942787124,27717358495,452920975]
  | some i => match i.val with
    | 1 => ![448961405522,130025725916,17298502955,402054099]
    | 3 => ![414257555006,120091581965,19546356652,437450718]
    | 4 => ![414257555006,128854986457,17563412669,437450718]
    | 5 => ![763108821715,89134798558,17298502972,644683431]
    | 7 => ![822433872345,86397070578,18481320476,574080820]
    | 9 => ![749842192761,89134798558,17298502972,644683431]
    | 10 => ![822623064695,86395864671,18523107872,573932292]
    | 12 => ![725617752290,89276611614,17298502972,655306358]
    | 13 => ![850192918227,87217379347,23149551334,554621258]
    | 15 => ![1812519431265,86116327257,17955869132,592351673]
    | 16 => ![3621630765569,115454313006,45546331258,310776402]
    | 17 => ![1812519431265,86116500853,17955869132,592351673]
    | 18 => ![1824483150728,110117336043,29009493636,332400310]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130003945772,17294630667,140361184,2767113,103142248,3829079,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 159161568, 159161568, 122242596, 77754257, 77754257, 77754257, 143559294, 77754257, 77754257, 77754257, 143559294, 72745547, 63805705, 104551248, 104551248, 141853527, 169960505],[5745530, 5745530, 5745530, 5745530, 5745530, 5745530, 6850887, 6850887, 2419006, 2419006, 3206717, 5150466, 5150466, 5150466, 2696866, 5150466, 5150466, 5150466, 2696866, 5518056, 6318346, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,120071406259,19542121318,129511539,3005428,95169554,4166189,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 174244931, 174244931, 133827241, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 104551248, 107048383, 141750234, 169960505],[6138183, 6138183, 6138183, 6138183, 6138183, 6138183, 7090910, 7090910, 2185100, 2185100, 2910633, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 3774113, 3687267, 2736602, 2239129]⟩,
⟨67524,128833395396,17559497596,129511539,3005428,95169554,4166189,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 160939144, 160939144, 123607847, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 73557997, 62949534, 104551248, 104845535, 141750234, 169960505],[6138183, 6138183, 6138183, 6138183, 6138183, 6138183, 7090910, 7090910, 2389397, 2389397, 3168482, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5453365, 6406264, 3774113, 3763878, 2736602, 2239129]⟩,
⟨52162,89119622601,17294687150,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 159161568, 159161568, 122242596, 77754257, 77754257, 77754257, 146389282, 77754257, 77754257, 77754257, 146389282, 72745547, 68808279, 104551248, 104551248, 142457065, 169960505],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5719223, 5719223, 2419006, 2419006, 3206717, 5150466, 5150466, 5150466, 2634705, 5150466, 5150466, 5150466, 2634705, 5518056, 5843290, 3774113, 3774113, 2721077, 2239129]⟩,
⟨53724,86382336785,18477309443,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73512075, 73512075, 167098414, 167098414, 128338421, 81631601, 81631601, 81631601, 153689220, 81631601, 81631601, 81631601, 153689220, 76373124, 70271873, 105865237, 105865237, 142633641, 170564874],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5457022, 5457022, 2286803, 2286803, 3035999, 4894101, 4894101, 4894101, 2510159, 4894101, 4894101, 4894101, 2510159, 5246028, 5715019, 3728415, 3728415, 2717198, 2229558]⟩,
⟨51492,89119622601,17294690120,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 159161568, 159161568, 122242596, 77754257, 77754257, 77754257, 146389282, 77754257, 77754257, 77754257, 146389282, 72745547, 68480982, 104551248, 104551248, 142417578, 169960505],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5782063, 5782063, 2419006, 2419006, 3206717, 5150466, 5150466, 5150466, 2634705, 5150466, 5150466, 5150466, 2634705, 5518056, 5873005, 3774113, 3774113, 2721944, 2239129]⟩,
⟨54930,86381131073,18519092803,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 167378813, 167378813, 128553778, 81768583, 81768583, 81768583, 153947118, 81768583, 81768583, 81768583, 153947118, 76501281, 70276544, 105869990, 105869990, 142634204, 170565259],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5456185, 5456185, 2282132, 2282132, 3029968, 4885952, 4885952, 4885952, 2505863, 4885952, 4885952, 4885952, 2505863, 5237160, 5714647, 3728250, 3728250, 2717186, 2229554]⟩,
⟨51440,89261412753,17294682772,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 159161568, 159161568, 122242596, 77754257, 77754257, 77754257, 146389282, 77754257, 77754257, 77754257, 146389282, 72745547, 67883344, 104551248, 104551248, 142345476, 169960505],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5904143, 5904143, 2419006, 2419006, 3206717, 5150466, 5150466, 5150466, 2634705, 5150466, 5150466, 5150466, 2634705, 5518056, 5927265, 3774113, 3774113, 2723528, 2239129]⟩,
⟨59598,87202513067,23144750490,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 198422799, 198422799, 152396840, 86755313, 86755313, 86755313, 159648657, 86755313, 86755313, 86755313, 159648657, 86755313, 70956709, 107601627, 107601627, 142716263, 170621399],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5337373, 5337373, 1893011, 1893011, 2531686, 4589296, 4589296, 4589296, 2410893, 4589296, 4589296, 4589296, 2410893, 4589296, 5660490, 3668026, 3668026, 2715383, 2228875]⟩,
⟨49350,86101638805,17951959071,0,0,0,0,[101221475, 101221475, 101221475, 101221475, 101221475, 101221475, 110817275, 110817275, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 94698049, 105281514, 105281514, 145580547, 170690771],[3910295, 3910295, 3910295, 3910295, 3910295, 3910295, 3556192, 3556192, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 4186125, 3748716, 3748716, 2652469, 2228037]⟩,
⟨29424,115434886253,45538050930,0,0,0,0,[182469420, 182469420, 182469420, 182469420, 182469420, 182469420, 202924353, 202924353, 202924353, 202924353, 202924353, 170352280, 170352280, 170352280, 202924353, 170352280, 170352280, 170352280, 202924353, 159378667, 139330224, 135931689, 135931689, 150965214, 176264790],[2085741, 2085741, 2085741, 2085741, 2085741, 2085741, 1838628, 1838628, 1838628, 1838628, 1838628, 2232603, 2232603, 2232603, 1838628, 2232603, 2232603, 2232603, 1838628, 2415390, 2789758, 2864408, 2864408, 2555533, 2160698]⟩,
⟨50208,86101812374,17951951749,0,0,0,0,[101221475, 101221475, 101221475, 101221475, 101221475, 101221475, 110817275, 110817275, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 94698049, 105281514, 105281514, 145580547, 170669230],[3910295, 3910295, 3910295, 3910295, 3910295, 3910295, 3556192, 3556192, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 4186125, 3748716, 3748716, 2652469, 2228298]⟩,
⟨47855,110098771251,29003800552,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 129133695, 129133695, 202924353, 202924353, 170456466, 116143564, 116143564, 116143564, 202924353, 116143564, 116143564, 116143564, 213729435, 108661923, 94993204, 117560958, 117560958, 145616156, 172605315],[2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 3013727, 3013727, 1838628, 1838628, 2230868, 3377524, 3377524, 3377524, 1838628, 3377524, 3377524, 3377524, 1749627, 3631151, 4173645, 3337829, 3337829, 2651687, 2204908]⟩,
⟨66114,94926673134,27711767398,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 202924353, 202924353, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 75340650, 110717895, 116125528, 143245165, 170983239],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4698683, 4698683, 1838628, 1838628, 2246595, 4316603, 4316603, 4316603, 2246595, 4316603, 4316603, 4316603, 2246595, 4316603, 5317465, 3559648, 3378029, 2703766, 2224504]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_18_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_2_0 lg mn ≤ 108888276682829578 := by decide +kernel
theorem cert : Cert pk1_18_2_2_0 ![5000000000000,1490000000000,0,0] 108888276682829578 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_2_0 108888276682829578 ≤ 111306271873196132 := by decide +kernel
end pk1_18_2_2_0_v

namespace pk1_22_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,23228843708,0,293818893],
![0,0,0,0],
![1558354328541,132991340393,7557008421,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,712298141],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9921878771,0,221139141],
![0,0,0,0],
![0,337091773089,65289164127,1834037238],
![4418068941934,0,0,0],
![39369631213579,0,0,0],
![0,1072465146449,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416720947,109850608447,31210455536,378136459]
  | some i => match i.val with
    | 1 => ![448961391997,132141405468,16819776575,402054099]
    | 3 => ![414257564013,122050107977,19103189832,437450760]
    | 4 => ![414257564013,132141405468,16819776575,437450760]
    | 5 => ![1065815782767,96832995220,16820000177,566135063]
    | 7 => ![1158822202278,96841355076,16825629878,519071795]
    | 9 => ![1046388546821,96832839757,17793027692,578060137]
    | 10 => ![1158419082412,96834154683,16819776575,519319342]
    | 12 => ![1003619471304,98040099602,17359052217,604312031]
    | 13 => ![1179812615932,97218094654,21035877239,508473790]
    | 15 => ![2998354752288,96832995220,16820000177,519309440]
    | 16 => ![3980980729964,130923487116,44442245422,273956488]
    | 17 => ![2542900130194,96832995220,16820000177,519309440]
    | 18 => ![3031270413481,128671203531,35703283275,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132119283626,16815981604,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 163571058, 163571058, 125629295, 72253512, 72253512, 72253512, 150444959, 72253512, 72253512, 72253512, 150444959, 72253512, 59095763, 99609600, 99609600, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2345558, 2345558, 3111870, 5557233, 5557233, 5557233, 2564199, 5557233, 5557233, 5557233, 2564199, 5557233, 6835641, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,122029615954,19099026073,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 178893032, 178893032, 137397204, 71206714, 71206714, 71206714, 162706312, 71206714, 71206714, 71206714, 162706312, 71206714, 58239593, 99609600, 102146238, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2128947, 2128947, 2832218, 5640583, 5640583, 5640583, 2359962, 5640583, 5640583, 5640583, 2359962, 5640583, 6936189, 3978450, 3871193, 2833107, 2311701]⟩,
⟨67524,132119283626,16815981604,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 163571058, 163571058, 125629295, 71206714, 71206714, 71206714, 150444959, 71206714, 71206714, 71206714, 150444959, 71206714, 58239593, 99609600, 99609600, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2345558, 2345558, 3111870, 5640583, 5640583, 5640583, 2564199, 5640583, 5640583, 5640583, 2564199, 5640583, 6936189, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,96816575947,16816261637,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 67496069, 99609848, 99609848, 138473479, 165603908],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 5962425, 3978440, 3978440, 2808577, 2311697]⟩,
⟨53724,96824934454,16821886251,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 163610334, 163610334, 125659461, 79927596, 79927596, 79927596, 150481083, 79927596, 79927596, 79927596, 150481083, 74778885, 69790609, 99616102, 99616102, 138750305, 165610162],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2344904, 2344904, 3111025, 5000092, 5000092, 5000092, 2563597, 5000092, 5000092, 5000092, 2563597, 5356333, 5754105, 3978175, 3978175, 2802497, 2311593]⟩,
⟨51492,96816420510,17789134971,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 170101688, 170101688, 130645089, 81938155, 81938155, 81938155, 156451527, 81938155, 81938155, 81938155, 146945235, 77745793, 67016781, 99609600, 98066002, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2236777, 2236777, 2980529, 4875864, 4875864, 4875864, 2464147, 4875864, 4875864, 4875864, 2622493, 5151052, 6005939, 3978450, 4043718, 2809847, 2299634]⟩,
⟨54930,96817735223,16816036607,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 163571058, 163571058, 125629295, 79908408, 79908408, 79908408, 150444959, 79908408, 79908408, 79908408, 150444959, 74760934, 69780664, 99609600, 99609600, 138749105, 165603660],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2345558, 2345558, 3111870, 5001420, 5001420, 5001420, 2564199, 5001420, 5001420, 5001420, 2564199, 5357583, 5755008, 3978450, 3978450, 2802523, 2311701]⟩,
⟨51440,98023485373,17355222238,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 167189661, 167189661, 128408532, 80648082, 80648082, 80648082, 153773180, 80648082, 80648082, 80648082, 153773180, 76414836, 65961638, 100208680, 100208680, 138288357, 166202740],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2285283, 2285283, 3034036, 4952609, 4952609, 4952609, 2508761, 4952609, 4952609, 4952609, 2508761, 5243141, 6101735, 3953119, 3953119, 2812643, 2301722]⟩,
⟨59598,97201613185,21031417768,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 170456466, 191861595, 147357594, 85962729, 85962729, 85962729, 176465268, 85962729, 85962729, 85962729, 170456466, 85962729, 70308459, 100506244, 100506244, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2230868, 1972276, 2615625, 4636446, 4636446, 4636446, 2158276, 4636446, 4636446, 4636446, 2230868, 4636446, 5712106, 3940537, 3940537, 2801124, 2295108]⟩,
⟨49350,96816575947,16816273567,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807108, 103807108, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 115173298, 99609848, 99609848, 144225518, 165603908],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800967, 3800967, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 3404697, 3978440, 3978440, 2682232, 2311697]⟩,
⟨29424,130901561977,44434143412,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 139415437, 130295331, 130295331, 147150221, 172303726],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 2230868, 2413767, 2787887, 2988212, 2988212, 2619079, 2208551]⟩,
⟨50208,96816575947,16816266245,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807108, 103807108, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 103936881, 99609848, 99609848, 142869896, 165603908],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800967, 3800967, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 3795480, 3978440, 3978440, 2712009, 2311697]⟩,
⟨47855,128649642152,35696509095,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671240, 202924353, 170456466, 141809641, 141809641, 141809641, 202924353, 141809641, 141809641, 141809641, 202924353, 132674664, 115985351, 120587240, 120587240, 144323489, 170369861],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1445339, 1838628, 2230868, 2735298, 2735298, 2735298, 1838628, 2735298, 2735298, 2735298, 1838628, 2935949, 3381955, 3253076, 3253076, 2680080, 2232311]⟩,
⟨75098,109832086733,31204253111,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 250671240, 199793789, 97443176, 97443176, 97443176, 202924353, 97443176, 97443176, 97443176, 202924353, 97443176, 79698256, 112390814, 115596169, 139945617, 167374808],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3402587, 3402587, 1838628, 1445339, 1876448, 4070053, 4070053, 4070053, 1838628, 4070053, 4070053, 4070053, 1838628, 4070053, 5015960, 3501467, 3392854, 2776241, 2282199]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_22_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_18_0_0 lg mn ≤ 115188993298811944 := by decide +kernel
theorem cert : Cert pk1_22_18_0_0 ![5000000000000,1490000000000,0,0] 115188993298811944 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_18_0_0 115188993298811944 ≤ 117707540112669708 := by decide +kernel
end pk1_22_18_0_0_v

namespace pk1_22_22_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116233592],
![0,0,0,0],
![1391781548337,174965210936,6422566213,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2919831724],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,330571406116,67020369163,0],
![4696343373905,0,0,0],
![39369631213579,0,0,0],
![0,1070886643211,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416720947,111962732067,30794858056,378136459]
  | some i => match i.val with
    | 1 => ![448961391997,134778734114,16223013715,402054099]
    | 3 => ![414257573091,124491534773,18550755058,437450698]
    | 4 => ![414257573091,134778734114,16223013715,437450698]
    | 5 => ![1065815789617,95179906613,16392770501,591539823]
    | 7 => ![1158822200066,96841356652,16825630067,519071641]
    | 9 => ![1046388546821,94976730278,17793027650,605467535]
    | 10 => ![1158419069912,96834123262,16819776568,519319188]
    | 12 => ![1003619624609,94530058666,17359052157,669180939]
    | 13 => ![1179812614552,97218078963,21035877251,508473904]
    | 15 => ![2133345106842,96109876829,16223013811,544547439]
    | 16 => ![3815222611532,128671204009,41490826261,308611462]
    | 17 => ![1867297864882,96109876829,16223013811,544547439]
    | 18 => ![3047055661522,141479912903,34422375645,332400310]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134756186324,16219315126,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 151954466, 151954466, 116707300, 63859711, 63859711, 63859711, 139760594, 63859711, 63859711, 63859711, 139760594, 63859711, 52230518, 99609600, 99609600, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 5192496, 5192496, 2539055, 2539055, 3361736, 6312800, 6312800, 6312800, 2780305, 6312800, 6312800, 6312800, 2780305, 6312800, 7758929, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,124470648442,18546680522,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 167573885, 167573885, 128703658, 62812913, 62812913, 62812913, 154126604, 62812913, 62812913, 62812913, 154126604, 62812913, 51374348, 99609600, 102195482, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 5461516, 5461516, 2278883, 2278883, 3025771, 6420293, 6420293, 6420293, 2502874, 6420293, 6420293, 6420293, 2502874, 6420293, 7893861, 3978450, 3869111, 2833107, 2311701]⟩,
⟨67524,134756186324,16219315126,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 151954466, 151954466, 116707300, 62812913, 62812913, 62812913, 139760594, 62812913, 62812913, 62812913, 139760594, 62812913, 51374348, 99609600, 99609600, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 5461516, 5461516, 2539055, 2539055, 3361736, 6420293, 6420293, 6420293, 2780305, 6420293, 6420293, 6420293, 2780305, 6420293, 7893861, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,95163754327,16389100962,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 91078932, 91078932, 153093554, 146945235, 117582167, 74130356, 74130356, 74130356, 140808274, 74130356, 74130356, 74130356, 140808274, 69972136, 60630824, 99798182, 99798182, 138473479, 165792242],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4368963, 4368963, 2520081, 2622493, 3337235, 5407792, 5407792, 5407792, 2757293, 5407792, 5407792, 5407792, 2757293, 5738885, 6658622, 3970476, 3970476, 2808577, 2308560]⟩,
⟨53724,96824936029,16821886440,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 155998091, 155998091, 119812971, 76208828, 76208828, 76208828, 143479731, 76208828, 76208828, 76208828, 143479731, 71299670, 62925364, 100279045, 100279045, 138750305, 166273105],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 3921599, 3921599, 2471700, 2471700, 3274760, 5257395, 5257395, 5257395, 2698614, 5257395, 5257395, 5257395, 2698614, 5633182, 6408746, 3950144, 3950144, 2802497, 2300550]⟩,
⟨51492,94960610806,17789134929,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 162489446, 162489446, 124798599, 73544354, 73544354, 73544354, 149450175, 73544354, 73544354, 73544354, 149450175, 73544354, 60151536, 100649105, 100649105, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4454937, 4454937, 2363574, 2363574, 3135134, 5454451, 5454451, 5454451, 2580769, 5454451, 5454451, 5454451, 2580769, 5454451, 6713892, 3934497, 3934497, 2809847, 2299634]⟩,
⟨54930,96817703807,16816036600,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 146945235, 155958815, 119782806, 76189641, 76189641, 76189641, 143443607, 76189641, 76189641, 76189641, 143443607, 71281719, 62915418, 100272542, 100272542, 138749105, 166266602],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3923154, 3923154, 2622493, 2472355, 3275605, 5258723, 5258723, 5258723, 2699407, 5258723, 5258723, 5258723, 2699407, 5634611, 6409767, 3950419, 3950419, 2802523, 2300658]⟩,
⟨51440,94514011334,17355222178,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 159577419, 159577419, 122562042, 72254281, 72254281, 72254281, 146771829, 72254281, 72254281, 72254281, 146771829, 72254281, 59096393, 99609600, 99609600, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4848229, 4848229, 2412080, 2412080, 3197771, 5557172, 5557172, 5557172, 2626302, 5557172, 5557172, 5557172, 2626302, 5557172, 6835569, 3978450, 3978450, 2812643, 2301084]⟩,
⟨59598,97201597497,21031417780,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102500583, 184249353, 184249353, 141511105, 77568928, 77568928, 77568928, 169463916, 77568928, 77568928, 77568928, 169463916, 77568928, 63443213, 104818115, 104818115, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 3840599, 3856211, 2064238, 2064238, 2741855, 5163289, 5163289, 5163289, 2247401, 5163289, 5163289, 5163289, 2247401, 5163289, 6355569, 3764832, 3764832, 2801124, 2295108]⟩,
⟨49350,96093574346,16219383619,0,0,0,0,[108858282, 108858282, 108858282, 108858282, 108858282, 108858282, 97234347, 97234347, 151954466, 151954466, 116707300, 74233418, 74233418, 74233418, 139760594, 74233418, 74233418, 74233418, 139760594, 69451510, 86967597, 99609600, 99609600, 141650890, 165603660],[3624322, 3624322, 3624322, 3624322, 3624322, 3624322, 4078883, 4078883, 2539055, 2539055, 3361736, 5399586, 5399586, 5399586, 2780305, 5399586, 5399586, 5399586, 2780305, 5784892, 4576667, 3978450, 3978450, 2738785, 2311701]⟩,
⟨29424,128649642630,41483200927,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 183672138, 202924353, 183837715, 146945235, 250671240, 202924353, 202924353, 157062776, 157062776, 157062776, 202924353, 157062776, 157062776, 157062776, 202924353, 146945235, 128460809, 127679549, 127679549, 146656856, 171966198],[1838628, 1838628, 1838628, 1838628, 2071211, 1838628, 2069211, 2622493, 1445339, 1838628, 1838628, 2453966, 2453966, 2453966, 1838628, 2453966, 2453966, 2453966, 1838628, 2622493, 3032572, 3054452, 3054452, 2628828, 2212629]⟩,
⟨50208,96093574346,16219376297,0,0,0,0,[108858282, 108858282, 108858282, 108858282, 108858282, 108858282, 97234347, 97234347, 151954466, 151954466, 116707300, 74233418, 74233418, 74233418, 139760594, 74233418, 74233418, 74233418, 139760594, 69451510, 80404006, 99609600, 99609600, 140859023, 165603660],[3624322, 3624322, 3624322, 3624322, 3624322, 3624322, 4078883, 4078883, 2539055, 2539055, 3361736, 5399586, 5399586, 5399586, 2780305, 5399586, 5399586, 5399586, 2780305, 5784892, 4967129, 3978450, 3978450, 2756178, 2311701]⟩,
⟨47855,141456282823,34415808341,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 230978166, 230978166, 209962556, 202924353, 170456466, 202924353, 202924353, 133891984, 133891984, 133891984, 202924353, 133891984, 133891984, 133891984, 202924353, 125267040, 109509542, 119827225, 119827225, 144370472, 170402004],[2230868, 2230868, 1838628, 2230868, 1607550, 1607550, 1780655, 1838628, 2230868, 1838628, 1838628, 2909211, 2909211, 2909211, 1838628, 2909211, 2909211, 2909211, 1838628, 3122015, 3601672, 3274361, 3274361, 2679048, 2231775]⟩,
⟨75098,111943869230,30788722753,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 146965847, 146965847, 249733275, 202924353, 191805458, 89049375, 89049375, 89049375, 202924353, 89049375, 89049375, 89049375, 170456466, 89049375, 72833011, 112390814, 115797425, 139945617, 167374808],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 2622150, 2622150, 1453065, 1838628, 1972954, 4471496, 4471496, 4471496, 1838628, 4471496, 4471496, 4471496, 2230868, 4471496, 5511091, 3501467, 3387218, 2776241, 2282199]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_22_22_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_22_4_0 lg mn ≤ 113829043643141351 := by decide +kernel
theorem cert : Cert pk1_22_22_4_0 ![5000000000000,1490000000000,0,0] 113829043643141351 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_22_4_0 113829043643141351 ≤ 116347590456999115 := by decide +kernel
end pk1_22_22_4_0_v

namespace pk1_26_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,42831884014,0,221432255],
![0,0,0,0],
![375384530197,63019335734,4491405118,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1012398017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,254677824],
![0,0,0,0],
![78123558429,446574466899,64306958796,1743950560],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,993188749775,67595719652,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416707996,108306396042,31514293277,378136459]
  | some i => match i.val with
    | 1 => ![448961423511,133111450256,16600279478,402054099]
    | 3 => ![414257554518,122948097441,18899996798,437450698]
    | 4 => ![414257554518,133111450256,16600279478,437450698]
    | 5 => ![1065815813027,96834485791,16819776781,568661411]
    | 7 => ![1158822203273,96841355076,16825629900,519071762]
    | 9 => ![1046388546821,94976839069,17793027709,579053928]
    | 10 => ![1158419071356,96834485791,16819776781,519275201]
    | 12 => ![1003619624609,95669947045,17359052468,604980533]
    | 13 => ![1179812604876,97218071984,21035877244,509535595]
    | 15 => ![2975003064177,96834485791,16819776781,519275201]
    | 16 => ![2963372967490,129375406118,47507837296,332400310]
    | 17 => ![2661658375705,96834485791,16819776781,519275201]
    | 18 => ![2732066716371,128671203531,44023293465,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133089171744,16596519958,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 141527641, 141527641, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 64685910, 39196622, 89795764, 94869046, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2741492, 2741492, 4761907, 5853954, 5853954, 5853954, 4761907, 5853954, 5853954, 5853954, 4761907, 6227960, 10403645, 4433788, 4178895, 2734334, 2239129]⟩,
⟨67524,122927460387,18895865857,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 143800098, 143800098, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 89369676, 97423796, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2691577, 2691577, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4455314, 4070873, 2736602, 2239129]⟩,
⟨67524,133089171744,16596519958,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 141527641, 141527641, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64685910, 38340451, 89369676, 94869046, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2741492, 2741492, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6227960, 10642971, 4455314, 4178895, 2736602, 2239129]⟩,
⟨52162,96818066277,16816038277,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 143000495, 143000495, 102753973, 69859219, 69859219, 69859219, 102753973, 69859219, 69859219, 69859219, 102753973, 65359085, 47596927, 93976317, 95112885, 142866985, 170204344],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2709140, 2709140, 3845497, 5747876, 5747876, 5747876, 3845497, 5747876, 5747876, 5747876, 3845497, 6158834, 8533290, 4222587, 4168585, 2712073, 2235068]⟩,
⟨53724,96824934454,16821886273,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 143039771, 143039771, 107916561, 69878406, 69878406, 69878406, 107916561, 69878406, 69878406, 69878406, 107916561, 65377037, 49891467, 95118233, 95119387, 143143811, 170210846],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2708278, 2708278, 3657073, 5746348, 5746348, 5746348, 3657073, 5746348, 5746348, 5746348, 3657073, 6156990, 8131341, 4168359, 4168310, 2705992, 2234959]⟩,
⟨51492,94960719580,17789134988,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 149531125, 149531125, 101675601, 73049593, 73049593, 73049593, 101675601, 73049593, 73049593, 73049593, 101675601, 68343944, 47117639, 93737791, 96194067, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2579420, 2579420, 3891093, 5493846, 5493846, 5493846, 3891093, 5493846, 5493846, 5493846, 3891093, 5885447, 8624091, 4234637, 4122869, 2713343, 2228108]⟩,
⟨54930,96818066277,16816036813,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 143000495, 143000495, 107894184, 69859219, 69859219, 69859219, 107894184, 69859219, 69859219, 69859219, 107894184, 65359085, 49881522, 95112885, 95112885, 143142611, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2709140, 2709140, 3657852, 5747876, 5747876, 5747876, 3657852, 5747876, 5747876, 5747876, 3657852, 6158834, 8133063, 4168585, 4168585, 2706019, 2235068]⟩,
⟨51440,95653715613,17355222489,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 146619098, 146619098, 99301588, 71626996, 71626996, 71626996, 99301588, 71626996, 71626996, 71626996, 99301588, 67012987, 46062496, 93212681, 95711965, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2629657, 2629657, 3991474, 5607119, 5607119, 5607119, 3991474, 5607119, 5607119, 5607119, 3991474, 6006284, 8823987, 4261166, 4143254, 2716139, 2229160]⟩,
⟨59598,97201590519,21031417773,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 171291032, 171291032, 109081693, 83679842, 83679842, 83679842, 109081693, 83679842, 83679842, 83679842, 109081693, 78289423, 50409317, 95375949, 99796540, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2220786, 2220786, 3616552, 4772253, 4772253, 4772253, 3616552, 4772253, 4772253, 4772253, 3616552, 5113438, 8045950, 4157462, 3970546, 2704620, 2224825]⟩,
⟨49350,96818066277,16816050208,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 94698049, 95112885, 95112885, 148549520, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801026, 3801026, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961200, 5747876, 5747876, 5747876, 2961200, 6158834, 4186125, 4168585, 4168585, 2595771, 2235068]⟩,
⟨29424,129353731005,47499240171,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 187246526, 187246526, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 94411126, 117274187, 129204174, 148514904, 174588448],[1838628, 2230868, 2230868, 1838628, 1838628, 1838628, 2028030, 2028030, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 4200621, 3345860, 3012179, 2596347, 2180950]⟩,
⟨50208,96818066277,16816042885,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 86967597, 95112885, 95112885, 147616876, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801026, 3801026, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961200, 5747876, 5747876, 5747876, 2961200, 6158834, 4576667, 4168585, 4168585, 2611306, 2235068]⟩,
⟨47855,128649642152,44015175541,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 174407211, 174407211, 202924353, 202924353, 170456466, 159033928, 159033928, 159033928, 195244006, 159033928, 159033928, 159033928, 195244006, 148789412, 88704623, 114434251, 125333203, 147826440, 174117447],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2183140, 2183140, 1838628, 1838628, 2230868, 2421133, 2421133, 2421133, 1931413, 2421133, 2421133, 2421133, 1931413, 2591775, 4488913, 3430400, 3120162, 2607815, 2186640]⟩,
⟨75098,108288123730,31508041780,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 228543207, 130208216, 106663197, 106663197, 106663197, 130208216, 106663197, 106663197, 106663197, 130208216, 106663197, 59799114, 100048939, 111436986, 144339123, 171731653],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3606476, 3606476, 1838628, 1627607, 2990125, 3700663, 3700663, 3700663, 2990125, 3700663, 3700663, 3700663, 2990125, 3700663, 6754533, 3959874, 3534639, 2679737, 2215463]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_0_0 lg mn ≤ 114790856957731866 := by decide +kernel
theorem cert : Cert pk1_26_10_0_0 ![5000000000000,1490000000000,0,0] 114790856957731866 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_0_0 114790856957731866 ≤ 117309403771589630 := by decide +kernel
end pk1_26_10_0_0_v

namespace pk1_26_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80902616437,0,0,535290638],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532391787387,55765194260,0,1184661999],
![0,0,0,0],
![448408447382,60348437702,3179962426,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7527023804,0,254677824],
![0,0,0,0],
![78123558429,445036373616,62559860041,1829121727],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,993062985977,69961135094,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890563418,93738854280,27955317457,452921171]
  | some i => match i.val with
    | 1 => ![448961423511,130048254995,17293405525,402054099]
    | 3 => ![414257554518,120112437576,19541637294,437450629]
    | 4 => ![414257554518,129058424381,17517379686,437450629]
    | 5 => ![763108730003,89301464543,17293405525,654459531]
    | 7 => ![833796694211,87708076586,18195057625,565218662]
    | 9 => ![749842119771,89301464543,17293405525,654459531]
    | 10 => ![822623187003,86395594319,18523107898,573931944]
    | 12 => ![725617626526,89301464543,17293405525,655306358]
    | 13 => ![850192953801,87217366541,23149551690,554621258]
    | 15 => ![2504119996406,86571717425,18131219664,568443214]
    | 16 => ![3123384626075,119112993903,48819279929,332400310]
    | 17 => ![2080694852384,86571717425,18131219664,568443214]
    | 18 => ![1695514877082,119470024255,33943768302,332400310]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130026471212,17289534060,140361184,2767113,103142248,3829079,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 137378678, 137378678, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 89795764, 92241312, 141853527, 169960505],[6090255, 6090255, 6090255, 6090255, 6090255, 6090255, 6850887, 6850887, 2832625, 2832625, 4761907, 5997221, 5997221, 5997221, 4761907, 5997221, 5997221, 5997221, 4761907, 6422687, 10403645, 4433788, 4310240, 2734334, 2239129]⟩,
⟨67524,120092258501,19537402723,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 152464582, 152464582, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 89369676, 94738867, 141750234, 169960505],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2530558, 2530558, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4455314, 4184399, 2736602, 2239129]⟩,
⟨67524,129036800463,17513472047,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 138881573, 138881573, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63476504, 38340451, 89369676, 92490124, 141750234, 169960505],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2799613, 2799613, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6352151, 10642971, 4455314, 4297670, 2736602, 2239129]⟩,
⟨52162,89286261669,17289590527,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 137378678, 137378678, 96800668, 67112816, 67112816, 67112816, 96800668, 67112816, 67112816, 67112816, 96800668, 62789598, 44950949, 92241312, 92241312, 142547760, 169960505],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5584547, 5584547, 2832625, 2832625, 4097220, 5997221, 5997221, 5997221, 4097220, 5997221, 5997221, 5997221, 4097220, 6422687, 9049392, 4310240, 4310240, 2719085, 2239129]⟩,
⟨53724,87693131056,18191092825,0,0,0,0,[103996533, 103996533, 103996533, 103996533, 103996533, 103996533, 75834201, 75834201, 143428873, 143428873, 100724398, 70068485, 70068485, 70068485, 100724398, 70068485, 70068485, 70068485, 100724398, 65554871, 46694872, 93242955, 93242955, 142758157, 170650059],[3793405, 3793405, 3793405, 3793405, 3793405, 3793405, 5283316, 5283316, 2699731, 2699731, 3931313, 5731213, 5731213, 5731213, 3931313, 5731213, 5731213, 5731213, 3931313, 6138729, 8704184, 4259637, 4259637, 2714463, 2228529]⟩,
⟨51492,89286261669,17289593497,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 137378678, 137378678, 96064267, 67112816, 67112816, 67112816, 96064267, 67112816, 67112816, 67112816, 96064267, 62789598, 44623651, 92241312, 92241312, 142508273, 169960505],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5643183, 5643183, 2832625, 2832625, 4128357, 5997221, 5997221, 5997221, 4128357, 5997221, 5997221, 5997221, 4128357, 6422687, 9116970, 4310240, 4310240, 2719952, 2239129]⟩,
⟨54930,86380860764,18519092829,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 145630129, 145630129, 100104182, 70126667, 71143853, 71143853, 100104182, 71143853, 71143853, 71143853, 100104182, 66560966, 46419213, 93390208, 93607385, 142724900, 170627307],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5326229, 5326229, 2651380, 2651380, 3957538, 5726581, 5645589, 5645589, 3957538, 5645589, 5645589, 5645589, 3957538, 6047323, 8756407, 4252197, 4241226, 2715194, 2228804]⟩,
⟨51440,89286261669,17289586148,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 137378678, 137378678, 94719616, 67112816, 67112816, 67112816, 94719616, 67112816, 67112816, 67112816, 94719616, 62789598, 44026014, 92199192, 92241312, 142436171, 169960505],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5750582, 5750582, 2832625, 2832625, 4185213, 5997221, 5997221, 5997221, 4185213, 5997221, 5997221, 5997221, 4185213, 6422687, 9240365, 4312367, 4310240, 2721536, 2239129]⟩,
⟨59598,87202500264,23144750846,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 176674115, 176674115, 101634516, 83256363, 83256363, 83256363, 101634516, 83256363, 83256363, 83256363, 101634516, 80749782, 47099379, 93728703, 98746890, 142806958, 170683447],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5220344, 5220344, 2155753, 2155753, 3892831, 4797445, 4797445, 4797445, 3892831, 4797445, 4797445, 4797445, 3892831, 4946559, 8627550, 4235097, 4014928, 2713391, 2228126]⟩,
⟨49350,86556955424,18127281283,0,0,0,0,[103474135, 103474135, 103474135, 103474135, 103474135, 103474135, 111899475, 111899475, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 87903042, 93172037, 93172037, 147729733, 170891231],[3815046, 3815046, 3815046, 3815046, 3815046, 3815046, 3518555, 3518555, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961200, 5747876, 5747876, 5747876, 2961200, 6158834, 4529409, 4263219, 4263219, 2609426, 2225616]⟩,
⟨29424,119092976246,48810470996,0,0,0,0,[170456466, 190704911, 190704911, 170456466, 170456466, 190704911, 202924353, 202924353, 202924353, 250671240, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 103180778, 121638552, 127263326, 149572922, 175312275],[2230868, 1986249, 1986249, 2230868, 2230868, 1986249, 1838628, 1838628, 1838628, 1445339, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 2230868, 2413767, 3827450, 3223633, 3066108, 2578724, 2172206]⟩,
⟨50208,86556955424,18127273961,0,0,0,0,[103474135, 103474135, 103474135, 103474135, 103474135, 103474135, 111899475, 111899475, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 77456812, 93172037, 93172037, 146469444, 170891231],[3815046, 3815046, 3815046, 3815046, 3815046, 3815046, 3518555, 3518555, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961200, 5747876, 5747876, 5747876, 2961200, 6158834, 5171047, 4263219, 4263219, 2632944, 2225616]⟩,
⟨47855,119449948934,33937278296,0,0,0,0,[170456466, 170456466, 191508574, 191508574, 191508574, 191508574, 123666349, 123666349, 202924353, 202924353, 148556546, 121693674, 121693674, 121693674, 148556546, 121693674, 121693674, 121693674, 148556546, 113854511, 67954129, 104107419, 110738158, 145322988, 172404749],[2230868, 2230868, 1976540, 1976540, 1976540, 1976540, 3166844, 3166844, 1838628, 1838628, 2595654, 3222090, 3222090, 3222090, 2595654, 3222090, 3222090, 3222090, 2595654, 3450562, 5920838, 3789549, 3558943, 2658126, 2207331]⟩,
⟨66114,93722934734,27949687928,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 86607944, 86607944, 202924353, 202924353, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 51483320, 95910445, 104085603, 143335861, 171045287],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4598063, 4598063, 1838628, 1838628, 3532512, 4355956, 4355956, 4355956, 3532512, 4355956, 4355956, 4355956, 3532512, 4355956, 7876687, 4134862, 3790307, 2701774, 2223754]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_2_0 lg mn ≤ 105917133043734332 := by decide +kernel
theorem cert : Cert pk1_26_10_2_0 ![5000000000000,1490000000000,0,0] 105917133043734332 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_2_0 105917133043734332 ≤ 108335128234100886 := by decide +kernel
end pk1_26_10_2_0_v

namespace pk1_26_10_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,42458292650,0,390235800],
![0,0,0,0],
![0,36380376427,3179860481,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962625150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272019495],
![0,0,0,0],
![360456888335,469896483534,65240710263,1623568215],
![5783695274424,0,0,0],
![40379750194713,0,0,0],
![0,992849531328,68052142792,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416707996,108306396042,31514293438,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,133458946879,16521649302,402054099]
    | 3 => ![414257579271,123269781874,18827207496,437450784]
    | 4 => ![414257579271,133458946879,16521649302,437450784]
    | 5 => ![1065815785806,96833670868,16819860395,570992615]
    | 7 => ![1158822225458,96841355076,16825630138,519071532]
    | 9 => ![1046388546821,95407730834,17793027735,581837900]
    | 10 => ![1158419071356,96834340430,16819776624,519296575]
    | 12 => ![1003619468656,96043579814,17359052176,617654886]
    | 13 => ![1179812604876,97218071984,21035877346,509264146]
    | 15 => ![2754709575996,96833670868,16819860395,519288473]
    | 16 => ![3245816307374,145157757557,48819376840,332400310]
    | 17 => ![3068054252886,96833670868,16819860395,519288473]
    | 18 => ![2754709606936,130883280693,43442109038,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133436612244,16517902481,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64582637, 64582637, 64582637, 63016956, 64582637, 64582637, 64582637, 63016956, 60422404, 36900977, 89375579, 94362006, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 3563463, 3563463, 6399340, 6238565, 6238565, 6238565, 6399340, 6238565, 6238565, 6238565, 6399340, 6682657, 11065507, 4455016, 4203102, 2734334, 2239129]⟩,
⟨67524,123249092865,18823088311,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 88949492, 96923245, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6205675, 6205675, 6205675, 6605600, 6205675, 6205675, 6205675, 6605600, 6496654, 11332644, 4476542, 4092037, 2736602, 2239129]⟩,
⟨67524,133436612244,16517902481,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64582637, 64582637, 64582637, 61090620, 64582637, 64582637, 64582637, 61090620, 60422404, 36044806, 88949492, 94362006, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6238565, 6238565, 6238565, 6605600, 6238565, 6238565, 6238565, 6605600, 6682657, 11332644, 4476542, 4203102, 2736602, 2239129]⟩,
⟨52162,96817251486,16816121878,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 93556132, 94693288, 142866985, 170291787],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2902435, 2902435, 4877112, 6138183, 6138183, 6138183, 4877112, 6138183, 6138183, 6138183, 4877112, 6577190, 8977057, 4243815, 4186366, 2712073, 2233611]⟩,
⟨53724,96824934454,16821886511,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134239150, 134239150, 87079766, 65579103, 65579103, 65568007, 87079766, 65579103, 65579103, 65579103, 87079766, 61354680, 47595822, 94698049, 94699698, 143143811, 170298196],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2901585, 2901585, 4571001, 6136466, 6136466, 6137473, 4571001, 6136466, 6136466, 6136466, 4571001, 6575149, 8533499, 4186125, 4186056, 2705992, 2233504]⟩,
⟨51492,95391541753,17789135014,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140730505, 140730505, 80838806, 68750290, 68750290, 68750290, 80838806, 68750290, 68750290, 68750290, 80838806, 64321588, 44821994, 93317607, 95774377, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2759001, 2759001, 4941263, 5848555, 5848555, 5848555, 4941263, 5848555, 5848555, 5848555, 4941263, 6265371, 9076017, 4255865, 4140615, 2713343, 2228108]⟩,
⟨54930,96817920940,16816036656,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134199874, 134199874, 87057389, 65559916, 65559916, 65559916, 87057389, 65559916, 65559916, 65559916, 87057389, 61336729, 47585877, 94693099, 94693195, 143142611, 170291694],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2902448, 2902448, 4572131, 6138211, 6138211, 6138211, 4572131, 6138211, 6138211, 6138211, 4572131, 6577219, 8535383, 4186375, 4186371, 2706019, 2233613]⟩,
⟨51440,96027288038,17355222197,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67327693, 67327693, 67327693, 78464793, 67327693, 67327693, 67327693, 78464793, 62990630, 43766851, 92529863, 95292275, 142681863, 170456466],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2825073, 2825073, 5101304, 5977712, 5977712, 5977712, 5101304, 5977712, 5977712, 5977712, 5101304, 6402044, 9296809, 4295662, 4161000, 2716139, 2230868]⟩,
⟨59598,97201590519,21031417875,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79380539, 79380539, 79380539, 88244898, 79380539, 79380539, 79380539, 88244898, 74267066, 48113672, 94955765, 99376851, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2490181, 2490181, 4512138, 5037943, 5037943, 5037943, 4512138, 5037943, 5037943, 5037943, 4512138, 5396906, 8439182, 4175228, 3988291, 2704620, 2224825]⟩,
⟨49350,96817251486,16816133808,0,0,0,0,[112860139, 112860139, 112860139, 112860139, 112860139, 112860139, 103806223, 103806223, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 86967597, 94693288, 94693288, 147893835, 170291787],[3485145, 3485145, 3485145, 3485145, 3485145, 3485145, 3801004, 3801004, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 4576667, 4186366, 4186366, 2606692, 2233611]⟩,
⟨29424,145133533477,48810567891,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 99083576, 120321792, 130241470, 149355572, 175163579],[1838628, 2230868, 1838628, 2230868, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 2230868, 2413767, 4000692, 3260510, 2989395, 2582344, 2174002]⟩,
⟨50208,96817251486,16816126486,0,0,0,0,[112860139, 112860139, 112860139, 112860139, 112860139, 112860139, 103806223, 103806223, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 94693288, 94693288, 148826479, 170291787],[3485145, 3485145, 3485145, 3485145, 3485145, 3485145, 3801004, 3801004, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 4186125, 4186366, 4186366, 2591157, 2233611]⟩,
⟨47855,130861362047,43434084980,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 175664072, 175664072, 202924353, 202924353, 175664072, 152829469, 152829469, 152829469, 175664072, 152829469, 152829469, 152829469, 175664072, 142984624, 86967597, 114292072, 124267877, 147893835, 174163554],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2167956, 2167956, 1838628, 1838628, 2167956, 2524480, 2524480, 2524480, 2167956, 2524480, 2524480, 2524480, 2167956, 2709489, 4576667, 3435344, 3149998, 2606692, 2186083]⟩,
⟨75098,108288123730,31508041941,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 191970185, 191970185, 109371421, 113729396, 113729396, 113729396, 109371421, 113729396, 113729396, 113729396, 109371421, 106403267, 57503469, 99628755, 111017297, 144339123, 171731653],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3606476, 3606476, 1970964, 1970964, 3606476, 3454913, 3454913, 3454913, 3606476, 3454913, 3454913, 3454913, 3606476, 3709703, 7030913, 3977640, 3549235, 2679737, 2215463]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_8_0 lg mn ≤ 113488712681911956 := by decide +kernel
theorem cert : Cert pk1_26_10_8_0 ![5000000000000,1490000000000,0,0] 113488712681911956 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_8_0 113488712681911956 ≤ 116007259495769720 := by decide +kernel
end pk1_26_10_8_0_v

namespace pk1_26_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,42983296744,0,221432255],
![0,0,0,0],
![787258311005,84006677976,5986705850,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,893307323],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,237517303],
![0,0,0,0],
![0,367575957187,64964593939,1789142112],
![4279890030790,0,0,0],
![39980647603178,0,0,0],
![0,1071003295546,61614551769,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416720947,108306396042,31514293277,378136459]
  | some i => match i.val with
    | 1 => ![448961398827,133525470175,16506596746,402054099]
    | 3 => ![414257559751,123331363792,18813273152,437450698]
    | 4 => ![414257559751,133525470175,16506596746,437450698]
    | 5 => ![1065815785806,96833006549,16820000161,571080115]
    | 7 => ![1158822205361,96841355076,16825629839,519071716]
    | 9 => ![1046388546821,94977104764,17793027744,626121198]
    | 10 => ![1158419078149,96834166012,16819776861,519327161]
    | 12 => ![1003619624609,95518538837,17359052218,605860103]
    | 13 => ![1179812627805,97218095502,21035877236,509535595]
    | 15 => ![2641252698059,96833006549,16820000161,519309414]
    | 16 => ![3326884210358,129500086754,46012541055,332400310]
    | 17 => ![2641252698059,96833006549,16820000161,519309414]
    | 18 => ![2862511377300,128671203531,40675123535,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133503124797,16502852356,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 150932666, 150932666, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68984512, 47430497, 91141026, 97156680, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2556075, 2556075, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5827290, 8564820, 4365826, 4082167, 2830838, 2311701]⟩,
⟨67524,123310664837,18809156217,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166410739, 166410739, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 90631074, 99719161, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2298257, 2298257, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4391589, 3973818, 2833107, 2311701]⟩,
⟨67524,133503124797,16502852356,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 150932666, 150932666, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68984512, 46574327, 90631074, 97156680, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2556075, 2556075, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5827290, 8727021, 4391589, 4082167, 2833107, 2311701]⟩,
⟨52162,96816587275,16816261621,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 96144418, 97504839, 138473479, 165951819],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 3112237, 5357528, 5357528, 5357528, 3112237, 5740991, 7246150, 4124968, 4067446, 2808577, 2305902]⟩,
⟨53724,96824934454,16821886212,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153073417, 153073417, 117566656, 74780074, 74780074, 74780074, 130778797, 74780074, 74780074, 74780074, 130778797, 69962953, 58125343, 97511093, 97511093, 138750305, 165958073],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2520416, 2520416, 3337669, 5356251, 5356251, 5356251, 2977592, 5356251, 5356251, 5356251, 2977592, 5739616, 6950890, 4067181, 4067181, 2802497, 2305797]⟩,
⟨51492,94960985231,17789135023,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159564771, 159564771, 122552284, 77951261, 77951261, 77951261, 124537837, 77951261, 77951261, 77951261, 124537837, 72929860, 55351515, 94698049, 94698049, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2412290, 2412290, 3198044, 5136836, 5136836, 5136836, 3142437, 5136836, 5136836, 5136836, 3142437, 5503380, 7307825, 4186125, 4186125, 2809847, 2299634]⟩,
⟨54930,96817746550,16816036893,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153034141, 153034141, 117536490, 74760887, 74760887, 74760887, 130756420, 74760887, 74760887, 74760887, 130756420, 69945002, 58115398, 97504591, 97504591, 138749105, 165951571],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2521071, 2521071, 3338514, 5357586, 5357586, 5357586, 2978084, 5357586, 5357586, 5357586, 2978084, 5741046, 6952170, 4067456, 4067456, 2802523, 2305906]⟩,
⟨51440,95502331859,17355222239,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156652744, 156652744, 120315727, 76528664, 76528664, 76528664, 122163824, 76528664, 76528664, 76528664, 122163824, 71598903, 54296372, 95230480, 95959028, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2460796, 2460796, 3260680, 5235266, 5235266, 5235266, 3208923, 5235266, 5235266, 5235266, 3208923, 5609356, 7458352, 4163613, 4132807, 2812643, 2301084]⟩,
⟨59598,97201614033,21031417765,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181324678, 181324678, 131943929, 88581510, 88581510, 88581510, 131943929, 88581510, 88581510, 88581510, 131943929, 82875339, 58643193, 97819535, 99914262, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2099571, 2099571, 2952000, 4495133, 4495133, 4495133, 2952000, 4495133, 4495133, 4495133, 2952000, 4820112, 6887830, 4054139, 3965568, 2801124, 2295108]⟩,
⟨49350,96816587275,16816273551,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 97504839, 97504839, 143162634, 165951819],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800968, 3800968, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4186125, 4067446, 4067446, 2705579, 2305902]⟩,
⟨29424,129478391504,46004185430,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 207424264, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 111613107, 129369487, 129369487, 145203358, 170971810],[1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 1838628, 1801562, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 2230868, 2413767, 3528514, 3008548, 3008548, 2660754, 2224642]⟩,
⟨50208,96816587275,16816266229,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 97504839, 97504839, 143162634, 165951819],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800968, 3800968, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4186125, 4067446, 4067446, 2705579, 2305902]⟩,
⟨47855,128649642152,40667546365,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 181647918, 181647918, 202924353, 202924353, 202924353, 152960101, 152960101, 152960101, 202924353, 152960101, 152960101, 152960101, 202924353, 143106843, 100156670, 122545801, 124005435, 143821192, 170026222],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2095666, 2095666, 1838628, 1838628, 1838628, 2522304, 2522304, 2522304, 1838628, 2522304, 2522304, 2522304, 1838628, 2706804, 3955318, 3198225, 3157347, 2691113, 2238034]⟩,
⟨75098,108288123730,31508041780,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 68032990, 103412288, 113828692, 139945617, 167374808],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3606476, 3606476, 1838628, 1838628, 2520466, 3797016, 3797016, 3797016, 2520466, 3797016, 3797016, 3797016, 2520466, 3797016, 5913678, 3817661, 3451460, 2776241, 2282199]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_0_0 lg mn ≤ 114359811825937568 := by decide +kernel
theorem cert : Cert pk1_26_18_0_0 ![5000000000000,1490000000000,0,0] 114359811825937568 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_0_0 114359811825937568 ≤ 116878358639795332 := by decide +kernel
end pk1_26_18_0_0_v

namespace pk1_26_18_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,42983985765,0,221432255],
![0,0,0,0],
![787258311005,84007230316,5986479323,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,893272403],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530845,0,237517303],
![0,0,0,0],
![0,318123059665,55479241202,2247441952],
![3048388197783,0,0,0],
![39512731459532,0,0,0],
![0,1145202319034,66584183247,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416721205,108306396042,31514293312,378136459]
  | some i => match i.val with
    | 1 => ![448961398827,133525470175,16506596972,402054099]
    | 3 => ![414257559751,123331363792,18813273378,437450698]
    | 4 => ![414257559751,133525470175,16506596972,437450698]
    | 5 => ![1065815785806,96831948979,16820226814,568661411]
    | 7 => ![1158822205361,96841355076,16825630012,519071408]
    | 9 => ![1046388546821,94976702579,17793028015,579053928]
    | 10 => ![1158419078149,96834254922,16819776727,519380027]
    | 12 => ![1003619624609,95517839653,17359052386,604980533]
    | 13 => ![1179812611669,97218071984,21035877239,509535595]
    | 15 => ![2641252698059,96831948979,16820226814,519344335]
    | 16 => ![3326884210358,128671203531,46012767656,332400310]
    | 17 => ![2061860911367,96831948979,16820226814,519344335]
    | 18 => ![2862505329757,128671203531,40675280002,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133503124797,16502852582,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 150931146, 150931146, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68983817, 47430497, 86619186, 86619191, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2556100, 2556100, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5827353, 8564820, 4597394, 4597394, 2941942, 2395265]⟩,
⟨67524,123310664837,18809156443,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166409219, 166409219, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 86562480, 89181672, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2298283, 2298283, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4600767, 4464812, 2944211, 2395265]⟩,
⟨67524,133503124797,16502852582,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 150931146, 150931146, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68983817, 46574327, 86562480, 86619191, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2556100, 2556100, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5827353, 8727021, 4600767, 4597394, 2944211, 2395265]⟩,
⟨52162,96815529875,16816488237,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 86967597, 86967601, 133415305, 160935316],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 3112237, 5357528, 5357528, 5357528, 3112237, 5740991, 7246150, 4576667, 4576667, 2919681, 2389461]⟩,
⟨53724,96824934454,16821886385,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153071897, 153071897, 117565489, 74779332, 74779332, 74779332, 130778797, 74779332, 74779332, 74779332, 130778797, 69962258, 58125343, 86973599, 86973604, 133692131, 160941318],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2520442, 2520442, 3337702, 5356303, 5356303, 5356303, 2977592, 5356303, 5356303, 5356303, 2977592, 5739672, 6950890, 4576364, 4576364, 2913600, 2389361]⟩,
⟨51492,94960583112,17789135294,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159563251, 159563251, 122551117, 77950518, 77950518, 77950518, 124537837, 77950518, 77950518, 77950518, 124537837, 72929166, 55351515, 86967597, 88048284, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2412316, 2412316, 3198077, 5136887, 5136887, 5136887, 3142437, 5136887, 5136887, 5136887, 3142437, 5503435, 7307825, 4576667, 4522071, 2920951, 2383198]⟩,
⟨54930,96817835446,16816036759,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153032621, 153032621, 117535323, 74760144, 74760144, 74760144, 130756420, 74760144, 74760144, 74760144, 130756420, 69944307, 58115398, 86967097, 86967101, 133690931, 160934816],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2521096, 2521096, 3338547, 5357646, 5357646, 5357646, 2978084, 5357646, 5357646, 5357646, 2978084, 5741101, 6952170, 4576697, 4576697, 2913627, 2389470]⟩,
⟨51440,95501632788,17355222407,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156651224, 156651224, 120314560, 76527921, 76527921, 76527921, 122163824, 76527921, 76527921, 76527921, 122163824, 71598208, 54296372, 87566177, 87566181, 133230183, 161224265],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2460821, 2460821, 3260713, 5235317, 5235317, 5235317, 3208923, 5235317, 5235317, 5235317, 3208923, 5609411, 7458352, 4546427, 4546427, 2923747, 2384648]⟩,
⟨59598,97201590519,21031417768,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181323158, 181323158, 131943929, 88580767, 88580767, 88580767, 131943929, 88580767, 88580767, 88580767, 131943929, 82874644, 58643193, 91650752, 91650757, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2099589, 2099589, 2952000, 4495170, 4495170, 4495170, 2952000, 4495170, 4495170, 4495170, 2952000, 4820153, 6887830, 4340075, 4340074, 2912228, 2378672]⟩,
⟨49350,96815529875,16816500167,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 103808484, 103808484, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 86967597, 86967601, 138104460, 160935316],[3485524, 3485524, 3485524, 3485524, 3485524, 3485524, 3800909, 3800909, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4186125, 4576667, 4576667, 2816683, 2389461]⟩,
⟨29424,128649642152,46004411995,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476141, 111613107, 119397517, 119397521, 140145184, 165955055],[1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2413767, 3528514, 3286395, 3286395, 2771858, 2305848]⟩,
⟨50208,96815529875,16816492845,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 103808484, 103808484, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 80404006, 86967597, 86967601, 136379949, 160935316],[3485524, 3485524, 3485524, 3485524, 3485524, 3485524, 3800909, 3800909, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4967129, 4576667, 4576667, 2854562, 2389461]⟩,
⟨47855,128649642152,40667702807,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 181647580, 202924353, 202924353, 202924353, 152959871, 152959871, 152959871, 170456466, 152959871, 152959871, 152959871, 170456466, 143106628, 100156520, 113468115, 113468120, 138763000, 165009455],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2095670, 1838628, 1838628, 1838628, 2522308, 2522308, 2522308, 2230868, 2522308, 2522308, 2522308, 2230868, 2706809, 3955325, 3464000, 3464000, 2802218, 2321599]⟩,
⟨75098,108288123730,31508041815,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 170456466, 202924353, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 68032990, 101815467, 103291203, 134887443, 162358053],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3606476, 3606476, 2230868, 1838628, 2520466, 3797016, 3797016, 3797016, 2520466, 3797016, 3797016, 3797016, 2520466, 3797016, 5913678, 3885179, 3822781, 2887345, 2365763]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_16_0 lg mn ≤ 112476527436034245 := by decide +kernel
theorem cert : Cert pk1_26_18_16_0 ![5000000000000,1490000000000,0,0] 112476527436034245 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_16_0 112476527436034245 ≤ 114995074249892009 := by decide +kernel
end pk1_26_18_16_0_v

namespace pk1_26_18_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111374007625,0,0,477140014],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![501920396199,57448482795,0,1060644669],
![0,0,0,0],
![860282228189,80748922575,4421289218,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8974689680,0,239316894],
![0,0,0,0],
![0,315335667037,56222819575,2202572873],
![3048388197783,0,0,0],
![39512731459532,0,0,0],
![0,1145393911830,66635228490,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890524273,95731554451,27561458456,452920975]
  | some i => match i.val with
    | 1 => ![448961395362,130120035086,17277163489,402054099]
    | 3 => ![414257559751,120178885813,19526601584,437450718]
    | 4 => ![414257559751,129153362206,17495897505,437450718]
    | 5 => ![763108821715,89378919412,17277163489,671888387]
    | 7 => ![822433872345,86397608599,18481131477,574080885]
    | 9 => ![749842192761,89262854582,17298365266,669963965]
    | 10 => ![822623059818,86395911597,18523107801,573932357]
    | 12 => ![725617752290,89378919412,17277163489,671888387]
    | 13 => ![850192918227,87217409268,23149551477,554621258]
    | 15 => ![2546685411415,86259172939,18196020170,588481876]
    | 16 => ![3306208184043,124541641641,49236608788,332400310]
    | 17 => ![2120321676248,86259172939,18196020170,588481876]
    | 18 => ![1764724020918,116667577333,31519066902,305860244]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130098239710,17273294647,140361184,2767113,103142248,3829079,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 145599142, 145599142, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 86562480, 86562485, 132401847, 160586905],[5745530, 5745530, 5745530, 5745530, 5745530, 5745530, 6850887, 6850887, 2652060, 2652060, 3698827, 5646795, 5646795, 5646795, 3698827, 5646795, 5646795, 5646795, 3698827, 6048610, 8564820, 4600767, 4600767, 2941942, 2395265]⟩,
⟨67524,120158696006,19522369441,129511539,3005428,95169554,4166189,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 160693142, 160693142, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 86562480, 89061380, 132298554, 160586905],[6138183, 6138183, 6138183, 6138183, 6138183, 6138183, 7090910, 7090910, 2393495, 2393495, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4600767, 4470890, 2944211, 2395265]⟩,
⟨67524,129131722955,17491993336,129511539,3005428,95169554,4166189,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 147066876, 147066876, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67217625, 46574327, 86562480, 86805476, 132298554, 160586905],[6138183, 6138183, 6138183, 6138183, 6138183, 6138183, 7090910, 7090910, 2620467, 2620467, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5987705, 8727021, 4600767, 4586312, 2944211, 2395265]⟩,
⟨52162,89363704028,17273351114,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 145599142, 145599142, 111826093, 71128700, 71128700, 71128700, 117971501, 71128700, 71128700, 71128700, 117971501, 66546790, 52433072, 86562480, 86562485, 133005385, 160586905],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5719223, 5719223, 2652060, 2652060, 3521107, 5646795, 5646795, 5646795, 3326332, 5646795, 5646795, 5646795, 3326332, 6048610, 7727006, 4600767, 4600767, 2928685, 2395265]⟩,
⟨53724,86382874718,18477120474,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73512075, 73512075, 153677912, 153677912, 118030922, 75075378, 75075378, 75075378, 121264507, 75075378, 75075378, 75075378, 121264507, 70239234, 53896666, 87899965, 87899970, 133181961, 161191274],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5457022, 5457022, 2510347, 2510347, 3324667, 5335819, 5335819, 5335819, 3234109, 5335819, 5335819, 5335819, 3234109, 5717618, 7515419, 4529564, 4529564, 2924806, 2385198]⟩,
⟨51492,89247657943,17294552436,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 145741409, 145741409, 111935360, 71198201, 71198201, 71198201, 117235101, 71198201, 71198201, 71198201, 117235101, 66611813, 52105775, 86586033, 86586038, 132965898, 160610458],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5782063, 5782063, 2648936, 2648936, 3517307, 5641261, 5641261, 5641261, 3346955, 5641261, 5641261, 5641261, 3346955, 6042706, 7778588, 4599366, 4599366, 2929552, 2394872]⟩,
⟨54930,86381177991,18519092732,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 153959579, 153959579, 118247254, 75212979, 75212979, 75212979, 121275016, 75212979, 75212979, 75212979, 121275016, 70367971, 53901336, 87903237, 87946601, 133182524, 161191659],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5456185, 5456185, 2505656, 2505656, 3318609, 5326298, 5326298, 5326298, 3233815, 5326298, 5326298, 5326298, 3233815, 5707367, 7514753, 4529399, 4527208, 2924794, 2385191]⟩,
⟨51440,89363704028,17273346736,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 145599142, 145599142, 111826093, 71128700, 71128700, 71128700, 115890450, 71128700, 71128700, 71128700, 115890450, 66546790, 51508137, 86562480, 86562485, 132893796, 160586905],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5904143, 5904143, 2652060, 2652060, 3521107, 5646795, 5646795, 5646795, 3384613, 5646795, 5646795, 5646795, 3384613, 6048610, 7872776, 4600767, 4600767, 2931136, 2395265]⟩,
⟨59598,87202542984,23144750633,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 185003566, 185003566, 122805350, 83357324, 83357324, 83357324, 122805350, 83357324, 83357324, 83357324, 122805350, 83357324, 54581502, 89831009, 93086106, 133264583, 161247799],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5337373, 5337373, 2055126, 2055126, 3190957, 4791439, 4791439, 4791439, 3190957, 4791439, 4791439, 4791439, 3190957, 4791439, 7417643, 4432008, 4267561, 2922992, 2384256]⟩,
⟨49350,86244461417,18192071323,0,0,0,0,[101928137, 101928137, 101928137, 101928137, 101928137, 101928137, 112299401, 112299401, 151764779, 151764779, 116561557, 74140765, 74140765, 74140765, 139586063, 74140765, 74140765, 74140765, 139586063, 69364827, 96435284, 87583236, 87583240, 138314050, 161607661],[3880415, 3880415, 3880415, 3880415, 3880415, 3880415, 3504646, 3504646, 2542214, 2542214, 3365818, 5406963, 5406963, 5406963, 2784139, 5406963, 5406963, 5406963, 2784139, 5792762, 4112670, 4545565, 4545565, 2812079, 2378262]⟩,
⟨29424,124520747217,49227732452,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 175893620, 175893620, 175893620, 202924353, 175893620, 175893620, 170456466, 170456466, 164563050, 115173298, 122066147, 122066152, 140574705, 166248905],[1838628, 1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2165182, 2165182, 2165182, 1838628, 2165182, 2165182, 2230868, 2230868, 2329034, 3404697, 3211658, 3211658, 2762423, 2300953]⟩,
⟨50208,86244461417,18192064001,0,0,0,0,[101928137, 101928137, 101928137, 101928137, 101928137, 101928137, 112299401, 112299401, 151764779, 151764779, 116561557, 74140765, 74140765, 74140765, 139586063, 74140765, 74140765, 74140765, 139586063, 69364827, 85916564, 87583236, 87583240, 137045014, 161607661],[3880415, 3880415, 3880415, 3880415, 3880415, 3880415, 3504646, 3504646, 2542214, 2542214, 3365818, 5406963, 5406963, 5406963, 2784139, 5406963, 5406963, 5406963, 2784139, 5792762, 4639192, 4545565, 4545565, 2839954, 2378262]⟩,
⟨47855,116647954629,31512968503,0,0,0,0,[185200509, 185200509, 185200509, 185200509, 185200509, 185200509, 125816591, 125816591, 202924353, 202924353, 173569023, 117814488, 117814488, 117814488, 173569023, 117814488, 117814488, 117814488, 173569023, 110225211, 77143691, 102383775, 102383779, 135986608, 163110029],[2052747, 2052747, 2052747, 2052747, 2052747, 2052747, 3106625, 3106625, 1838628, 1838628, 2193266, 3330729, 3330729, 3330729, 2193266, 3330729, 3330729, 3330729, 2193266, 3576783, 5192712, 3861150, 3861150, 2863202, 2353237]⟩,
⟨66114,95715313069,27555892538,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 170456466, 202924353, 132668975, 90052516, 90052516, 90052516, 132668975, 90052516, 90052516, 90052516, 132668975, 90052516, 58965443, 95370183, 97987282, 133793485, 161609639],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4698683, 4698683, 2230868, 1838628, 2936074, 4420817, 4420817, 4420817, 2936074, 4420817, 4420817, 4420817, 2936074, 4420817, 6850669, 4157705, 4047047, 2911374, 2378229]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_18_0 lg mn ≤ 103593641691144591 := by decide +kernel
theorem cert : Cert pk1_26_18_18_0 ![5000000000000,1490000000000,0,0] 103593641691144591 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_18_0 103593641691144591 ≤ 106011636881511145 := by decide +kernel
end pk1_26_18_18_0_v

namespace pk1_26_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111374007625,0,0,477140014],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![501920396199,57448482795,0,1061326977],
![0,0,0,0],
![860282228189,80703675546,4421289218,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8986134173,0,238647465],
![0,0,0,0],
![0,364725617427,62487974122,1888533024],
![4279890030790,0,0,0],
![39980647603178,0,0,0],
![0,1071290396650,64886021727,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890524273,93738854280,27955317582,452920982]
  | some i => match i.val with
    | 1 => ![448961391759,130120035086,17277163162,402054099]
    | 3 => ![414257559751,120178885813,19526601887,437450718]
    | 4 => ![414257559751,129153362206,17495897842,437450718]
    | 5 => ![763108821715,89378830502,17277163162,671875508]
    | 7 => ![822433872345,86530486779,18452098032,574080677]
    | 9 => ![749842192761,89378830502,17277163162,671875508]
    | 10 => ![822623059818,86395822687,18523107845,573932149]
    | 12 => ![725617752290,89378830502,17277163162,671875508]
    | 13 => ![850192918227,87217374012,23149551347,554621258]
    | 15 => ![2476268575523,86103776149,18255985585,583025707]
    | 16 => ![3161900087822,124541641641,47577957687,273956488]
    | 17 => ![2085546836570,86103776149,18255985585,583025707]
    | 18 => ![1782169323999,111854406776,31719580592,332400310]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130098239710,17273294320,140361184,2767113,103142248,3829079,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 58963554, 58963554, 145599142, 145599142, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 91141026, 93522412, 137460021, 165603660],[5747876, 5747876, 5747876, 5747876, 5747876, 5747876, 6850887, 6850887, 2652060, 2652060, 3698827, 5646795, 5646795, 5646795, 3698827, 5646795, 5646795, 5646795, 3698827, 6048610, 8564820, 4365826, 4245518, 2830838, 2311701]⟩,
⟨67524,120158696006,19522369744,129511539,3005428,95169554,4166189,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 160693142, 160693142, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 90631074, 96021308, 137356728, 165603660],[6138183, 6138183, 6138183, 6138183, 6138183, 6138183, 7090910, 7090910, 2393495, 2393495, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4391589, 4130174, 2833107, 2311701]⟩,
⟨67524,129131722955,17491993673,129511539,3005428,95169554,4166189,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 147066876, 147066876, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67217625, 46574327, 90631074, 93765404, 137356728, 165603660],[6138183, 6138183, 6138183, 6138183, 6138183, 6138183, 7090910, 7090910, 2620467, 2620467, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5987705, 8727021, 4391589, 4233242, 2833107, 2311701]⟩,
⟨52162,89363615133,17273350787,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 145599142, 145599142, 111826093, 71128700, 71128700, 71128700, 117971501, 71128700, 71128700, 71128700, 117971501, 66546790, 52433072, 93522412, 93522412, 138063559, 165603660],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5719223, 5719223, 2652060, 2652060, 3521107, 5646795, 5646795, 5646795, 3326332, 5646795, 5646795, 5646795, 3326332, 6048610, 7727006, 4245518, 4245518, 2817581, 2311701]⟩,
⟨53724,86515731438,18448091718,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73512075, 73512075, 153483095, 153483095, 117881294, 74980205, 74980205, 74980205, 121264507, 74980205, 74980205, 74980205, 121264507, 70150191, 53896666, 94827644, 94827644, 138240135, 166208029],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5457022, 5457022, 2513592, 2513592, 3328858, 5342404, 5342404, 5342404, 3234109, 5342404, 5342404, 5342404, 3234109, 5724708, 7515419, 4180646, 4180646, 2813703, 2301634]⟩,
⟨51492,89363615133,17273353757,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 145599142, 145599142, 111826093, 71128700, 71128700, 71128700, 117235101, 71128700, 71128700, 71128700, 117235101, 66546790, 52105775, 93522412, 93522412, 138024072, 165603660],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5782063, 5782063, 2652060, 2652060, 3521107, 5646795, 5646795, 5646795, 3346955, 5646795, 5646795, 5646795, 3346955, 6048610, 7778588, 4245518, 4245518, 2818448, 2311701]⟩,
⟨54930,86381089095,18519092776,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 153959579, 153959579, 118247254, 75212979, 75212979, 75212979, 121275016, 75212979, 75212979, 75212979, 121275016, 70367971, 53901336, 94831553, 94906529, 138240698, 166208414],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5456185, 5456185, 2505656, 2505656, 3318609, 5326298, 5326298, 5326298, 3233815, 5326298, 5326298, 5326298, 3233815, 5707367, 7514753, 4180480, 4177310, 2813690, 2301628]⟩,
⟨51440,89363615133,17273346409,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 145599142, 145599142, 111826093, 71128700, 71128700, 71128700, 115890450, 71128700, 71128700, 71128700, 115890450, 66546790, 51508137, 93522412, 93522412, 137951970, 165603660],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5904143, 5904143, 2652060, 2652060, 3521107, 5646795, 5646795, 5646795, 3384613, 5646795, 5646795, 5646795, 3384613, 6048610, 7872776, 4245518, 4245518, 2820032, 2311701]⟩,
⟨59598,87202507733,23144750503,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 185003566, 185003566, 122805350, 83357324, 83357324, 83357324, 122805350, 83357324, 83357324, 83357324, 122805350, 83357324, 54581502, 95400309, 97316476, 138322757, 166264554],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5337373, 5337373, 2055126, 2055126, 3190957, 4791439, 4791439, 4791439, 3190957, 4791439, 4791439, 4791439, 3190957, 4791439, 7417643, 4156432, 4075410, 2811888, 2300692]⟩,
⟨49350,86089089725,18252027053,0,0,0,0,[101159495, 101159495, 101159495, 101159495, 101159495, 101159495, 112669489, 112669489, 152167157, 152167157, 116870600, 74337337, 74337337, 74337337, 139956150, 74337337, 74337337, 74337337, 139956150, 69548735, 94698049, 94609783, 94609783, 143162634, 166691031],[3912916, 3912916, 3912916, 3912916, 3912916, 3912916, 3491775, 3491775, 2535512, 2535512, 3357163, 5391311, 5391311, 5391311, 2776010, 5391311, 5391311, 5391311, 2776010, 5776065, 4186125, 4190584, 4190584, 2705579, 2293589]⟩,
⟨29424,124520747217,47569349236,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 203370862, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 111613107, 127183488, 127183488, 145203358, 170971810],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1834950, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3528514, 3068344, 3068344, 2660754, 2224642]⟩,
⟨50208,86089089725,18252019731,0,0,0,0,[101159495, 101159495, 101159495, 101159495, 101159495, 101159495, 112669489, 112669489, 152167157, 152167157, 116870600, 74337337, 74337337, 74337337, 139956150, 74337337, 74337337, 74337337, 139956150, 69548735, 85058639, 94609783, 94609783, 141999684, 166691031],[3912916, 3912916, 3912916, 3912916, 3912916, 3912916, 3491775, 3491775, 2535512, 2535512, 3357163, 5391311, 5391311, 5391311, 2776010, 5391311, 5391311, 5391311, 2776010, 5776065, 4690229, 4190584, 4190584, 2731123, 2293589]⟩,
⟨47855,111835561434,31713449809,0,0,0,0,[170456466, 174366463, 174366463, 174366463, 174366463, 174366463, 126784946, 126784946, 202924353, 202924353, 174537379, 118471784, 118471784, 118471784, 174537379, 118471784, 118471784, 118471784, 174537379, 110840166, 77574082, 109095155, 109566457, 141096706, 168162308],[2230868, 2183632, 2183632, 2183632, 2183632, 2183632, 3079505, 3079505, 1838628, 1838628, 2181567, 3312321, 3312321, 3312321, 2181567, 3312321, 3312321, 3312321, 2181567, 3555396, 5162933, 3616084, 3599693, 2750957, 2269082]⟩,
⟨66114,93722934734,27949688053,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 202924353, 202924353, 132668975, 90052516, 90052516, 90052516, 132668975, 90052516, 90052516, 90052516, 132668975, 90052516, 58965443, 98011473, 105384747, 138851659, 166626394],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4698683, 4698683, 1838628, 1838628, 2936074, 4420817, 4420817, 4420817, 2936074, 4420817, 4420817, 4420817, 2936074, 4420817, 6850669, 4046024, 3745125, 2800270, 2294665]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_2_0 lg mn ≤ 105478618691059680 := by decide +kernel
theorem cert : Cert pk1_26_18_2_0 ![5000000000000,1490000000000,0,0] 105478618691059680 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_2_0 105478618691059680 ≤ 107896613881426234 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80902616437,0,0,535290638],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532391787387,56514464895,0,1306248933],
![0,0,0,0],
![35122160766,32482564952,1667496834,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11553270398,0,272018438],
![0,0,0,0],
![398358644755,412132149570,58286237395,1974840996],
![4119708142701,0,0,0],
![40567630913937,0,0,0],
![0,1071298904976,71668840633,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890563418,93738854280,27955317477,452920975]
  | some i => match i.val with
    | 1 => ![448961411439,129356761053,17449873559,402054099]
    | 3 => ![414257557055,119472308087,19686482734,437450629]
    | 4 => ![414257557055,128143840271,17724327550,437450629]
    | 5 => ![763108730003,88551782302,17449873559,667630447]
    | 7 => ![835498566009,86918111301,18367488553,564119164]
    | 9 => ![749842128382,88551782302,17449873559,667630447]
    | 10 => ![822623187003,86395581044,18523107839,573931951]
    | 12 => ![725617605748,88551782302,17449873559,667630447]
    | 13 => ![850192953801,87217366541,23149551640,554621258]
    | 15 => ![2503214827053,86675310098,18332224109,565899865]
    | 16 => ![3251996038193,134999396786,50331740486,332400310]
    | 17 => ![2079620536203,86675310098,18332224109,565899865]
    | 18 => ![1578688663404,120322465531,36942391500,291051565]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129335088951,17445976823,140361184,2767113,103142248,3829079,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 128279774, 128279774, 60913110, 62667794, 62667794, 62667794, 60913110, 62667794, 62667794, 62667794, 60913110, 58630909, 36900977, 82515652, 85987396, 137460021, 165603660],[6090255, 6090255, 6090255, 6090255, 6090255, 6090255, 6850887, 6850887, 3037642, 3037642, 6626070, 6435195, 6435195, 6435195, 6626070, 6435195, 6435195, 6435195, 6626070, 6889247, 11065507, 4841509, 4634979, 2830838, 2311701]⟩,
⟨67524,119452232398,19682224769,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 132543636, 132543636, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59931734, 36044806, 82005700, 88472039, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2938827, 2938827, 6848210, 6435195, 6435195, 6435195, 6848210, 6435195, 6435195, 6435195, 6848210, 6739239, 11332644, 4871846, 4500663, 2833107, 2311701]⟩,
⟨67524,128122364065,17720386487,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 130121394, 130121394, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59472631, 36044806, 82005700, 86292286, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2992032, 2992032, 6848210, 6435195, 6435195, 6435195, 6848210, 6435195, 6435195, 6435195, 6848210, 6792182, 11332644, 4871846, 4616841, 2833107, 2311701]⟩,
⟨52162,88536700507,17446033290,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 128279774, 128279774, 73860027, 62667794, 62667794, 62667794, 73860027, 62667794, 62667794, 62667794, 73860027, 58630909, 42655304, 85943046, 85987396, 138154254, 165603660],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5584547, 5584547, 3037642, 3037642, 5429316, 6435195, 6435195, 6435195, 5429316, 6435195, 6435195, 6435195, 5429316, 6889247, 9546049, 4637617, 4634979, 2815589, 2311701]⟩,
⟨53724,86903293356,18363495904,0,0,0,0,[104208821, 104208821, 104208821, 104208821, 104208821, 104208821, 75928677, 75928677, 134437081, 134437081, 77878233, 65675790, 65675790, 65675790, 77878233, 65675790, 65675790, 65675790, 77878233, 61384367, 44441217, 87006772, 87006772, 138369716, 166296680],[3786022, 3786022, 3786022, 3786022, 3786022, 3786022, 5276779, 5276779, 2897237, 2897237, 5141888, 6127687, 6127687, 6127687, 5141888, 6127687, 6127687, 6127687, 5141888, 6571726, 9154637, 4574688, 4574688, 2810856, 2300157]⟩,
⟨51492,88536700507,17446036260,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 128279774, 128279774, 73123627, 62667794, 62667794, 62667794, 73123627, 62667794, 62667794, 62667794, 73123627, 58630909, 42328006, 85748101, 85987396, 138114767, 165603660],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5643183, 5643183, 3037642, 3037642, 5487951, 6435195, 6435195, 6435195, 5487951, 6435195, 6435195, 6435195, 5487951, 6889247, 9619439, 4649214, 4634979, 2816456, 2311701]⟩,
⟨54930,86380847491,18519092770,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 135481305, 135481305, 77163541, 66185919, 66185919, 66185919, 77163541, 66185919, 66185919, 66185919, 77163541, 61922406, 44123568, 86817574, 87179649, 138331394, 166270462],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5326229, 5326229, 2874301, 2874301, 5191338, 6081373, 6081373, 6081373, 5191338, 6081373, 6081373, 6081373, 5191338, 6511737, 9220223, 4585592, 4565954, 2811698, 2300594]⟩,
⟨51440,88536700507,17446028912,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 128279774, 128279774, 71778975, 62667794, 62667794, 62667794, 71778975, 62667794, 62667794, 62667794, 71778975, 58630909, 41730369, 85392136, 85987396, 138042665, 165603660],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5750582, 5750582, 3037642, 3037642, 5595018, 6435195, 6435195, 6435195, 5595018, 6435195, 6435195, 6435195, 5595018, 6889247, 9761984, 4670390, 4634979, 2818040, 2311701]⟩,
⟨59598,87202500264,23144750796,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 166525291, 166525291, 78693875, 81351670, 81351670, 81351670, 78693875, 81351670, 81351670, 81351670, 78693875, 76111222, 44803734, 87222694, 92319154, 138413452, 166326602],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5220344, 5220344, 2296349, 2296349, 5085454, 4910754, 4910754, 4910754, 5085454, 4910754, 4910754, 4910754, 5085454, 5264149, 9079787, 4563780, 4306307, 2809896, 2299659]⟩,
⟨49350,86660531366,18328253264,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103975163, 113140006, 113140006, 134200451, 134200451, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 85585065, 86967597, 86967597, 143333533, 166583861],[3795480, 3795480, 3795480, 3795480, 3795480, 3794148, 3475411, 3475411, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 4658913, 4576667, 4576667, 2701825, 2295374]⟩,
⟨29424,134976813357,50322687279,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 210063299, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 104058076, 122515779, 122515779, 145562217, 171217317],[2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1779825, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3791265, 3199066, 3199066, 2652872, 2221676]⟩,
⟨50208,86660531366,18328245942,0,0,0,0,[103975163, 103936881, 103936881, 103936881, 103936881, 103936881, 113140006, 113140006, 134200451, 134200451, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 75134667, 86967597, 86967597, 142072740, 166583861],[3794148, 3795480, 3795480, 3795480, 3795480, 3795480, 3475411, 3475411, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 5331717, 4576667, 4576667, 2729519, 2295374]⟩,
⟨47855,120302252535,36935417194,0,0,0,0,[193427347, 193427347, 193427347, 193427347, 193427347, 193427347, 117181568, 117181568, 202924353, 202924353, 119131124, 126565401, 126565401, 126565401, 119131124, 126565401, 126565401, 126565401, 119131124, 118412412, 62776288, 97927511, 107641585, 140581759, 167810014],[1953360, 1953360, 1953360, 1953360, 1953360, 1953360, 3348454, 3348454, 1838628, 1838628, 3293856, 3085654, 3085654, 3085654, 3293856, 3085654, 3085654, 3085654, 3293856, 3313984, 6424054, 4049574, 3666637, 2762268, 2274950]⟩,
⟨66114,93722934734,27949687948,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 86607944, 86607944, 198772554, 198772554, 88557500, 94083856, 94083856, 94083856, 88557500, 94083856, 94083856, 94083856, 88557500, 89976178, 49187675, 89833859, 97657867, 138942355, 166688442],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4598063, 4598063, 1888785, 1888785, 4496346, 4217154, 4217154, 4217154, 4496346, 4217154, 4217154, 4217154, 4496346, 4424674, 8253209, 4431864, 4060975, 2798278, 2293632]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_10_0 lg mn ≤ 103041945219484572 := by decide +kernel
theorem cert : Cert pk1_26_26_10_0 ![5000000000000,1490000000000,0,0] 103041945219484572 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_10_0 103041945219484572 ≤ 105459940409851126 := by decide +kernel
end pk1_26_26_10_0_v

namespace pk1_26_26_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80902616437,0,0,535290638],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532391787387,55790180496,0,1157181650],
![0,0,0,0],
![448408447382,60331327240,3174744619,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7544134267,0,253165775],
![0,0,0,0],
![78123558429,338516919992,55847436131,2181108243],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1145821875723,68235696650,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890563418,95874658546,27533173900,452920975]
  | some i => match i.val with
    | 1 => ![448961411439,130025195462,17298623409,402054099]
    | 3 => ![414257554518,120091090915,19546467347,437450629]
    | 4 => ![414257554518,129027925369,17524280762,437450629]
    | 5 => ![763108730003,89276155612,17298623409,683451929]
    | 7 => ![822433841537,86395907582,18481485039,574081452]
    | 9 => ![749842119771,89276155612,17298623409,683451929]
    | 10 => ![822623187003,86395594669,18523108142,573931944]
    | 12 => ![725617609413,89276155612,17298623409,683451929]
    | 13 => ![850192953801,87217366541,23149551367,554621258]
    | 15 => ![2548120685971,86422325977,18202010104,590704048]
    | 16 => ![2912564118384,124541642554,50830921188,332400310]
    | 17 => ![2121243417566,86422325977,18202010104,590704048]
    | 18 => ![1677809012991,124541641641,33703384764,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130003415404,17294751101,140361184,2767113,103142248,3829079,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 137378678, 137378678, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 80968007, 84784529, 132401847, 160586905],[6090255, 6090255, 6090255, 6090255, 6090255, 6090255, 6850887, 6850887, 2832625, 2832625, 4761907, 5997221, 5997221, 5997221, 4761907, 5997221, 5997221, 5997221, 4761907, 6422687, 10403645, 4933577, 4706536, 2941942, 2395265]⟩,
⟨67524,120070915288,19542231995,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 152461981, 152461981, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 80359434, 87281653, 132298554, 160586905],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2530601, 2530601, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4970213, 4560801, 2944211, 2395265]⟩,
⟨67524,129006306377,17520372008,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 138892868, 138892868, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63481666, 38340451, 80359434, 85035211, 132298554, 160586905],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2799365, 2799365, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6351621, 10642971, 4970213, 4691623, 2944211, 2395265]⟩,
⟨52162,89260956825,17294807568,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 137378678, 137378678, 96800668, 67112816, 67112816, 67112816, 96800668, 67112816, 67112816, 67112816, 96800668, 62789598, 44950949, 84784524, 84784529, 133096080, 160586905],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5584547, 5584547, 2832625, 2832625, 4097220, 5997221, 5997221, 5997221, 4097220, 5997221, 5997221, 5997221, 4097220, 6422687, 9049392, 4706536, 4706536, 2926693, 2395265]⟩,
⟨53724,86381173976,18477473979,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 75203476, 75203476, 145315821, 145315821, 100093674, 70990306, 70990306, 70990306, 100093674, 70990306, 70990306, 70990306, 100093674, 66417310, 46414543, 86098562, 86098567, 133272656, 161253322],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5326956, 5326956, 2658284, 2658284, 3957982, 5657815, 5657815, 5657815, 3957982, 5657815, 5657815, 5657815, 3957982, 6060365, 8757292, 4628365, 4628365, 2922814, 2384164]⟩,
⟨51492,89260956825,17294810538,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 137378678, 137378678, 96064267, 67112816, 67112816, 67112816, 96064267, 67112816, 67112816, 67112816, 96064267, 62789598, 44623651, 84784524, 84784529, 133056593, 160586905],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5643183, 5643183, 2832625, 2832625, 4128357, 5997221, 5997221, 5997221, 4128357, 5997221, 5997221, 5997221, 4128357, 6422687, 9116970, 4706536, 4706536, 2927560, 2395265]⟩,
⟨54930,86380861114,18519093073,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 145595117, 145595117, 100104182, 71126748, 71126748, 71126748, 100104182, 71126748, 71126748, 71126748, 100104182, 66544964, 46419213, 86101882, 86144806, 133273220, 161253707],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5326229, 5326229, 2652149, 2652149, 3957538, 5646951, 5646951, 5646951, 3957538, 5646951, 5646951, 5646951, 3957538, 6048775, 8756407, 4628168, 4625614, 2922802, 2384158]⟩,
⟨51440,89260956825,17294803190,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 137378678, 137378678, 94719616, 67112816, 67112816, 67112816, 94719616, 67112816, 67112816, 67112816, 94719616, 62789598, 44026014, 84400777, 84784529, 132984491, 160586905],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5750582, 5750582, 2832625, 2832625, 4185213, 5997221, 5997221, 5997221, 4185213, 5997221, 5997221, 5997221, 4185213, 6422687, 9240365, 4729365, 4706536, 2929144, 2395265]⟩,
⟨59598,87202500264,23144750523,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 176639103, 176639103, 101634516, 83256363, 83256363, 83256363, 101634516, 83256363, 83256363, 83256363, 101634516, 80733780, 47099379, 86585349, 91284310, 133355278, 161309847],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5220344, 5220344, 2156176, 2156176, 3892831, 4797445, 4797445, 4797445, 3892831, 4797445, 4797445, 4797445, 3892831, 4947511, 8627550, 4599407, 4358587, 2920999, 2383223]⟩,
⟨49350,86407588105,18198060290,0,0,0,0,[102734957, 102734957, 102734957, 102734957, 102734957, 102734957, 112336371, 112336371, 143440512, 143440512, 110168177, 70074171, 70074171, 70074171, 131929792, 70074171, 70074171, 70074171, 131929792, 65560191, 88988573, 85788094, 85788099, 138409017, 161590475],[3846301, 3846301, 3846301, 3846301, 3846301, 3846301, 3503360, 3503360, 2699475, 2699475, 3578766, 5730761, 5730761, 5730761, 2952310, 5730761, 5730761, 5730761, 2952310, 6138183, 4474568, 4646835, 4646835, 2809993, 2378548]⟩,
⟨29424,124520748130,50821787360,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 191222152, 191222152, 202924353, 202924353, 202924353, 177033638, 177033638, 170456466, 202924353, 177033638, 177033638, 177033638, 202924353, 165629631, 97979671, 122035469, 122035474, 139493752, 165509388],[1838628, 1838628, 1838628, 2230868, 2230868, 1838628, 1980001, 1980001, 1838628, 1838628, 1838628, 2151410, 2151410, 2230868, 1838628, 2151410, 2151410, 2151410, 1838628, 2311268, 4047368, 3212518, 3212517, 2786167, 2313271]⟩,
⟨50208,86407588105,18198052967,0,0,0,0,[102734957, 102734957, 102734957, 102734957, 102734957, 102734957, 112336371, 112336371, 143440512, 143440512, 110168177, 70074171, 70074171, 70074171, 131929792, 70074171, 70074171, 70074171, 131929792, 65560191, 78457181, 85788094, 85788099, 137138453, 161590475],[3846301, 3846301, 3846301, 3846301, 3846301, 3846301, 3503360, 3503360, 2699475, 2699475, 3578766, 5730761, 5730761, 5730761, 2952310, 5730761, 5730761, 5730761, 2952310, 6138183, 5101831, 4646835, 4646835, 2837901, 2378548]⟩,
⟨47855,124520747217,33696933582,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 122683534, 122683534, 202924353, 247456579, 147573731, 120888578, 120888578, 120888578, 147573731, 120888578, 120888578, 120888578, 147573731, 113101277, 67517311, 101098576, 103008537, 135818608, 162995095],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 3194368, 3194368, 1838628, 1471818, 2612024, 3244637, 3244637, 3244637, 2612024, 3244637, 3244637, 3244637, 2612024, 3476758, 5960497, 3915492, 3834733, 2866892, 2355152]⟩,
⟨66114,95858394052,27527612550,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 86607944, 86607944, 206053732, 202924353, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 51483320, 89701489, 96154065, 133884181, 161671687],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4598063, 4598063, 1812851, 1838628, 3532512, 4355956, 4355956, 4355956, 3532512, 4355956, 4355956, 4355956, 3532512, 4355956, 7876687, 4438551, 4124561, 2909382, 2377196]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_26_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_18_0 lg mn ≤ 102471964302241078 := by decide +kernel
theorem cert : Cert pk1_26_26_18_0 ![5000000000000,1490000000000,0,0] 102471964302241078 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_18_0 102471964302241078 ≤ 104889959492607632 := by decide +kernel
end pk1_26_26_18_0_v

namespace pk1_26_26_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,42460673788,0,390235800],
![0,0,0,0],
![0,36381245594,3179267359,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962533717],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272026984],
![0,0,0,0],
![360456888335,363776545956,52722764594,2305734293],
![2802245993543,0,0,0],
![40185675086441,0,0,0],
![0,1144694655985,72226067273,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416728722,108306396042,31514293317,378136459]
  | some i => match i.val with
    | 1 => ![448961414032,133871046509,16428401287,402054099]
    | 3 => ![414257560475,123651270577,18740885953,437451355]
    | 4 => ![414257560475,133871046509,16428401287,437451355]
    | 5 => ![1065815785806,96830637119,16820453655,566135063]
    | 7 => ![1158822203273,96841355076,16825630162,519071243]
    | 9 => ![1046388546821,95405232347,17793027749,578059888]
    | 10 => ![1158419071356,96834580637,16819776725,519448834]
    | 12 => ![1003619624609,96041151631,17359052412,604312031]
    | 13 => ![1179812614908,97218071984,21035877240,508473790]
    | 15 => ![3068054252886,96830637119,16820453655,519379281]
    | 16 => ![3442539031319,145154507252,48819970025,273956488]
    | 17 => ![3068054252886,96830637119,16820453655,519379281]
    | 18 => ![2752706609948,131014917609,43493519905,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133848645317,16424669526,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64275021, 64275021, 64275021, 63016956, 64275021, 64275021, 64275021, 63016956, 60134603, 36900977, 75370193, 80351636, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 3563463, 3563463, 6399340, 6270153, 6270153, 6270153, 6399340, 6270153, 6270153, 6270153, 6399340, 6715845, 11065507, 5315421, 4970753, 2941942, 2395265]⟩,
⟨67524,123630519954,18736780709,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 74761620, 82920569, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6205675, 6205675, 6205675, 6605600, 6205675, 6205675, 6205675, 6605600, 6496654, 11332644, 5357528, 4817421, 2944211, 2395265]⟩,
⟨67524,133848645317,16424669526,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64275021, 64275021, 64275021, 61090620, 64275021, 64275021, 64275021, 61090620, 60134603, 36044806, 74761620, 80351636, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6270153, 6270153, 6270153, 6605600, 6270153, 6270153, 6270153, 6605600, 6715845, 11332644, 5357528, 4970753, 2944211, 2395265]⟩,
⟨52162,96814218227,16816715042,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 80787161, 80787166, 133415305, 161022435],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2902435, 2902435, 4877112, 6138183, 6138183, 6138183, 4877112, 6138183, 6138183, 6138183, 4877112, 6577190, 8977057, 4944336, 4944335, 2919681, 2388010]⟩,
⟨53724,96824934454,16821886535,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134235170, 134235170, 87079766, 65577159, 65577159, 65577159, 87079766, 65577159, 65577159, 65577159, 87079766, 61352861, 47595822, 80792912, 80792916, 133692131, 161028185],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2901672, 2901672, 4571001, 6136642, 6136642, 6136642, 4571001, 6136642, 6136642, 6136642, 4571001, 6575359, 8533499, 4943994, 4943993, 2913600, 2387914]⟩,
⟨51492,95389043669,17789135028,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140726525, 140726525, 80838806, 68748345, 68748345, 68748345, 80838806, 68748345, 68748345, 68748345, 80838806, 64319769, 44821994, 81000514, 81867596, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2759088, 2759088, 4941263, 5848732, 5848732, 5848732, 4941263, 5848732, 5848732, 5848732, 4941263, 6265558, 9076017, 4931644, 4880062, 2920951, 2383198]⟩,
⟨54930,96818161108,16816036757,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134195894, 134195894, 87057389, 65557972, 65557972, 65557972, 87057389, 65557972, 65557972, 65557972, 87057389, 61334910, 47585877, 80786409, 80786414, 133690931, 161021683],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2902535, 2902535, 4572131, 6138410, 6138410, 6138410, 4572131, 6138410, 6138410, 6138410, 4572131, 6577429, 8535383, 4944381, 4944380, 2913627, 2388023]⟩,
⟨51440,96024860247,17355222433,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67325748, 67325748, 67325748, 78464793, 67325748, 67325748, 67325748, 78464793, 62988811, 43766851, 80250510, 81385494, 133230183, 161224265],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2825073, 2825073, 5101304, 5977889, 5977889, 5977889, 5101304, 5977889, 5977889, 5977889, 5101304, 6402231, 9296809, 4977750, 4908741, 2923747, 2384648]⟩,
⟨59598,97201590519,21031417769,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79378595, 79378595, 79378595, 88244898, 79378595, 79378595, 79378595, 88244898, 74265247, 48113672, 83340265, 85470069, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2490181, 2490181, 4512138, 5038078, 5038078, 5038078, 4512138, 5038078, 5038078, 5038078, 4512138, 5397051, 8439182, 4792454, 4665754, 2912228, 2378672]⟩,
⟨49350,96814218227,16816726972,0,0,0,0,[112842495, 112842495, 112842495, 112842495, 112842495, 112842495, 103809884, 103809884, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 80787161, 80787166, 139374799, 161022435],[3485758, 3485758, 3485758, 3485758, 3485758, 3485758, 3800850, 3800850, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 4186125, 4944336, 4944335, 2788779, 2388010]⟩,
⟨29424,145130283697,48811160980,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 103936881, 116335343, 116335348, 140489421, 166190559],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 2230868, 2413767, 3795480, 3372153, 3372153, 2764296, 2301925]⟩,
⟨50208,96814218227,16816719650,0,0,0,0,[112842495, 112842495, 112842495, 112842495, 112842495, 112842495, 103809884, 103809884, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 80787161, 80787166, 139374799, 161022435],[3485758, 3485758, 3485758, 3485758, 3485758, 3485758, 3800850, 3800850, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 4186125, 4944336, 4944335, 2788779, 2388010]⟩,
⟨47855,130992977703,43485487543,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 175552892, 175552892, 202924353, 202924353, 175552892, 152996052, 152996052, 152996052, 175552892, 152996052, 152996052, 152996052, 175552892, 143140476, 86918182, 110418203, 110418208, 138436193, 164785875],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2169299, 2169299, 1838628, 1838628, 2169299, 2521705, 2521705, 2521705, 2169299, 2521705, 2521705, 2521705, 2169299, 2706066, 4579607, 3570071, 3570071, 2809396, 2325323]⟩,
⟨75098,108288123730,31508041820,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 191970185, 191970185, 109371421, 113727452, 113727452, 113727452, 109371421, 113727452, 113727452, 113727452, 109371421, 106401448, 57503469, 90014607, 97110515, 134887443, 162358053],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3606476, 3606476, 1970964, 1970964, 3606476, 3454981, 3454981, 3454981, 3606476, 3454981, 3454981, 3454981, 3606476, 3709766, 7030913, 4422733, 4084119, 2887345, 2365763]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_24_0 lg mn ≤ 110165202969210031 := by decide +kernel
theorem cert : Cert pk1_26_26_24_0 ![5000000000000,1490000000000,0,0] 110165202969210031 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_24_0 110165202969210031 ≤ 112683749783067795 := by decide +kernel
end pk1_26_26_24_0_v

namespace pk1_26_26_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80902616437,0,0,535290638],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532391787387,55790069568,0,1161596307],
![0,0,0,0],
![448408447382,60449150564,3174767784,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7426310943,0,254677825],
![0,0,0,0],
![78123558429,388608659026,58672260401,2025484812],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1070982769364,69926820164,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890563418,95270105747,27652664326,452920975]
  | some i => match i.val with
    | 1 => ![448961411439,130025297836,17298599943,402054099]
    | 3 => ![414257554518,120091185684,19546445963,437450629]
    | 4 => ![414257554518,129028060770,17524250124,437450629]
    | 5 => ![763108730003,89276177629,17298599943,677525222]
    | 7 => ![822433841537,86396042022,18481452998,574081193]
    | 9 => ![749842119771,89276177629,17298599943,677525222]
    | 10 => ![822623187003,86395632576,18523108080,573932664]
    | 12 => ![725617605748,89276177629,17298599943,677525222]
    | 13 => ![850192953801,87217366541,23149551368,555512422]
    | 15 => ![2535827286123,86446174383,18136414306,591509443]
    | 16 => ![3123384626075,124541645151,50874341234,332400310]
    | 17 => ![2109957231953,86446174383,18136414306,591509443]
    | 18 => ![1666486358152,124541641641,33546302700,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130003517761,17294727639,140361184,2767113,103142248,3829079,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 137378678, 137378678, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 84937980, 87922602, 137460021, 165603660],[6090255, 6090255, 6090255, 6090255, 6090255, 6090255, 6850887, 6850887, 2832625, 2832625, 4761907, 5997221, 5997221, 5997221, 4761907, 5997221, 5997221, 5997221, 4761907, 6422687, 10403645, 4697407, 4528421, 2830838, 2311701]⟩,
⟨67524,120071010041,19542210615,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 152461993, 152461993, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 90419728, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2530601, 2530601, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4727744, 4402266, 2833107, 2311701]⟩,
⟨67524,129006441756,17520341375,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 138892818, 138892818, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63481643, 38340451, 84428028, 88173276, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2799366, 2799366, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6351623, 10642971, 4727744, 4515757, 2833107, 2311701]⟩,
⟨52162,89260978839,17294784105,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 137378678, 137378678, 96800668, 67112816, 67112816, 67112816, 96800668, 67112816, 67112816, 67112816, 96800668, 62789598, 44950949, 87922602, 87922602, 138154254, 165603660],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5584547, 5584547, 2832625, 2832625, 4097220, 5997221, 5997221, 5997221, 4097220, 5997221, 5997221, 5997221, 4097220, 6422687, 9049392, 4528421, 4528421, 2815589, 2311701]⟩,
⟨53724,86381308395,18477441943,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 75203476, 75203476, 145315763, 145315763, 100093674, 70990277, 70990277, 70990277, 100093674, 70990277, 70990277, 70990277, 100093674, 65921567, 46414543, 89236630, 89236630, 138330830, 166270077],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5326956, 5326956, 2658285, 2658285, 3957982, 5657817, 5657817, 5657817, 3957982, 5657817, 5657817, 5657817, 3957982, 6105373, 8757292, 4462036, 4462036, 2811710, 2300600]⟩,
⟨51492,89260978839,17294787075,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 137378678, 137378678, 96064267, 67112816, 67112816, 67112816, 96064267, 67112816, 67112816, 67112816, 96064267, 62789598, 44623651, 87922602, 87922602, 138114767, 165603660],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5643183, 5643183, 2832625, 2832625, 4128357, 5997221, 5997221, 5997221, 4128357, 5997221, 5997221, 5997221, 4128357, 6422687, 9116970, 4528421, 4528421, 2816456, 2311701]⟩,
⟨54930,86380899015,18519093011,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 145595272, 145595272, 100104182, 71126824, 71126824, 71126824, 100104182, 71126824, 71126824, 71126824, 100104182, 66545035, 46419213, 89239902, 89282905, 138331394, 166270462],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5326229, 5326229, 2652145, 2652145, 3957538, 5646944, 5646944, 5646944, 3957538, 5646944, 5646944, 5646944, 3957538, 6048769, 8756407, 4461871, 4459698, 2811698, 2300594]⟩,
⟨51440,89260978839,17294779727,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 137378678, 137378678, 94719616, 67112816, 67112816, 67112816, 94719616, 67112816, 67112816, 67112816, 94719616, 62789598, 44026014, 87814464, 87922602, 138042665, 165603660],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5750582, 5750582, 2832625, 2832625, 4185213, 5997221, 5997221, 5997221, 4185213, 5997221, 5997221, 5997221, 4185213, 6422687, 9240365, 4533884, 4528421, 2818040, 2311701]⟩,
⟨59598,87202500264,23144750524,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 176639259, 176639259, 101634516, 83256363, 83256363, 83256363, 101634516, 83256363, 83256363, 83256363, 101634516, 80733851, 47099379, 89645022, 94422409, 138413452, 166326602],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5220344, 5220344, 2156174, 2156174, 3892831, 4797445, 4797445, 4797445, 3892831, 4797445, 4797445, 4797445, 3892831, 4947507, 8627550, 4441404, 4200051, 2809896, 2299659]⟩,
⟨49350,86431432659,18132475086,0,0,0,0,[102852913, 102852913, 102852913, 102852913, 102852913, 102852913, 111931534, 111931534, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 88685285, 88853327, 88853327, 143430601, 166534386],[3841313, 3841313, 3841313, 3841313, 3841313, 3841313, 3517440, 3517440, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961200, 5747876, 5747876, 5747876, 2961200, 6158834, 4489890, 4481400, 4481400, 2699693, 2296198]⟩,
⟨29424,124520750726,50865200392,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 177176048, 177176048, 177176048, 202924353, 177176048, 177176048, 170456466, 202924353, 165762867, 103180778, 123048238, 125221808, 145179416, 170955430],[2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2149690, 2149690, 2149690, 1838628, 2149690, 2149690, 2230868, 1838628, 2309049, 3827450, 3184154, 3123282, 2661280, 2224840]⟩,
⟨50208,86431432659,18132467763,0,0,0,0,[102852913, 102852913, 102852913, 102852913, 102852913, 102852913, 111931534, 111931534, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 78178741, 88853327, 88853327, 142163035, 166534386],[3841313, 3841313, 3841313, 3841313, 3841313, 3841313, 3517440, 3517440, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961200, 5747876, 5747876, 5747876, 2961200, 6158834, 5121096, 4481400, 4481400, 2727535, 2296198]⟩,
⟨47855,124520747217,33539876888,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 122055038, 122055038, 202924353, 202924353, 146945235, 120373730, 120373730, 120373730, 146945235, 120373730, 120373730, 120373730, 146945235, 112619594, 67237973, 101639976, 105972134, 140843081, 167988794],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 3211970, 3211970, 1838628, 1838628, 2622493, 3259056, 3259056, 3259056, 2622493, 3259056, 3259056, 3259056, 2622493, 3493510, 5985858, 3892600, 3724697, 2756528, 2271972]⟩,
⟨66114,95253938893,27647083678,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 86607944, 86607944, 202924353, 202924353, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 51483320, 92256187, 99424906, 138942355, 166688442],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4598063, 4598063, 1838628, 1838628, 3532512, 4355956, 4355956, 4355956, 3532512, 4355956, 4355956, 4355956, 3532512, 4355956, 7876687, 4309488, 3986260, 2798278, 2293632]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_2_0 lg mn ≤ 104318708323108900 := by decide +kernel
theorem cert : Cert pk1_26_26_2_0 ![5000000000000,1490000000000,0,0] 104318708323108900 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_2_0 104318708323108900 ≤ 106736703513475454 := by decide +kernel
end pk1_26_26_2_0_v

namespace pk1_26_26_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,42458985048,0,390235800],
![0,0,0,0],
![0,36380629166,3179688009,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962598563],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272021672],
![0,0,0,0],
![360456888335,414564151994,58757590835,1951029564],
![4025172087462,0,0,0],
![40662166969175,0,0,0],
![0,1069160299048,70707076331,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416707996,108306396042,31514293342,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,133872408408,16428093096,402054255]
    | 3 => ![414257554518,123652531313,18740600679,437450784]
    | 4 => ![414257554518,133872408408,16428093096,437450784]
    | 5 => ![1065815797652,96832813434,16820032866,587973597]
    | 7 => ![1158822203273,96841355076,16825630128,519071649]
    | 9 => ![1046388546821,95407304130,17793027901,603257635]
    | 10 => ![1158419100596,96834343903,16819776973,519340801]
    | 12 => ![1003619624609,96042840370,17359052089,636906105]
    | 13 => ![1179812608541,97218071984,21035877265,508473790]
    | 15 => ![3068054252886,96832813434,16820032866,519314696]
    | 16 => ![3577621908399,145156812419,48819549311,332400310]
    | 17 => ![3068054252886,96832813434,16820032866,519314696]
    | 18 => ![2752725585467,131017065610,43493036185,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133850006997,16424361385,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64275389, 64275389, 64275389, 63016956, 64275389, 64275389, 64275389, 63016956, 60134948, 36900977, 81126501, 87055817, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 3563463, 3563463, 6399340, 6270115, 6270115, 6270115, 6399340, 6270115, 6270115, 6270115, 6399340, 6715805, 11065507, 4924149, 4572210, 2830838, 2311701]⟩,
⟨67524,123631780487,18736495481,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 80616548, 89624776, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6205675, 6205675, 6205675, 6605600, 6205675, 6205675, 6205675, 6605600, 6496654, 11332644, 4954485, 4442427, 2833107, 2311701]⟩,
⟨67524,133850006997,16424361385,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64275389, 64275389, 64275389, 61090620, 64275389, 64275389, 64275389, 61090620, 60134948, 36044806, 80616548, 87055817, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6270115, 6270115, 6270115, 6605600, 6270115, 6270115, 6270115, 6605600, 6715805, 11332644, 4954485, 4572210, 2833107, 2311701]⟩,
⟨52162,96816394191,16816294321,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 86129893, 87491222, 138473479, 166039065],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2902435, 2902435, 4877112, 6138183, 6138183, 6138183, 4877112, 6138183, 6138183, 6138183, 4877112, 6577190, 8977057, 4626502, 4550214, 2808577, 2304448]⟩,
⟨53724,96824934454,16821886501,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134237993, 134237993, 87079766, 65578538, 65578538, 65578538, 87079766, 65578538, 65578538, 65578538, 87079766, 61354151, 47595822, 87496567, 87497440, 138750305, 166045283],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2901610, 2901610, 4571001, 6136517, 6136517, 6136517, 4571001, 6136517, 6136517, 6136517, 4571001, 6575210, 8533499, 4549944, 4549900, 2802497, 2304345]⟩,
⟨51492,95391115117,17789135180,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140729348, 140729348, 80838806, 68749724, 68749724, 68749724, 80838806, 68749724, 68749724, 68749724, 80838806, 64321059, 44821994, 85844419, 88572120, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2759026, 2759026, 4941263, 5848606, 5848606, 5848606, 4941263, 5848606, 5848606, 5848606, 4941263, 6265426, 9076017, 4643484, 4495607, 2809847, 2299634]⟩,
⟨54930,96817924413,16816037005,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134198717, 134198717, 87057389, 65559351, 65559351, 65559351, 87057389, 65559351, 65559351, 65559351, 87057389, 61336200, 47585877, 87490644, 87490938, 138749105, 166038780],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2902473, 2902473, 4572131, 6138269, 6138269, 6138269, 4572131, 6138269, 6138269, 6138269, 4572131, 6577280, 8535383, 4550243, 4550228, 2802523, 2304453]⟩,
⟨51440,96026548714,17355222110,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67327127, 67327127, 67327127, 78464793, 67327127, 67327127, 67327127, 78464793, 62990101, 43766851, 85215955, 88090017, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2825073, 2825073, 5101304, 5977763, 5977763, 5977763, 5101304, 5977763, 5977763, 5977763, 5101304, 6402098, 9296809, 4680871, 4519963, 2812643, 2301084]⟩,
⟨59598,97201590519,21031417794,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79379974, 79379974, 79379974, 88244898, 79379974, 79379974, 79379974, 88244898, 74266537, 48113672, 87805009, 92174593, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2490181, 2490181, 4512138, 5037982, 5037982, 5037982, 4512138, 5037982, 5037982, 5037982, 4512138, 5396948, 8439182, 4534361, 4313610, 2801124, 2295108]⟩,
⟨49350,96816394191,16816306251,0,0,0,0,[112855009, 112855009, 112855009, 112855009, 112855009, 112855009, 103807288, 103807288, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 87491222, 87491222, 144432973, 166039065],[3485323, 3485323, 3485323, 3485323, 3485323, 3485323, 3800959, 3800959, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 4186125, 4550214, 4550214, 2677676, 2304448]⟩,
⟨29424,145132588492,48810740334,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 107269480, 123039404, 123039404, 145949658, 171482379],[2230868, 2230868, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3679578, 3184402, 3184402, 2644361, 2218474]⟩,
⟨50208,96816394191,16816298929,0,0,0,0,[112855009, 112855009, 112855009, 112855009, 112855009, 112855009, 103807288, 103807288, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 87491222, 87491222, 144432973, 166039065],[3485323, 3485323, 3485323, 3485323, 3485323, 3485323, 3800959, 3800959, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 4186125, 4550214, 4550214, 2677676, 2304448]⟩,
⟨47855,130995125357,43485003901,0,0,0,0,[202924353, 208062283, 202924353, 202924353, 202924353, 202924353, 175553938, 175553938, 202924353, 202924353, 175553938, 152995846, 152995846, 152995846, 170456466, 152995846, 152995846, 152995846, 175553938, 143140283, 86918647, 110918037, 117122194, 143494423, 169802669],[1838628, 1796307, 1838628, 1838628, 1838628, 1838628, 2169286, 2169286, 1838628, 1838628, 2169286, 2521709, 2521709, 2521709, 2230868, 2521709, 2521709, 2521709, 2169286, 2706070, 4579579, 3552687, 3350117, 2698291, 2241758]⟩,
⟨75098,108288123730,31508041845,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 191970185, 191970185, 109371421, 113728831, 113728831, 113728831, 109371421, 113728831, 113728831, 113728831, 109371421, 106402738, 57503469, 93397762, 103815039, 139945617, 167374808],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3606476, 3606476, 1970964, 1970964, 3606476, 3454933, 3454933, 3454933, 3606476, 3454933, 3454933, 3454933, 3606476, 3709722, 7030913, 4251816, 3800632, 2776241, 2282199]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_8_0 lg mn ≤ 111951630834521900 := by decide +kernel
theorem cert : Cert pk1_26_26_8_0 ![5000000000000,1490000000000,0,0] 111951630834521900 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_8_0 111951630834521900 ≤ 114470177648379664 := by decide +kernel
end pk1_26_26_8_0_v

namespace pk1_26_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,42983296744,0,221432255],
![0,0,0,0],
![787258311005,84006677976,5986705850,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,893307323],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,237517303],
![0,0,0,0],
![0,422920650356,68394434179,1644146481],
![5896340463210,0,0,0],
![39840303583257,0,0,0],
![0,994679913458,62012943537,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416710084,108306396042,31514293277,378136459]
  | some i => match i.val with
    | 1 => ![448961423511,133111450256,16600279567,402054099]
    | 3 => ![414257559751,122948097441,18899996798,437450698]
    | 4 => ![414257559751,133111450256,16600279567,437450698]
    | 5 => ![1065815813027,96833326328,16820000161,568661411]
    | 7 => ![1158822205361,96841355076,16825629839,519071969]
    | 9 => ![1046388546821,94976839069,17793027798,579053928]
    | 10 => ![1158419078149,96834485791,16819776870,519327161]
    | 12 => ![1003619624609,95518538837,17359052218,604980533]
    | 13 => ![1179812611669,97218071984,21035877236,509535595]
    | 15 => ![2641252698059,96833326328,16820000161,519309615]
    | 16 => ![3326884210358,128671203531,46012541055,332400310]
    | 17 => ![2641252698059,96833326328,16820000161,519309615]
    | 18 => ![2862511377300,128671203531,40675123535,332400310]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133089171744,16596520047,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 151561287, 151561287, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69271826, 47430497, 95998810, 101070938, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2545604, 2545604, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5801205, 8564820, 4131125, 3916660, 2734334, 2239129]⟩,
⟨67524,122927460387,18895865857,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166992666, 166992666, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 103625688, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2288564, 2288564, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4149141, 3808638, 2736602, 2239129]⟩,
⟨67524,133089171744,16596520047,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 151561287, 151561287, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69271826, 46574327, 95572722, 101070938, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2545604, 2545604, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5801205, 8727021, 4149141, 3916660, 2736602, 2239129]⟩,
⟨52162,96816907002,16816261621,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 100179363, 101315025, 142866985, 170204592],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 3112237, 5357528, 5357528, 5357528, 3112237, 5740991, 7246150, 3954359, 3906340, 2712073, 2235063]⟩,
⟨53724,96824934454,16821886212,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153073417, 153073417, 117566656, 74780074, 74780074, 74780074, 130778797, 74780074, 74780074, 74780074, 130778797, 69962953, 58125343, 101321279, 101321279, 143143811, 170210846],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2520416, 2520416, 3337669, 5356251, 5356251, 5356251, 2977592, 5356251, 5356251, 5356251, 2977592, 5739616, 6950890, 3906075, 3906075, 2705992, 2234959]⟩,
⟨51492,94960719580,17789135077,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159564771, 159564771, 122552284, 77951261, 77951261, 77951261, 124537837, 77951261, 77951261, 77951261, 124537837, 72929860, 55351515, 99940837, 102395959, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2412290, 2412290, 3198044, 5136836, 5136836, 5136836, 3142437, 5136836, 5136836, 5136836, 3142437, 5503380, 7307825, 3964444, 3860635, 2713343, 2228108]⟩,
⟨54930,96818066277,16816036902,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153034141, 153034141, 117536490, 74760887, 74760887, 74760887, 130756420, 74760887, 74760887, 74760887, 130756420, 69945002, 58115398, 101314777, 101314777, 143142611, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2521071, 2521071, 3338514, 5357586, 5357586, 5357586, 2978084, 5357586, 5357586, 5357586, 2978084, 5741046, 6952170, 3906350, 3906350, 2706019, 2235068]⟩,
⟨51440,95502331859,17355222239,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156652744, 156652744, 120315727, 76528664, 76528664, 76528664, 122163824, 76528664, 76528664, 76528664, 122163824, 71598903, 54296372, 99415727, 101913856, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2460796, 2460796, 3260680, 5235266, 5235266, 5235266, 3208923, 5235266, 5235266, 5235266, 3208923, 5609356, 7458352, 3986648, 3881019, 2716139, 2229160]⟩,
⟨59598,97201590519,21031417765,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181324678, 181324678, 131943929, 88581510, 88581510, 88581510, 131943929, 88581510, 88581510, 88581510, 131943929, 82875339, 58643193, 101578995, 105998432, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2099571, 2099571, 2952000, 4495133, 4495133, 4495133, 2952000, 4495133, 4495133, 4495133, 2952000, 4820112, 6887830, 3895178, 3723783, 2704620, 2224825]⟩,
⟨49350,96816907002,16816273551,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 101315025, 101315025, 147556140, 170204592],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800968, 3800968, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4186125, 3906340, 3906340, 2612317, 2235063]⟩,
⟨29424,128649642152,46004185430,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 207424264, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 111613107, 127940361, 133744945, 149596864, 175328655],[1838628, 2230868, 1838628, 1838628, 2230868, 2230868, 1801562, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3528514, 3047147, 2912440, 2578325, 2172008]⟩,
⟨50208,96816907002,16816266229,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 101315025, 101315025, 147556140, 170204592],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800968, 3800968, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4186125, 3906340, 3906340, 2612317, 2235063]⟩,
⟨47855,128649642152,40667546365,0,0,0,0,[170456466, 170456466, 170456466, 202924353, 202924353, 170456466, 181647918, 181647918, 202924353, 202924353, 202924353, 152960101, 152960101, 152960101, 202924353, 152960101, 152960101, 152960101, 202924353, 143106843, 100156670, 122238874, 127815621, 148214698, 174383067],[2230868, 2230868, 2230868, 1838628, 1838628, 2230868, 2095666, 2095666, 1838628, 1838628, 1838628, 2522304, 2522304, 2522304, 1838628, 2522304, 2522304, 2522304, 1838628, 2706804, 3955318, 3206821, 3050641, 2601348, 2183431]⟩,
⟨75098,108288123730,31508041780,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 68032990, 106251985, 117638878, 144339123, 171731653],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3606476, 3606476, 1838628, 1838628, 2520466, 3797016, 3797016, 3797016, 2520466, 3797016, 3797016, 3797016, 2520466, 3797016, 5913678, 3714964, 3335647, 2679737, 2215463]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_26_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_2_0_0 lg mn ≤ 116003690224315635 := by decide +kernel
theorem cert : Cert pk1_26_2_0_0 ![5000000000000,1490000000000,0,0] 116003690224315635 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_2_0_0 116003690224315635 ≤ 118522237038173399 := by decide +kernel
end pk1_26_2_0_0_v

namespace pk1_2_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,43222661946,0,221432255],
![0,0,0,0],
![1451007582143,112401877943,7708194614,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,774270071],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9983323338,0,221136809],
![0,0,0,0],
![0,458504985347,78522977372,1349854011],
![8491626670454,0,0,0],
![38565976895637,0,0,0],
![0,913243727427,55216929665,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416707996,108306396042,31514293351,378136459]
  | some i => match i.val with
    | 1 => ![448961405522,132141405468,16819776576,402054099]
    | 3 => ![414257554518,122050107977,19103189833,437450698]
    | 4 => ![414257554518,132141405468,16819776576,437450698]
    | 5 => ![1065815785806,96834231086,16819776679,568661411]
    | 7 => ![1158822214549,96841355076,16825630051,519071965]
    | 9 => ![1046388546821,94976709334,17793027688,579053928]
    | 10 => ![1158419071238,96834231086,16819776679,519275404]
    | 12 => ![1003619499435,95279163473,17359052217,604980533]
    | 13 => ![1179812614552,97218071984,21035877259,509535595]
    | 15 => ![1977503553801,96834231086,16819776679,519275404]
    | 16 => ![3373310811880,128671203531,40456171141,273956488]
    | 17 => ![1977503553801,96834231086,16819776679,519275404]
    | 18 => ![3003587183534,128671203531,37054080158,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132119283626,16815981605,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 164585535, 164585535, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 111504922, 114478927, 147760845, 175818840],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2328660, 2328660, 3090050, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5325494, 6318346, 3532277, 3428846, 2608908, 2166086]⟩,
⟨67524,122029615954,19099026074,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 179907510, 179907510, 138176346, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 111155610, 117015565, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2116691, 2116691, 2815104, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 3544425, 3353103, 2610628, 2166086]⟩,
⟨67524,132119283626,16815981605,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 164585535, 164585535, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 111155610, 114478927, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2328660, 2328660, 3090050, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5325494, 6406264, 3544425, 3428846, 2610628, 2166086]⟩,
⟨52162,96817811613,16816038175,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 72206010, 114478927, 114478927, 148774303, 175818840],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5561016, 3428846, 3428846, 2592027, 2166086]⟩,
⟨53724,96824934454,16821886424,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 164624811, 164624811, 126438603, 80423193, 80423193, 80423193, 151414130, 80423193, 80423193, 80423193, 151414130, 75242558, 74500551, 114485430, 114485430, 149051129, 175825342],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2328006, 2328006, 3089205, 4965988, 4965988, 4965988, 2548055, 4965988, 4965988, 4965988, 2548055, 5324252, 5378315, 3428620, 3428620, 2587415, 2166007]⟩,
⟨51492,94960589865,17789134967,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 171116166, 171116166, 131424231, 83594379, 83594379, 83594379, 157384574, 83594379, 83594379, 83594379, 157384574, 78209465, 71726722, 114736646, 115296339, 148716479, 176543289],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2222898, 2222898, 2963415, 4777337, 4777337, 4777337, 2448606, 4777337, 4777337, 4777337, 2448606, 5118970, 5599178, 3419883, 3401251, 2592990, 2157334]⟩,
⟨54930,96817811613,16816036711,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74490605, 114478927, 114478927, 149049929, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5379107, 3428846, 3428846, 2587435, 2166086]⟩,
⟨51440,95262995155,17355222238,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 168204138, 168204138, 129187674, 82171782, 82171782, 82171782, 154706227, 82171782, 82171782, 82171782, 154706227, 76878508, 70671579, 114306155, 115078007, 148589181, 176417920],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2268385, 2268385, 3012542, 4861966, 4861966, 4861966, 2493219, 4861966, 4861966, 4861966, 2493219, 5211060, 5683193, 3434855, 3408011, 2595110, 2158848]⟩,
⟨59598,97201590519,21031417788,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 192876072, 192876072, 148136737, 91721345, 91721345, 91721345, 168787236, 91721345, 91721345, 91721345, 168787236, 88154944, 75018400, 116079629, 119162583, 149113605, 176814976],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 1960020, 1960020, 2602646, 4336508, 4336508, 4336508, 2258672, 4336508, 4336508, 4336508, 2258672, 4516683, 5339761, 3379315, 3292975, 2586375, 2154052]⟩,
⟨49350,96817811613,16816050106,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 114478927, 114478927, 151487865, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801026, 3801026, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4186125, 3428846, 3428846, 2546827, 2166086]⟩,
⟨29424,128649642152,40448712911,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671240, 202924353, 202924353, 157885481, 157885481, 157885481, 202924353, 157885481, 157885481, 157885481, 202924353, 147714943, 129133695, 138158321, 140736538, 155642367, 181281527],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1445339, 1838628, 1838628, 2440262, 2440262, 2440262, 1838628, 2440262, 2440262, 2440262, 1838628, 2609672, 3013727, 2815500, 2758869, 2477626, 2100092]⟩,
⟨50208,96817811613,16816042783,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 114478927, 114478927, 151487865, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801026, 3801026, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4186125, 3428846, 3428846, 2546827, 2166086]⟩,
⟨47855,128649642152,37047087814,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 189478738, 189478738, 202924353, 202924353, 202924353, 146733229, 146733229, 146733229, 202924353, 146733229, 146733229, 146733229, 202924353, 137281088, 120012328, 134436862, 136957164, 154541916, 180528670],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2001062, 2001062, 1838628, 1838628, 1838628, 2627150, 2627150, 2627150, 1838628, 2627150, 2627150, 2627150, 1838628, 2834768, 3269177, 2897242, 2841883, 2495956, 2109187]⟩,
⟨75098,108288123730,31508041854,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 84408197, 119910606, 130803029, 150246441, 177589988],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3606476, 3606476, 1838628, 1838628, 1995807, 3826561, 3826561, 3826561, 1995807, 3826561, 3826561, 3826561, 1995807, 3826561, 4728924, 3272026, 2977060, 2567505, 2144689]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_2_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_0_0 lg mn ≤ 120015931234293508 := by decide +kernel
theorem cert : Cert pk1_2_2_0_0 ![5000000000000,1490000000000,0,0] 120015931234293508 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_0_0 120015931234293508 ≤ 122534478048151272 := by decide +kernel
end pk1_2_2_0_0_v

namespace pk1_2_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111374007625,0,0,477140014],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![501920396199,58029148927,0,927896149],
![0,0,0,0],
![1524031499328,107933041616,6618977066,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10156919380,0,221136809],
![0,0,0,0],
![0,456919663036,76041988640,1436121896],
![8491626670454,0,0,0],
![38565976895637,0,0,0],
![0,913131924710,58208490459,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890547957,100413738906,26636023649,452920975]
  | some i => match i.val with
    | 1 => ![448961405522,129584144457,17398422042,402054099]
    | 3 => ![414257555006,119682801361,19638853265,437450718]
    | 4 => ![414257555006,128089048209,17736725962,437450718]
    | 5 => ![763108821715,88506880513,17398422134,626152280]
    | 7 => ![829540480820,86570002476,18443473782,568496810]
    | 9 => ![749842192761,88506880513,17398422134,632562499]
    | 10 => ![822623064695,86395959873,18523108160,573931944]
    | 12 => ![725617752290,88798134510,17398422134,655306358]
    | 13 => ![850192918227,87217435782,23149551401,554621258]
    | 15 => ![1812519431265,86496516762,17908994227,587081166]
    | 16 => ![3534133945493,124541641641,44543373395,332400310]
    | 17 => ![1812519431265,86496516762,17908994227,587081166]
    | 18 => ![1814453871372,120003925205,28719369502,292342302]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129562435631,17394533615,140361184,2767113,103142248,3829079,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 161159551, 161159551, 123777129, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 73658735, 63805705, 111155610, 111155610, 147760845, 175818840],[5745530, 5745530, 5745530, 5745530, 5745530, 5745530, 6850887, 6850887, 2385726, 2385726, 3163741, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5445344, 6318346, 3544425, 3544425, 2608908, 2166086]⟩,
⟨67524,119662691675,19634602993,129511539,3005428,95169554,4166189,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 176193111, 176193111, 135323523, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 111155610, 113644499, 147657552, 175818840],[6138183, 6138183, 6138183, 6138183, 6138183, 6138183, 7090910, 7090910, 2161564, 2161564, 2877766, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 3544425, 3457866, 2610628, 2166086]⟩,
⟨67524,128067580852,17732782897,129511539,3005428,95169554,4166189,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 163429608, 163429608, 125520627, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 74696277, 62949534, 111155610, 111531431, 147657552, 175818840],[6138183, 6138183, 6138183, 6138183, 6138183, 6138183, 7090910, 7090910, 2347914, 2347914, 3114914, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5362731, 6406264, 3544425, 3531355, 2610628, 2166086]⟩,
⟨52162,88491805970,17394590174,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 161159551, 161159551, 123777129, 78730321, 78730321, 78730321, 148226932, 78730321, 78730321, 78730321, 148226932, 73658735, 68808279, 111155610, 111155610, 148364383, 175818840],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5719223, 5719223, 2385726, 2385726, 3163741, 5082932, 5082932, 5082932, 2601144, 5082932, 5082932, 5082932, 2601144, 5445344, 5843290, 3544425, 3544425, 2598855, 2166086]⟩,
⟨53724,86555240753,18439468861,0,0,0,0,[103465690, 103465690, 103465690, 103465690, 103465690, 103465690, 73906554, 73906554, 168171972, 168171972, 129162958, 82156061, 82156061, 82156061, 154676629, 82156061, 82156061, 82156061, 154676629, 76863799, 70447202, 112316555, 112316555, 148562111, 176437680],[3815403, 3815403, 3815403, 3815403, 3815403, 3815403, 5425612, 5425612, 2268921, 2268921, 3013085, 4862901, 4862901, 4862901, 2493712, 4862901, 4862901, 4862901, 2493712, 5212078, 5701059, 3504049, 3504049, 2595561, 2158610]⟩,
⟨51492,88491805970,17394593144,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 161159551, 161159551, 123777129, 78730321, 78730321, 78730321, 148226932, 78730321, 78730321, 78730321, 148226932, 73658735, 68480982, 111155610, 111155610, 148324896, 175818840],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5782063, 5782063, 2385726, 2385726, 3163741, 5082932, 5082932, 5082932, 2601144, 5082932, 5082932, 5082932, 2601144, 5445344, 5873005, 3544425, 3544425, 2599512, 2166086]⟩,
⟨54930,86381226259,18519093091,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 168706326, 168706326, 129573364, 82417106, 82417106, 82417106, 155168102, 82417106, 82417106, 82417106, 155168102, 77108029, 70276544, 112405021, 112405021, 148541522, 176423594],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5456185, 5456185, 2260020, 2260020, 3004070, 4847372, 4847372, 4847372, 2485525, 4847372, 4847372, 4847372, 2485525, 5195179, 5714647, 3500973, 3500973, 2595904, 2158780]⟩,
⟨51440,88783012926,17394585796,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 161159551, 161159551, 123777129, 78730321, 78730321, 78730321, 148226932, 78730321, 78730321, 78730321, 148226932, 73658735, 67883344, 111155610, 111155610, 148252794, 175818840],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5904143, 5904143, 2385726, 2385726, 3163741, 5082932, 5082932, 5082932, 2601144, 5082932, 5082932, 5082932, 2601144, 5445344, 5927265, 3544425, 3544425, 2600713, 2166086]⟩,
⟨59598,87202569494,23144750557,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 199750313, 199750313, 153416426, 86755313, 86755313, 86755313, 159648657, 86755313, 86755313, 86755313, 159648657, 86755313, 70956709, 114422486, 117519154, 148623581, 176479734],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5337373, 5337373, 1876973, 1876973, 2514703, 4589296, 4589296, 4589296, 2410893, 4589296, 4589296, 4589296, 2410893, 4589296, 5660490, 3430809, 3339000, 2594537, 2158102]⟩,
⟨49350,86481766907,17905091736,0,0,0,0,[103101968, 103101968, 103101968, 103101968, 103101968, 103101968, 110527979, 110527979, 164585550, 164585550, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 111722803, 111722803, 151487865, 176386033],[3830782, 3830782, 3830782, 3830782, 3830782, 3830782, 3566253, 3566253, 2328659, 2328659, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4186125, 3524699, 3524699, 2546827, 2159234]⟩,
⟨29424,124520747217,44535255052,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 167713048, 167713048, 167713048, 202924353, 167713048, 167713048, 167713048, 170456466, 156909447, 137171610, 141310868, 141310868, 156612105, 181944958],[1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 2276565, 2276565, 2276565, 1838628, 2276565, 2276565, 2276565, 2230868, 2456520, 2837173, 2746253, 2746253, 2461473, 2092077]⟩,
⟨50208,86481766907,17905084414,0,0,0,0,[103101968, 103101968, 103101968, 103101968, 103101968, 103101968, 110527979, 110527979, 164585550, 164585550, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 111722803, 111722803, 151487865, 176386033],[3830782, 3830782, 3830782, 3830782, 3830782, 3830782, 3566253, 3566253, 2328659, 2328659, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4186125, 3524699, 3524699, 2546827, 2159234]⟩,
⟨47855,119983763656,28713723275,0,0,0,0,[192710331, 192710331, 192710331, 192710331, 192710331, 192710331, 128576992, 128576992, 170456466, 202924353, 182121308, 115841044, 115841044, 115841044, 202924353, 115841044, 115841044, 115841044, 202924353, 108378891, 94745774, 123732022, 123732022, 151493622, 178443228],[1962022, 1962022, 1962022, 1962022, 1962022, 1962022, 3029318, 3029318, 2230868, 1838628, 2089947, 3385996, 3385996, 3385996, 1838628, 3385996, 3385996, 3385996, 1838628, 3640994, 4184107, 3165005, 3165005, 2546731, 2134381]⟩,
⟨66114,100396741317,26630607196,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 202924353, 202924353, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 75340650, 116211106, 121417638, 149152483, 176841574],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4698683, 4698683, 1838628, 1838628, 2246595, 4316603, 4316603, 4316603, 2246595, 4316603, 4316603, 4316603, 2246595, 4316603, 5317465, 3375633, 3229820, 2585727, 2153730]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_2_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_2_0 lg mn ≤ 111154468134059672 := by decide +kernel
theorem cert : Cert pk1_2_2_2_0 ![5000000000000,1490000000000,0,0] 111154468134059672 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_2_0 111154468134059672 ≤ 113572463324426226 := by decide +kernel
end pk1_2_2_2_0_v

namespace pk1_30_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,25084952060,0,293818893],
![0,0,0,0],
![546998270584,80766267688,4491405118,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,940011379],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,254677824],
![0,0,0,0],
![204768357123,446574466899,64306958796,1743950560],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,993188749775,67595719652,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416707162,108306396042,31514293277,378136459]
  | some i => match i.val with
    | 1 => ![448961423511,133111450256,16600279478,402054099]
    | 3 => ![414257554518,122948097441,18899996798,437450760]
    | 4 => ![414257554518,133111450256,16600279478,437450760]
    | 5 => ![1065815813027,96834485791,16819776781,567877346]
    | 7 => ![1158822202935,96841355076,16825629900,519071762]
    | 9 => ![1046388546821,94976839069,17793027709,578722631]
    | 10 => ![1158419076215,96834485791,16819776781,519275201]
    | 12 => ![1003619624609,96183991249,17359052468,604312031]
    | 13 => ![1179812605040,97218071984,21035877244,509264376]
    | 15 => ![2661658375705,96834485791,16819776781,519275201]
    | 16 => ![3090017647342,129375406118,47507837296,332400310]
    | 17 => ![3349487831028,96834485791,16819776781,519275201]
    | 18 => ![2769515322458,128671203531,43062085008,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133089171744,16596519958,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 89795764, 94869046, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2888333, 2888333, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 10403645, 4433788, 4178895, 2734334, 2239129]⟩,
⟨67524,122927460387,18895865857,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 97423796, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2962600, 2962600, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4455314, 4070873, 2736602, 2239129]⟩,
⟨67524,133089171744,16596519958,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 94869046, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2962600, 2962600, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4455314, 4178895, 2736602, 2239129]⟩,
⟨52162,96818066277,16816038277,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 93976317, 95112885, 142866985, 170204344],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3301447, 5747876, 5747876, 5747876, 3301447, 6158834, 8533290, 4222587, 4168585, 2712073, 2235068]⟩,
⟨53724,96824934454,16821886273,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 143039771, 143039771, 109860420, 69878406, 69878406, 69878406, 125270416, 69878406, 69878406, 69878406, 125270416, 65377037, 49891467, 95118233, 95119387, 143143811, 170210846],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2708278, 2708278, 3589469, 5746348, 5746348, 5746348, 3121921, 5746348, 5746348, 5746348, 3121921, 6156990, 8131341, 4168359, 4168310, 2705992, 2234959]⟩,
⟨51492,94960719580,17789134988,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 149531125, 149531125, 114846048, 73049593, 73049593, 73049593, 117521059, 73049593, 73049593, 73049593, 117521059, 68343944, 47117639, 93737791, 96194067, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2579420, 2579420, 3416078, 5493846, 5493846, 5493846, 3338946, 5493846, 5493846, 5493846, 3338946, 5885447, 8624091, 4234637, 4122869, 2713343, 2228108]⟩,
⟨54930,96818066277,16816036813,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 125242631, 69859219, 69859219, 69859219, 125242631, 65359085, 49881522, 95112885, 95112885, 143142611, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3122699, 5747876, 5747876, 5747876, 3122699, 6158834, 8133063, 4168585, 4168585, 2706019, 2235068]⟩,
⟨51440,96167676796,17355222489,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 146619098, 146619098, 112609491, 71626996, 71626996, 71626996, 114573263, 71626996, 71626996, 71626996, 114573263, 67012987, 46062496, 93212681, 95711965, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2629657, 2629657, 3493862, 5607119, 5607119, 5607119, 3425565, 5607119, 5607119, 5607119, 3425565, 6006284, 8823987, 4261166, 4143254, 2716139, 2229160]⟩,
⟨59598,97201590519,21031417773,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 171291032, 171291032, 126717152, 83598281, 83598281, 83598281, 126717152, 83598281, 83598281, 83598281, 126717152, 78289423, 50409317, 95375949, 99796540, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2220786, 2220786, 3081404, 4777105, 4777105, 4777105, 3081404, 4777105, 4777105, 4777105, 3081404, 5113438, 8045950, 4157462, 3970546, 2704620, 2224825]⟩,
⟨49350,96818066277,16816050208,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 86967597, 95112885, 95112885, 147616876, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 4576667, 4168585, 4168585, 2611306, 2235068]⟩,
⟨29424,129353731005,47499240171,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476141, 97535551, 118829110, 129204174, 148891851, 174846331],[1838628, 2230868, 1838628, 1838628, 2230868, 2230868, 1838628, 2230868, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2413767, 4066147, 3302314, 3012179, 2590069, 2177835]⟩,
⟨50208,96818066277,16816042885,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 103936881, 95112885, 95112885, 149664142, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 3795480, 4168585, 4168585, 2577205, 2235068]⟩,
⟨47855,128649642152,43054122327,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 198584240, 198584240, 170456466, 170456466, 170456466, 155883030, 155883030, 155883030, 170456466, 155883030, 155883030, 155883030, 202924353, 145841485, 89628511, 114894039, 124265399, 147937903, 174193702],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1891060, 1891060, 2230868, 2230868, 2230868, 2473617, 2473617, 2473617, 2230868, 2473617, 2473617, 2473617, 1838628, 2646737, 4442238, 3414409, 3150067, 2605958, 2185719]⟩,
⟨75098,108288123730,31508041780,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 170456466, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 59799114, 100048939, 111436986, 144339123, 171731653],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3402587, 3402587, 1838628, 2230868, 2522475, 3923694, 3923694, 3923694, 2522475, 3923694, 3923694, 3923694, 2522475, 3923694, 6754533, 3959874, 3534639, 2679737, 2215463]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_0_0 lg mn ≤ 114114238198950045 := by decide +kernel
theorem cert : Cert pk1_30_10_0_0 ![5000000000000,1490000000000,0,0] 114114238198950045 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_0_0 114114238198950045 ≤ 116632785012807809 := by decide +kernel
end pk1_30_10_0_0_v

namespace pk1_30_10_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![255671003310,31177363658,0,299704436],
![0,0,0,0],
![221516388539,54459347292,2540231219,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1070715698],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11140180280,0,280917370],
![0,0,0,0],
![496008995722,468070869371,64278705430,1663261477],
![5711847655341,0,0,0],
![40451597813796,0,0,0],
![0,992044149661,70137749835,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890536154,93738854280,27955317457,452921212]
  | some i => match i.val with
    | 1 => ![448961411439,135597812878,16037676485,402054099]
    | 3 => ![414257559585,125249772034,18379184254,437450647]
    | 4 => ![414257559585,134976179172,16178336725,437450647]
    | 5 => ![763108762300,94149569641,16037676485,662852516]
    | 7 => ![822433812930,94306540050,16754767076,574080752]
    | 9 => ![749842152464,94149569641,16037676485,662852516]
    | 10 => ![822623053399,91203704412,17438100319,573931944]
    | 12 => ![725617692875,95314268354,16037676485,664180282]
    | 13 => ![850192850270,91052951727,22338916829,554621258]
    | 15 => ![2473851804751,90035632215,17459489958,501728664]
    | 16 => ![3239759751914,138359715683,49459006328,273956488]
    | 17 => ![2044777321219,90035632215,17459489958,501728664]
    | 18 => ![1635900219789,124709271767,35473922806,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135575132801,16034007829,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 53637224, 53637224, 124659915, 124659915, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 88493447, 92045111, 141853527, 169960505],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7552461, 7552461, 3139018, 3139018, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 4499581, 4320152, 2734334, 2239129]⟩,
⟨67524,125228763242,18375137428,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88067359, 94646286, 141750234, 169960505],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7914198, 7914198, 3259327, 3259327, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4521107, 4188740, 2736602, 2239129]⟩,
⟨67524,134953599493,16174645352,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88067359, 92201370, 141750234, 169960505],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7914198, 7914198, 3259327, 3259327, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4521107, 4312257, 2736602, 2239129]⟩,
⟨52162,94133583761,16034064296,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70218104, 70218104, 124659915, 124659915, 85485842, 60899404, 60899404, 60899404, 85485842, 60899404, 60899404, 60899404, 85485842, 56976434, 42835987, 91447104, 92045111, 142569559, 169960505],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5719300, 5719300, 3139018, 3139018, 4664816, 6627650, 6627650, 6627650, 4664816, 6627650, 6627650, 6627650, 4664816, 7098731, 9505535, 4350363, 4320152, 2718606, 2239129]⟩,
⟨53724,94290528818,16751034893,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74307007, 74307007, 129471679, 129471679, 89574744, 63250069, 63250069, 63250069, 89574744, 63250069, 63250069, 63250069, 89574744, 59175676, 44299582, 92175487, 92841725, 142746135, 170641835],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5393726, 5393726, 3006303, 3006303, 4444954, 6375403, 6375403, 6375403, 4444954, 6375403, 6375403, 6375403, 4444954, 6826426, 9183881, 4313565, 4279907, 2714727, 2228629]⟩,
⟨51492,94133583761,16034067266,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69303721, 69245878, 124659915, 124659915, 84571458, 60899404, 60899404, 60899404, 84571458, 60899404, 60899404, 60899404, 84571458, 56976434, 42508690, 91284220, 92045111, 142530072, 169960505],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5798309, 5803561, 3139018, 3139018, 4719211, 6627650, 6627650, 6627650, 4719211, 6627650, 6627650, 6627650, 4719211, 7098731, 9578924, 4358592, 4320152, 2719473, 2239129]⟩,
⟨54930,91188194312,17434260487,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74320055, 74320055, 134056927, 134056927, 89587792, 65490075, 65490075, 65490075, 89587792, 65490075, 65490075, 65490075, 89587792, 61271387, 44304252, 92177811, 93600838, 142746698, 170642220],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5392687, 5392687, 2905588, 2905588, 4444295, 6145383, 6145383, 6145383, 4444295, 6145383, 6145383, 6145383, 4444295, 6584754, 9182917, 4313448, 4241556, 2714715, 2228624]⟩,
⟨51440,95298094367,16034059918,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67634077, 67634077, 124659915, 124659915, 82901814, 60899404, 60899404, 60899404, 82901814, 60899404, 60899404, 60899404, 82901814, 56976434, 41911053, 90986795, 92045111, 142457970, 169960505],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5949895, 5949895, 3139018, 3139018, 4818537, 6627650, 6627650, 6627650, 4818537, 6627650, 6627650, 6627650, 4818537, 7098731, 9718129, 4373618, 4320152, 2721057, 2239129]⟩,
⟨59598,91037465974,22334246908,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76220260, 76220260, 165559493, 165559493, 91487998, 78277981, 78277981, 78277981, 91487998, 78277981, 78277981, 78277981, 91487998, 74860384, 44984417, 92516307, 99045143, 142828757, 170698360],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5256604, 5256604, 2312437, 2312437, 4348297, 5114230, 5114230, 5114230, 4348297, 5114230, 5114230, 5114230, 4348297, 5350695, 9042481, 4296347, 4002317, 2712912, 2227946]⟩,
⟨49350,90020310767,17455660066,0,0,0,0,[116508715, 116508715, 116508715, 116508715, 116508715, 116508715, 107753815, 107753815, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 85041341, 93624600, 93624600, 147661441, 171539994],[3367298, 3367298, 3367298, 3367298, 3367298, 3367298, 3662733, 3662733, 2902435, 2902435, 3832073, 6138183, 6138183, 6138183, 3173428, 6138183, 6138183, 6138183, 3173428, 6577190, 4691259, 4240356, 4240356, 2610563, 2217778]⟩,
⟨29424,138336589538,49450094074,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 121854989, 129172782, 149941101, 175564159],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3795480, 3217572, 3012869, 2572591, 2169163]⟩,
⟨50208,90020310767,17455652744,0,0,0,0,[116508715, 116508715, 116508715, 116508715, 116508715, 116508715, 107753815, 107753815, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 74455742, 93624600, 93624600, 146384337, 171539994],[3367298, 3367298, 3367298, 3367298, 3367298, 3367298, 3662733, 3662733, 2902435, 2902435, 3832073, 6138183, 6138183, 6138183, 3173428, 6138183, 6138183, 6138183, 3173428, 6577190, 5381883, 4240356, 4240356, 2634813, 2217778]⟩,
⟨47855,124688350269,35467185669,0,0,0,0,[202924353, 202924353, 203277204, 203277204, 203277204, 202924353, 130374146, 130374146, 202924353, 170456466, 145641883, 124612549, 124612549, 124612549, 145641883, 124612549, 124612549, 124612549, 145641883, 116585358, 64368424, 102163083, 113636788, 145167349, 172298271],[1838628, 1838628, 1835721, 1835721, 1835721, 1838628, 2986481, 2986481, 1838628, 2230868, 2651122, 3140345, 3140345, 3140345, 2651122, 3140345, 3140345, 3140345, 2651122, 3365151, 6260562, 3870481, 3458134, 2661545, 2208617]⟩,
⟨66114,93722934734,27949687928,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88467855, 88467855, 187723117, 187723117, 103735592, 88757137, 88757137, 88757137, 103735592, 88757137, 88757137, 88757137, 103735592, 84882023, 49368359, 94698049, 105284388, 143357659, 171060200],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4500874, 4500874, 2022272, 2022272, 3803991, 4486260, 4486260, 4486260, 3803991, 4486260, 4486260, 4486260, 3803991, 4700736, 8221922, 4186125, 3748616, 2701295, 2223574]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_10_0 lg mn ≤ 104136884429293354 := by decide +kernel
theorem cert : Cert pk1_30_10_10_0 ![5000000000000,1490000000000,0,0] 104136884429293354 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_10_0 104136884429293354 ≤ 106554879619659908 := by decide +kernel
end pk1_30_10_10_0_v

namespace pk1_30_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![76092701661,0,0,545598704],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![253157123422,33346937032,0,301919859],
![0,0,0,0],
![605808227429,81291254875,3672937275,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,912955700],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,259078359],
![0,0,0,0],
![204768357123,444597403910,63202519125,1792260300],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,992352818099,69654319721,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890508430,93738854280,27955317514,452921672]
  | some i => match i.val with
    | 1 => ![448961423511,133711128793,16464586670,402054099]
    | 3 => ![414257554518,123503231612,18774383890,437450724]
    | 4 => ![414257554518,132429772960,16754526089,437450724]
    | 5 => ![763108880244,92063433028,16464586680,654325588]
    | 7 => ![825324778410,91953810887,17268312867,571808922]
    | 9 => ![749842251290,92063433028,16464586680,654325588]
    | 10 => ![822623267988,89131404550,17905765480,573931944]
    | 12 => ![725617605826,93269934918,16464586680,664513123]
    | 13 => ![850192824117,88980648619,22776920660,554621258]
    | 15 => ![2491227486938,88047212338,17638244412,538230174]
    | 16 => ![2889752218842,124541641641,48326305359,332400310]
    | 17 => ![2065395822625,88047212338,17638244412,538230174]
    | 18 => ![1750726081510,114617790130,32526643046,314165611]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133688753429,16460849066,140361184,2767113,103142248,3829079,[65488165, 65488165, 65488165, 65488165, 65488165, 65488165, 53637224, 53637224, 135125127, 135125127, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 61759600, 39196622, 89795764, 92582152, 141853527, 169960505],[6145579, 6145579, 6145579, 6145579, 6145579, 6145579, 7552461, 7552461, 2882124, 2882124, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 6408043, 6408043, 4156792, 6528455, 10403645, 4433788, 4293020, 2734334, 2239129]⟩,
⟨67524,123482504899,18770273236,129511539,3005428,95169554,4166189,[61159676, 61159676, 61159676, 61159676, 61159676, 61159676, 51245306, 51245306, 150624139, 150624139, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 95148100, 141750234, 169960505],[6597636, 6597636, 6597636, 6597636, 6597636, 6597636, 7914198, 7914198, 2561214, 2561214, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4455314, 4167096, 2736602, 2239129]⟩,
⟨67524,132407604544,16750741657,129511539,3005428,95169554,4166189,[61159676, 61159676, 61159676, 61159676, 61159676, 61159676, 51245306, 51245306, 137070655, 137070655, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 92904245, 141750234, 169960505],[6597636, 6597636, 6597636, 6597636, 6597636, 6597636, 7914198, 7914198, 2839390, 2839390, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4455314, 4276748, 2736602, 2239129]⟩,
⟨52162,92047784075,16460905542,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70044838, 70044838, 135125127, 135125127, 103781636, 66011901, 66011901, 66011901, 111799405, 66011901, 66011901, 66011901, 111799405, 61759600, 45069613, 92582152, 92582152, 142562077, 169960505],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5733096, 5733096, 2882124, 2882124, 3802044, 6097172, 6097172, 6097172, 3522035, 6097172, 6097172, 6097172, 3522035, 6528455, 9024891, 4293020, 4293020, 2718770, 2239129]⟩,
⟨53724,91938179639,17264497743,0,0,0,0,[102939879, 102939879, 102939879, 102939879, 102939879, 102939879, 74333001, 74333001, 140518225, 140518225, 107923758, 68646562, 68646562, 68646562, 116087568, 68646562, 68646562, 68646562, 116087568, 64224544, 46604531, 93475009, 93475009, 142747257, 170642603],[3837636, 3837636, 3837636, 3837636, 3837636, 3837636, 5391656, 5391656, 2763664, 2763664, 3656823, 5857973, 5857973, 5857973, 3379092, 5857973, 5857973, 5857973, 3379092, 6275336, 8721299, 4247913, 4247913, 2714703, 2228619]⟩,
⟨51492,92047784075,16460908512,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69130455, 69130455, 135125127, 135125127, 103781636, 66011901, 66011901, 66011901, 110885022, 66011901, 66011901, 66011901, 110885022, 61759600, 44742316, 92555671, 92582152, 142522590, 169960505],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5814040, 5814040, 2882124, 2882124, 3802044, 6097172, 6097172, 6097172, 3553836, 6097172, 6097172, 6097172, 3553836, 6528455, 9092469, 4294358, 4293020, 2719638, 2239129]⟩,
⟨54930,89116229141,17901850117,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74146789, 74146789, 144795607, 144795607, 111208963, 70736168, 70736168, 70736168, 115901356, 70736168, 70736168, 70736168, 115901356, 66179544, 46537878, 93449263, 94183154, 142739216, 170637102],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5406483, 5406483, 2669710, 2669710, 3542570, 5678050, 5678050, 5678050, 3384307, 5678050, 5678050, 5678050, 3384307, 6081952, 8733926, 4249214, 4212138, 2714879, 2228686]⟩,
⟨51440,93254091106,16460901164,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67460811, 67460811, 135125127, 135125127, 103781636, 66011901, 66011901, 66011901, 109215378, 66011901, 66011901, 66011901, 109215378, 61759600, 44144678, 92258247, 92582152, 142450487, 169960505],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5965626, 5965626, 2882124, 2882124, 3802044, 6097172, 6097172, 6097172, 3611903, 6097172, 6097172, 6097172, 3611903, 6528455, 9215865, 4309384, 4293020, 2721221, 2239129]⟩,
⟨59598,88965497558,22772179998,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76046994, 76046994, 177481638, 177481638, 117801561, 77716456, 77716456, 77716456, 117801561, 77716456, 77716456, 77716456, 117801561, 77716456, 47218043, 93787758, 99594508, 142821275, 170693241],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5268593, 5268593, 2145998, 2145998, 3331091, 5153082, 5153082, 5153082, 3331091, 5153082, 5153082, 5153082, 3331091, 5153082, 8605069, 4232113, 3979088, 2713077, 2228008]⟩,
⟨49350,88032212035,17634385650,0,0,0,0,[109204806, 109204806, 109204806, 109204806, 109204806, 109204806, 108857027, 108857027, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 87703635, 93885965, 93885965, 147705676, 171264318],[3612271, 3612271, 3612271, 3612271, 3612271, 3612271, 3624366, 3624366, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 4539483, 4227152, 4227152, 2609827, 2221108]⟩,
⟨29424,124520747217,48317576044,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 97535551, 118829110, 127977255, 148891851, 174846331],[1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 4066147, 3302314, 3046114, 2590069, 2177835]⟩,
⟨50208,88032212035,17634378328,0,0,0,0,[109204806, 109204806, 109204806, 109204806, 109204806, 109204806, 108857027, 108857027, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 77198042, 93885965, 93885965, 146438224, 171264318],[3612271, 3612271, 3612271, 3612271, 3612271, 3612271, 3624366, 3624366, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 5188951, 4227152, 4227152, 2633630, 2221108]⟩,
⟨47855,114598498482,32520381917,0,0,0,0,[180586600, 180586600, 180586600, 180586600, 180586600, 180586600, 138115118, 138115118, 202924353, 202924353, 179869685, 118664255, 118664255, 118664255, 170456466, 118664255, 118664255, 118664255, 179869685, 111020238, 69434896, 104844348, 110425450, 145501636, 172526968],[2108487, 2108487, 2108487, 2108487, 2108487, 2108487, 2816449, 2816449, 1838628, 1838628, 2117148, 3306931, 3306931, 3306931, 2230868, 3306931, 3306931, 3306931, 2117148, 3549133, 5786400, 3763920, 3569819, 2654202, 2205854]⟩,
⟨66114,93722934734,27949687985,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88294589, 88294589, 170456466, 202924353, 130049156, 85796482, 85796482, 85796482, 130049156, 85796482, 85796482, 85796482, 130049156, 85796482, 51601984, 95969500, 105347176, 143350177, 171055081],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4509628, 4509628, 2230868, 1838628, 2993619, 4646336, 4646336, 4646336, 2993619, 4646336, 4646336, 4646336, 2993619, 4646336, 7857986, 4132365, 3746432, 2701459, 2223636]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_2_0 lg mn ≤ 105384858160923350 := by decide +kernel
theorem cert : Cert pk1_30_10_2_0 ![5000000000000,1490000000000,0,0] 105384858160923350 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_2_0 105384858160923350 ≤ 107802853351289904 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,25084952060,0,293818893],
![0,0,0,0],
![162706431695,55806802163,2214318466,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1158193489],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11606573314,0,284211943],
![0,0,0,0],
![496008995722,467653867123,66208778710,1512113873],
![5783931694258,0,0,0],
![40379513774878,0,0,0],
![0,992851874719,67970986390,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416714028,108306396042,31514293277,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,133111450256,16600279363,402054099]
    | 3 => ![414257559585,122948097441,18899996798,437450760]
    | 4 => ![414257559585,133111450256,16600279363,437450760]
    | 5 => ![1065815782767,96834485791,16819776666,570970751]
    | 7 => ![1158822202278,96841355076,16825629923,519071273]
    | 9 => ![1046388546821,94976839069,17793027688,581816037]
    | 10 => ![1158419082263,96834485791,16819776666,519274987]
    | 12 => ![1003619624609,96183991249,17359052353,605691327]
    | 13 => ![1179812613325,97218071984,21035877181,509263887]
    | 15 => ![2754709575996,96834485791,16819776666,519274987]
    | 16 => ![3442539051152,143104672409,49784918855,332400310]
    | 17 => ![3068054252886,96834485791,16819776666,519274987]
    | 18 => ![2727857599714,128096669816,44131328478,276435878]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133089171744,16596519843,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 89378482, 94452163, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 4071810, 4071810, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 4454870, 4198547, 2734334, 2239129]⟩,
⟨67524,122927460387,18895865857,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88952394, 97006913, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4476396, 4088500, 2736602, 2239129]⟩,
⟨67524,133089171744,16596519843,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88952394, 94452163, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4476396, 4198547, 2736602, 2239129]⟩,
⟨52162,96818066277,16816038162,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 93559035, 94696002, 142866985, 170204344],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 3053291, 3053291, 4303575, 6463227, 6463227, 6463227, 4303575, 6463227, 6463227, 6463227, 4303575, 6918699, 8977057, 4243668, 4186229, 2712073, 2235068]⟩,
⟨53724,96824934454,16821886296,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 94700951, 94702504, 143143811, 170210846],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 3052192, 3052192, 4041219, 6461256, 6461256, 6461256, 4013377, 6461256, 6461256, 6461256, 4013377, 6916629, 8533499, 4186003, 4185937, 2705992, 2234959]⟩,
⟨51492,94960719580,17789134967,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65585187, 65585187, 65585187, 91034230, 65585187, 65585187, 65585187, 91034230, 61360372, 44821994, 93320509, 95777184, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 3026356, 3026356, 4371221, 6135913, 6135913, 6135913, 4371221, 6135913, 6135913, 6135913, 4371221, 6574493, 9076017, 4255719, 4140496, 2713343, 2228108]⟩,
⟨54930,96818066277,16816036698,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 94696002, 94696002, 143142611, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 4014551, 6463227, 6463227, 6463227, 4014551, 6918699, 8535383, 4186229, 4186229, 2706019, 2235068]⟩,
⟨51440,96167676796,17355222374,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 92795400, 95295082, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 3143053, 3143053, 4520144, 6281698, 6281698, 6281698, 4520144, 6281698, 6281698, 6281698, 4520144, 6727975, 9296809, 4282247, 4160881, 2716139, 2229160]⟩,
⟨59598,97201590519,21031417710,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 94958668, 99379657, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2738100, 2738100, 3952204, 5256938, 5256938, 5256938, 3952204, 5256938, 5256938, 5256938, 3952204, 5632690, 8439182, 4175106, 3988173, 2704620, 2224825]⟩,
⟨49350,96818066277,16816050093,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 86967597, 94696002, 94696002, 147893835, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 4576667, 4186229, 4186229, 2606692, 2235068]⟩,
⟨29424,143080779919,49775953963,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 122740024, 131316895, 149941101, 175564159],[2230868, 1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3795480, 3192786, 2965773, 2572591, 2169163]⟩,
⟨50208,96818066277,16816042770,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 94698049, 94696002, 94696002, 148826479, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 4186125, 4186229, 4186229, 2591157, 2235068]⟩,
⟨47855,128075201229,44123193105,0,0,0,0,[201546986, 201546986, 201546986, 201546986, 201546986, 201546986, 170456466, 170456466, 202924353, 202924353, 170456466, 151923667, 151923667, 151923667, 170456466, 151923667, 151923667, 151923667, 202924353, 142137171, 86305138, 113965291, 125036336, 147813912, 174108876],[1855268, 1855268, 1855268, 1855268, 1855268, 1855268, 2230868, 2230868, 1838628, 1838628, 2230868, 2539568, 2539568, 2539568, 2230868, 2539568, 2539568, 2539568, 1838628, 2728103, 4616076, 3446709, 3128476, 2608024, 2186744]⟩,
⟨75098,108288123730,31508041780,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 178763593, 178763593, 126462980, 108202901, 108202901, 108202901, 126462980, 108202901, 108202901, 108202901, 126462980, 103442051, 57503469, 99631658, 111020103, 144339123, 171731653],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3402587, 3402587, 2130511, 2130511, 3088522, 3647115, 3647115, 3647115, 3088522, 3647115, 3647115, 3647115, 3088522, 3816403, 7030913, 3977517, 3549138, 2679737, 2215463]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_8_0 lg mn ≤ 112864277589807821 := by decide +kernel
theorem cert : Cert pk1_30_10_8_0 ![5000000000000,1490000000000,0,0] 112864277589807821 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_8_0 112864277589807821 ≤ 115382824403665585 := by decide +kernel
end pk1_30_10_8_0_v

namespace pk1_30_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,89005990],
![0,0,0,0],
![0,72420118998,608636975,225923447],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1198744734],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11871385717,0,289247663],
![0,0,0,0],
![557474386963,468580786073,66404398376,1487090443],
![5666291615340,0,0,0],
![40497153853796,0,0,0],
![0,991819257411,67864908479,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2147215386563,121154782840,34920599299,325972406]
  | some i => match i.val with
    | 1 => ![448961411439,126411035005,18116418908,402054383]
    | 3 => ![414257555508,116745391773,20303517055,437450629]
    | 4 => ![414257555508,126411035005,18116418908,437450835]
    | 5 => ![1379896525519,105718009982,18231681146,538509044]
    | 7 => ![1510636588171,105741497675,18246188759,477003128]
    | 9 => ![1353830289897,103710500866,20651633532,553060342]
    | 10 => ![1509435478983,105722456682,18231681146,477507915]
    | 12 => ![1289366741649,103124943836,20342252579,589046561]
    | 13 => ![1519722013252,105885553567,19203985091,473930438]
    | 15 => ![3655481723539,105718009982,18231681146,477507915]
    | 16 => ![3655481754302,153468944784,52041231690,332400310]
    | 17 => ![2967652268216,105718009982,18231681146,477507915]
    | 18 => ![3092875119801,143980741885,48529313193,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,126389838660,18112414520,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 99795937, 99795937, 76044245, 76044245, 96502299, 55331001, 55331001, 55331001, 99795937, 55331001, 55331001, 55331001, 99795937, 52915264, 36900977, 87934118, 94570004, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 3970571, 3970571, 5268783, 5268783, 4109836, 7310634, 7310634, 7310634, 3970571, 7310634, 7310634, 7310634, 3970571, 7655538, 11065507, 4527839, 4192594, 2734334, 2239129]⟩,
⟨67524,116725756501,20299159435,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 96104749, 96104749, 73231569, 73231569, 96104749, 53284454, 53284454, 53284454, 96104749, 53284454, 53284454, 53284454, 96104749, 50958068, 36044806, 87508030, 96999646, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 4126646, 4126646, 5479357, 5479357, 4126646, 7602827, 7602827, 7602827, 4126646, 7602827, 7602827, 7602827, 4126646, 7959467, 11332644, 4549365, 4088807, 2736602, 2239129]⟩,
⟨67524,126389838660,18112414520,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 96104749, 96104749, 73231569, 73231569, 96104749, 52934134, 53284454, 53284454, 96104749, 53284454, 53284454, 53284454, 96104749, 50401825, 36044806, 87508030, 94570004, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 4126646, 4126646, 5479357, 5479357, 4126646, 7652844, 7602827, 7602827, 4126646, 7602827, 7602827, 7602827, 4126646, 8047131, 11332644, 4549365, 4192594, 2736602, 2239129]⟩,
⟨52162,105700155714,18227714609,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 112519542, 112519542, 111837808, 111837808, 97096318, 61759600, 61759600, 61759600, 116275838, 61759600, 61759600, 61759600, 116275838, 57781219, 47796436, 93356426, 94698049, 143168014, 170088549],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 3496990, 3496990, 3520699, 3520699, 4084719, 6528455, 6528455, 6528455, 3373820, 6528455, 6528455, 6528455, 3373820, 6995172, 8495493, 4253904, 4186125, 2705461, 2236996]⟩,
⟨53724,105723639613,18242215701,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 112609078, 112609078, 122434012, 122434012, 97171086, 61807157, 61807157, 61807157, 116365374, 61807157, 61807157, 61807157, 116365374, 57825712, 51021891, 94714165, 94714165, 143557151, 170104666],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3493876, 3493876, 3201356, 3201356, 4081558, 6523571, 6523571, 6523571, 3371312, 6523571, 6523571, 6523571, 3371312, 6989447, 7949408, 4185444, 4185444, 2696913, 2236728]⟩,
⟨51492,103692970825,20647279125,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 125087484, 125087484, 109725192, 109725192, 109567901, 69692345, 69692345, 69692345, 131210943, 69692345, 69692345, 69692345, 131210943, 65202958, 47153362, 93036389, 97386368, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 3127044, 3127044, 3594172, 3594172, 3599643, 5763026, 5763026, 5763026, 2968100, 5763026, 5763026, 5763026, 2968100, 6174866, 8617323, 4270072, 4072455, 2707165, 2225783]⟩,
⟨54930,105704601696,18227713145,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519542, 112519542, 122336664, 122336664, 97096318, 61759600, 61759600, 61759600, 116275838, 61759600, 61759600, 61759600, 116275838, 57781219, 50992258, 94698049, 94698049, 143553576, 170088549],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496990, 3496990, 3204082, 3204082, 4084719, 6528455, 6528455, 6528455, 3373820, 6528455, 6528455, 6528455, 3373820, 6995172, 7954079, 4186125, 4186125, 2696992, 2236996]⟩,
⟨51440,103107508368,20337940791,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 123317634, 123317634, 104500552, 104500552, 107973462, 68678177, 68678177, 68678177, 129301554, 68678177, 68678177, 68678177, 129301554, 64254120, 45562996, 92244917, 97042677, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 3176610, 3176610, 3775876, 3775876, 3655095, 5855102, 5855102, 5855102, 3010040, 5855102, 5855102, 5855102, 3010040, 6272299, 8923020, 4310057, 4086987, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821485,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 118520265, 118520265, 123170374, 123170374, 102107231, 64946869, 64946869, 64946869, 122276561, 64946869, 64946869, 64946869, 122276561, 60763173, 51246037, 95073178, 95778179, 143584193, 171168679],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3310963, 3310963, 3180734, 3180734, 3872843, 6201163, 6201163, 6201163, 3205766, 6201163, 6201163, 6201163, 3205766, 6643360, 7914083, 4170264, 4140454, 2696319, 2222264]⟩,
⟨49350,105700155714,18227726539,0,0,0,0,[122313122, 122313122, 122313122, 122313122, 122313122, 122313122, 112519542, 112519542, 126420691, 126420691, 97096318, 61759600, 61759600, 61759600, 116275838, 61759600, 61759600, 61759600, 116275838, 57781219, 103936881, 94698049, 94698049, 149941101, 170088549],[3204742, 3204742, 3204742, 3204742, 3204742, 3204742, 3496990, 3496990, 3089707, 3089707, 4084719, 6528455, 6528455, 6528455, 3373820, 6528455, 6528455, 6528455, 3373820, 6995172, 3795480, 4186125, 4186125, 2572591, 2236996]⟩,
⟨29424,153443378386,52031902388,0,0,0,0,[250671240, 202924353, 170456466, 202924353, 170456466, 250671240, 202924353, 202924353, 202924353, 202924353, 250671240, 172589273, 170456466, 172589273, 202924353, 172589273, 172589273, 172589273, 202924353, 161471557, 103936881, 121295660, 132256993, 149941101, 175564159],[1445339, 1838628, 2230868, 1838628, 2230868, 1445339, 1838628, 1838628, 1838628, 1838628, 1445339, 2205102, 2230868, 2205102, 1838628, 2205102, 2205102, 2205102, 1838628, 2380529, 3795480, 3233236, 2945123, 2572591, 2169163]⟩,
⟨50208,105700155714,18227719217,0,0,0,0,[122313122, 122313122, 122313122, 122313122, 122313122, 122313122, 112519542, 112519542, 126420691, 126420691, 97096318, 61759600, 61759600, 61759600, 116275838, 61759600, 61759600, 61759600, 116275838, 57781219, 86967597, 94698049, 94698049, 147893835, 170088549],[3204742, 3204742, 3204742, 3204742, 3204742, 3204742, 3496990, 3496990, 3089707, 3089707, 4084719, 6528455, 6528455, 6528455, 3373820, 6528455, 6528455, 6528455, 3373820, 6995172, 4576667, 4186125, 4186125, 2606692, 2236996]⟩,
⟨47855,143956707902,48520467514,0,0,0,0,[202924353, 202924353, 202924353, 229082267, 202924353, 202924353, 214802677, 202924353, 250671240, 202924353, 250671240, 161076999, 161076999, 161076999, 170456466, 161076999, 161076999, 161076999, 146945235, 150700871, 90056941, 114388075, 128355612, 148266550, 174418541],[1838628, 1838628, 1838628, 1623166, 1838628, 1838628, 1740787, 1838628, 1445339, 1838628, 1445339, 2387101, 2387101, 2387101, 2230868, 2387101, 2387101, 2387101, 2622493, 2559936, 4420594, 3432006, 3035518, 2600484, 2183003]⟩,
⟨83394,121134435419,34913754103,0,0,0,0,[174027438, 174027438, 174027438, 174027438, 174027438, 174027438, 167974376, 167974376, 174027438, 174027438, 170456466, 116466845, 116466845, 116466845, 202924353, 116466845, 116466845, 116466845, 170456466, 108964377, 66726784, 102777431, 113237726, 145451874, 172492924],[2187728, 2187728, 2187728, 2187728, 2187728, 2187728, 2272212, 2272212, 2187728, 2187728, 2230868, 3368470, 3368470, 3368470, 1838628, 3368470, 3368470, 3368470, 2230868, 3620632, 6032268, 3844505, 3472013, 2655295, 2206266]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_12_12_0 lg mn ≤ 121646847203955258 := by decide +kernel
theorem cert : Cert pk1_30_12_12_0 ![5000000000000,1490000000000,0,0] 121646847203955258 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_12_12_0 121646847203955258 ≤ 124258245338881930 := by decide +kernel
end pk1_30_12_12_0_v

namespace pk1_30_14_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116255992],
![0,0,0,0],
![132072214288,86363148169,507210904,230966752],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1314263449],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13134091944,0,314463643],
![0,0,0,0],
![638344864895,461527896239,67942486837,1272498826],
![5783695274424,0,0,0],
![40379750194713,0,0,0],
![0,992659534351,67929293239,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416705372,112871897819,30615967419,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,133044750209,16615372114,402054099]
    | 3 => ![414257579271,122886351902,18913968567,437450885]
    | 4 => ![414257579271,133044750209,16615372114,437450885]
    | 5 => ![1065815776994,96742652670,16727388822,570992615]
    | 7 => ![1158822225458,96841356652,16825630040,519071532]
    | 9 => ![1046388546821,94976681499,17793028043,605445135]
    | 10 => ![1158419071356,96834123262,16819776758,519296575]
    | 12 => ![1003619624609,94530210927,17359052152,669158539]
    | 13 => ![1179812604876,97218073207,21035877248,509264146]
    | 15 => ![2488662362782,96742652670,16727388822,522487689]
    | 16 => ![3897993691568,137633278464,51492026416,332400310]
    | 17 => ![3068054252886,96742652670,16727388822,522487689]
    | 18 => ![2654061313517,128671204009,44132544274,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133022482470,16611610156,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 83534094, 83534094, 88243716, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 89375579, 94498480, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 5192496, 5192496, 4780923, 4780923, 4512198, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 4455016, 4196207, 2734334, 2239129]⟩,
⟨67524,122865724819,18909835369,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 88949492, 97051985, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 5461516, 5461516, 4984499, 4984499, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4476542, 4086594, 2736602, 2239129]⟩,
⟨67524,133022482470,16611610156,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46215043, 36044806, 88949492, 94498480, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 5461516, 5461516, 4984499, 4984499, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8795087, 11332644, 4476542, 4196207, 2736602, 2239129]⟩,
⟨52162,96726247988,16723665239,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 100451517, 100451517, 115646145, 115646145, 88821012, 56495963, 56495963, 56495963, 106365904, 56495963, 56495963, 56495963, 106365904, 52856650, 45301282, 93556132, 94622919, 142866985, 170084944],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 3942851, 3942851, 3391455, 3391455, 4483033, 7160558, 7160558, 7160558, 3711003, 7160558, 7160558, 7160558, 3711003, 7663906, 8977057, 4243815, 4189921, 2712073, 2237056]⟩,
⟨53724,96824936029,16821886413,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 116305354, 116305354, 89327312, 56818003, 56818003, 56818003, 106972213, 56818003, 56818003, 56818003, 106972213, 53157945, 47595822, 94698049, 94732055, 143143811, 170194080],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 3921599, 3921599, 3372993, 3372993, 4457455, 7119118, 7119118, 7119118, 3689916, 7119118, 7119118, 7119118, 3689916, 7620889, 8533499, 4186125, 4184687, 2705992, 2235238]⟩,
⟨51492,94960562035,17789135322,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 114815244, 114815244, 94312940, 59989189, 59989189, 59989189, 112942657, 59989189, 59989189, 59989189, 112942657, 56124852, 44821994, 93317607, 95806735, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4454937, 4454937, 3417149, 3417149, 4205581, 6732614, 6732614, 6732614, 3482275, 6732614, 6732614, 6732614, 3482275, 7208312, 9076017, 4255865, 4139247, 2713343, 2228108]⟩,
⟨54930,96817703807,16816036790,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 116266078, 116266078, 89297146, 56798815, 56798815, 56798815, 106936089, 56798815, 56798815, 56798815, 106936089, 53139994, 47585877, 94693099, 94725552, 143142611, 170187578],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3923154, 3923154, 3374093, 3374093, 4458979, 7121587, 7121587, 7121587, 3691173, 7121587, 7121587, 7121587, 3691173, 7623452, 8535383, 4186375, 4184962, 2706019, 2235347]⟩,
⟨51440,94514163571,17355222173,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 110648344, 110648344, 92076383, 58566592, 58566592, 58566592, 110264310, 58566592, 58566592, 58566592, 110264310, 54793895, 43766851, 92792497, 95324632, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4848229, 4848229, 3562067, 3562067, 4318572, 6896664, 6896664, 6896664, 3575423, 6896664, 6896664, 6896664, 3575423, 7387319, 9296809, 4282394, 4159631, 2716139, 2229160]⟩,
⟨59598,97201591742,21031417777,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 127814516, 127814516, 111025445, 70619438, 70619438, 70619438, 132956398, 70619438, 70619438, 70619438, 132956398, 66070331, 48113672, 94955765, 99409208, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 3840599, 3840599, 3050672, 3050672, 3548952, 5687344, 5687344, 5687344, 2929761, 5687344, 5687344, 5687344, 2929761, 6091867, 8439182, 4175228, 3986923, 2704620, 2224825]⟩,
⟨49350,96726247988,16723677169,0,0,0,0,[112242699, 112242699, 112242699, 112242699, 112242699, 112242699, 100451517, 100451517, 115646145, 115646145, 88821012, 56495963, 56495963, 56495963, 106365904, 56495963, 56495963, 56495963, 106365904, 52856650, 80404006, 94622919, 94622919, 147101968, 170084944],[3506618, 3506618, 3506618, 3506618, 3506618, 3506618, 3942851, 3942851, 3391455, 3391455, 4483033, 7160558, 7160558, 7160558, 3711003, 7160558, 7160558, 7160558, 3711003, 7663906, 4967129, 4189921, 4189921, 2619883, 2237056]⟩,
⟨29424,137610269643,51482785814,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202487171, 202487171, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476139, 115173298, 128329113, 133242867, 151296723, 176491587],[2230868, 2230868, 1838628, 1838628, 1838628, 1838628, 1843909, 1843909, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2413767, 3404697, 3036260, 2923468, 2550011, 2157958]⟩,
⟨50208,96726247988,16723669847,0,0,0,0,[112242699, 112242699, 112242699, 112242699, 112242699, 112242699, 100451517, 100451517, 115646145, 115646145, 88821012, 56495963, 56495963, 56495963, 106365904, 56495963, 56495963, 56495963, 106365904, 52856650, 94698049, 94622919, 94622919, 148826479, 170084944],[3506618, 3506618, 3506618, 3506618, 3506618, 3506618, 3942851, 3942851, 3391455, 3391455, 4483033, 7160558, 7160558, 7160558, 3711003, 7160558, 7160558, 7160558, 3711003, 7663906, 4186125, 4189921, 4189921, 2591157, 2237056]⟩,
⟨47855,128649642630,44124408706,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 183837715, 183837715, 170456466, 170456466, 202924353, 146331655, 146331655, 146331655, 202924353, 146331655, 146331655, 146331655, 202924353, 136905381, 84484525, 113056330, 125067237, 147594264, 173958607],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2069211, 2069211, 2230868, 2230868, 1838628, 2635971, 2635971, 2635971, 1838628, 2635971, 2635971, 2635971, 1838628, 2843021, 4724383, 3478321, 3127611, 2611682, 2188559]⟩,
⟨75098,112852888145,30609861007,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 149043756, 149043756, 164896072, 164896072, 160397858, 99809100, 99809100, 99809100, 180017393, 99809100, 99809100, 99809100, 180017393, 95451460, 57503469, 99628755, 110051706, 144339123, 171731653],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 2587538, 2587538, 2323487, 2323487, 2398414, 3970015, 3970015, 3970015, 2115364, 3970015, 3970015, 3970015, 2115364, 4154269, 7030913, 3977640, 3582817, 2679737, 2215463]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_12_0 lg mn ≤ 112050484838293840 := by decide +kernel
theorem cert : Cert pk1_30_14_12_0 ![5000000000000,1490000000000,0,0] 112050484838293840 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_12_0 112050484838293840 ≤ 114569031652151604 := by decide +kernel
end pk1_30_14_12_0_v

namespace pk1_30_14_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116277511],
![0,0,0,0],
![474101533098,110565899814,3138737061,109613153],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1215833785],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8186564770,0,197644689],
![0,0,0,0],
![389366746376,441933453321,65659626853,1593089519],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,992998752798,67634206627,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416707242,116326709630,29936186278,378136459]
  | some i => match i.val with
    | 1 => ![448961423511,133281539268,16561792578,402054099]
    | 3 => ![414257555258,123105552172,18864368696,437450815]
    | 4 => ![414257555258,133281539268,16561792578,437450815]
    | 5 => ![1065815813027,96672835756,16686589873,567877346]
    | 7 => ![1158822199144,96841356652,16825630225,519071762]
    | 9 => ![1046388546821,94976681499,17793027709,605423616]
    | 10 => ![1158419071356,96834123262,16819776781,519275201]
    | 12 => ![1003619624609,94530210927,17359052468,669137020]
    | 13 => ![1179812604876,97218073207,21035877181,509264376]
    | 15 => ![2975003064177,96672835756,16686589873,524905784]
    | 16 => ![3274616139428,128671204009,48860505295,332400310]
    | 17 => ![2975003064177,96672835756,16686589873,524905784]
    | 18 => ![2715961765861,128671204009,41111297989,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133259233285,16558039274,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 116857380, 116857380, 101529546, 54538404, 54538404, 54538404, 121584765, 54538404, 54538404, 54538404, 121584765, 54538404, 39196622, 89795764, 94826291, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 5192496, 5192496, 3357533, 3357533, 3897269, 7423796, 7423796, 7423796, 3225140, 7423796, 7423796, 7423796, 3225140, 7423796, 10403645, 4433788, 4180703, 2734334, 2239129]⟩,
⟨67524,123084889687,18860243509,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 113476249, 113476249, 113396214, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 89369676, 97384217, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 5461516, 5461516, 3463717, 3463717, 3466501, 7649094, 7649094, 7649094, 3160797, 7649094, 7649094, 7649094, 3160797, 7649094, 10642971, 4455314, 4072546, 2736602, 2239129]⟩,
⟨67524,133259233285,16558039274,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 113476249, 113476249, 101529546, 52960399, 52960399, 52960399, 121584765, 52960399, 52960399, 52960399, 121584765, 52960399, 38340451, 89369676, 94826291, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 5461516, 5461516, 3463717, 3463717, 3897269, 7649094, 7649094, 7649094, 3225140, 7649094, 7649094, 7649094, 3225140, 7649094, 10642971, 4455314, 4180703, 2736602, 2239129]⟩,
⟨52162,96656442350,16682872880,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 100095376, 100095376, 133030231, 133030231, 102172707, 64988500, 64988500, 64988500, 122354971, 64988500, 64988500, 64988500, 122354971, 60802124, 47596927, 93976317, 94964928, 142866985, 170099142],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 3957910, 3957910, 2928139, 2928139, 3870074, 6196888, 6196888, 6196888, 3203570, 6196888, 6196888, 6196888, 3203570, 6638868, 8533290, 4222587, 4174841, 2712073, 2236820]⟩,
⟨53724,96824936029,16821886598,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 133963207, 133963207, 102889272, 65444282, 65444282, 65444282, 123213078, 65444282, 65444282, 65444282, 123213078, 61228546, 49891467, 95118233, 95119387, 143143811, 170253602],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 3921599, 3921599, 2907646, 2907646, 3839776, 6150085, 6150085, 6150085, 3179538, 6150085, 6150085, 6150085, 3179538, 6589695, 8131341, 4168359, 4168310, 2705992, 2234247]⟩,
⟨51492,94960562035,17789134988,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 140454562, 140454562, 107874900, 68615468, 68615468, 68615468, 129183522, 68615468, 68615468, 68615468, 129183522, 64195453, 47117639, 93737791, 96194067, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4454937, 4454937, 2765062, 2765062, 3658522, 5860796, 5860796, 5860796, 3012633, 5860796, 5860796, 5860796, 3012633, 6278324, 8624091, 4234637, 4122869, 2713343, 2228108]⟩,
⟨54930,96817703807,16816036813,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 133923931, 133923931, 102859106, 65425095, 65425095, 65425095, 123176954, 65425095, 65425095, 65425095, 123176954, 61210595, 49881522, 95112885, 95112885, 143142611, 170247099],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3923154, 3923154, 2908509, 2908509, 3841051, 6152055, 6152055, 6152055, 3180550, 6152055, 6152055, 6152055, 3180550, 6591765, 8133063, 4168585, 4168585, 2706019, 2234355]⟩,
⟨51440,94514163571,17355222489,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 137542534, 137542534, 105638342, 67192871, 67192871, 67192871, 126505176, 67192871, 67192871, 67192871, 126505176, 62864496, 46062496, 93212681, 95711965, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4848229, 4848229, 2829025, 2829025, 3736306, 5989952, 5989952, 5989952, 3087341, 5989952, 5989952, 5989952, 3087341, 6414996, 8823987, 4261166, 4143254, 2716139, 2229160]⟩,
⟨59598,97201591742,21031417710,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 161137802, 161137802, 124587405, 75204480, 75204480, 75204480, 149197263, 75204480, 75204480, 75204480, 149197263, 74140932, 50409317, 95375949, 99796540, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 3840599, 3840599, 2386088, 2386088, 3141049, 5326886, 5326886, 5326886, 2584981, 5326886, 5326886, 5326886, 2584981, 5406950, 8045950, 4157462, 3970546, 2704620, 2224825]⟩,
⟨49350,96656442350,16682884810,0,0,0,0,[111968932, 111968932, 111968932, 111968932, 111968932, 111968932, 100095376, 100095376, 133030231, 133030231, 102172707, 64988500, 64988500, 64988500, 122354971, 64988500, 64988500, 64988500, 122354971, 60802124, 94698049, 94964928, 94964928, 148549520, 170099142],[3516139, 3516139, 3516139, 3516139, 3516139, 3516139, 3957910, 3957910, 2928139, 2928139, 3870074, 6196888, 6196888, 6196888, 3203570, 6196888, 6196888, 6196888, 3203570, 6638868, 4186125, 4174841, 4174841, 2595771, 2236820]⟩,
⟨29424,128649642630,48851689703,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 183837715, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 102089736, 121095576, 130706849, 149441293, 175222223],[2230868, 1838628, 2230868, 1838628, 1838628, 2230868, 2230868, 2069211, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 2230868, 2413767, 3873583, 3238840, 2979173, 2580917, 2173293]⟩,
⟨50208,96656442350,16682877488,0,0,0,0,[111968932, 111968932, 111968932, 111968932, 111968932, 111968932, 100095376, 100095376, 133030231, 133030231, 102172707, 64988500, 64988500, 64988500, 122354971, 64988500, 64988500, 64988500, 122354971, 60802124, 94698049, 94964928, 94964928, 148549520, 170099142],[3516139, 3516139, 3516139, 3516139, 3516139, 3516139, 3957910, 3957910, 2928139, 2928139, 3870074, 6196888, 6196888, 6196888, 3203570, 6196888, 6196888, 6196888, 3203570, 6638868, 4186125, 4174841, 4174841, 2595771, 2236820]⟩,
⟨47855,128649642630,41103650374,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 183837715, 170456466, 202924353, 202924353, 202924353, 145054114, 145054114, 145054114, 202924353, 145054114, 145054114, 145054114, 202924353, 135710137, 88307302, 114236517, 122098274, 147778505, 174084653],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2069211, 2230868, 1838628, 1838628, 1838628, 2664032, 2664032, 2664032, 1838628, 2664032, 2664032, 2664032, 1838628, 2869274, 4508986, 3437277, 3210759, 2608614, 2187036]⟩,
⟨75098,116307141979,29930189656,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 156939764, 156939764, 198219358, 170456466, 170456466, 92510780, 92510780, 92510780, 202924353, 92510780, 92510780, 92510780, 170456466, 92510780, 59799114, 100048939, 109683871, 144339123, 171731653],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 2456015, 2456015, 1895468, 2230868, 2230868, 4296626, 4296626, 4296626, 1838628, 4296626, 4296626, 4296626, 2230868, 4296626, 6754533, 3959874, 3595610, 2679737, 2215463]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_14_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_4_0 lg mn ≤ 113174997653777531 := by decide +kernel
theorem cert : Cert pk1_30_14_4_0 ![5000000000000,1490000000000,0,0] 113174997653777531 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_4_0 113174997653777531 ≤ 115693544467635295 := by decide +kernel
end pk1_30_14_4_0_v

namespace pk1_30_14_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11878313415,0,257100261],
![0,0,0,0],
![207485000516,68798348757,2315459910,3594488],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1180933681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11541834502,0,282934773],
![0,0,0,0],
![562932078667,467667684526,66107637266,1523774996],
![5783931694258,0,0,0],
![40379513774878,0,0,0],
![0,992851874719,68019529044,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416714028,115013976674,30194483430,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,133325979254,16551736630,402054099]
    | 3 => ![414257556758,123146691138,18855059912,437450740]
    | 4 => ![414257556758,133325979254,16551736630,437450892]
    | 5 => ![1065815780616,96834519980,16819776666,570970751]
    | 7 => ![1158822203161,96841355076,16825629853,519071415]
    | 9 => ![1046388546821,95242852529,17684260966,581816037]
    | 10 => ![1158419082263,96834519980,16819776666,519274878]
    | 12 => ![1003619624609,95687278124,17359052353,605691327]
    | 13 => ![1179812613325,97218071984,21035877290,509263887]
    | 15 => ![3068054252886,96834519980,16819776666,519274878]
    | 16 => ![3442539051152,143319764460,49683777411,273956488]
    | 17 => ![2754709575996,96834519980,16819776666,519274878]
    | 18 => ![2682616130582,128671203531,42511473327,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133303666095,16547984950,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 90881423, 90881423, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 89378482, 94398237, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6740324, 6740324, 4378941, 4378941, 5198245, 7356586, 7356586, 7356586, 5198245, 7356586, 7356586, 7356586, 5198245, 7699521, 11065507, 4454870, 4201272, 2734334, 2239129]⟩,
⟨67524,123126022009,18850936228,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 88952394, 96956993, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 4549756, 4549756, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 4476396, 4090610, 2736602, 2239129]⟩,
⟨67524,133303666095,16547984950,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50548828, 36044806, 88952394, 94398237, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 4549756, 4549756, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8023963, 11332644, 4476396, 4201272, 2736602, 2239129]⟩,
⟨52162,96818100461,16816038162,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 124055345, 124055345, 98616211, 62726361, 62726361, 62726361, 105193848, 62726361, 62726361, 62726361, 105193848, 58685703, 45301282, 93559035, 94696002, 142866985, 170258270],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4521860, 4521860, 3155950, 3155950, 4020454, 6429181, 6429181, 6429181, 3751765, 6429181, 6429181, 6429181, 3751765, 6882928, 8977057, 4243668, 4186229, 2712073, 2234169]⟩,
⟨53724,96824934454,16821886226,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 128438920, 128438920, 98646377, 62745548, 62745548, 62745548, 112877581, 62745548, 62745548, 62745548, 112877581, 58691117, 47595822, 94700951, 94702504, 143143811, 170264772],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4142230, 4142230, 3033185, 3033185, 4019178, 6427211, 6427211, 6427211, 3484538, 6427211, 6427211, 6427211, 3484538, 6882304, 8533499, 4186003, 4185937, 2705992, 2234061]⟩,
⟨51492,95226690076,17680385812,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 122162573, 122162573, 103071459, 65560191, 65560191, 65560191, 103588855, 65560191, 65560191, 65560191, 103588855, 61336986, 44821994, 93320509, 95656355, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4607610, 4607610, 3208958, 3208958, 3832072, 6138183, 6138183, 6138183, 3810195, 6138183, 6138183, 6138183, 3810195, 6577190, 9076017, 4255719, 4145605, 2713343, 2228108]⟩,
⟨54930,96818100461,16816036698,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 112844277, 62726361, 62726361, 62726361, 112844277, 58685703, 47585877, 94696002, 94696002, 143142611, 170258270],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4143638, 4143638, 3034285, 3034285, 4020454, 6429181, 6429181, 6429181, 3485696, 6429181, 6429181, 6429181, 3485696, 6882928, 8535383, 4186229, 4186229, 2706019, 2234169]⟩,
⟨51440,95671043893,17355222374,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 117995673, 117995673, 100055494, 64494137, 64494137, 64494137, 100055494, 64494137, 64494137, 64494137, 100055494, 60339605, 43766851, 92795400, 95295082, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4817806, 4817806, 3325655, 3325655, 3959596, 6247653, 6247653, 6247653, 3959596, 6247653, 6247653, 6247653, 3959596, 6692205, 9296809, 4282247, 4160881, 2716139, 2229160]⟩,
⟨59598,97201590519,21031417819,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 135161845, 135161845, 114611705, 76546984, 76546984, 76546984, 114611705, 76546984, 76546984, 76546984, 114611705, 71616041, 48113672, 94958668, 99379657, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4068906, 4068906, 2881318, 2881318, 3424228, 5233998, 5233998, 5233998, 3424228, 5233998, 5233998, 5233998, 3424228, 5607991, 8439182, 4175106, 3988173, 2704620, 2224825]⟩,
⟨49350,96818100461,16816050093,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 94698049, 94696002, 94696002, 148826479, 170258270],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 3034285, 3034285, 4020454, 6429181, 6429181, 6429181, 3322846, 6429181, 6429181, 6429181, 3322846, 6882928, 4186125, 4186229, 4186229, 2591157, 2234169]⟩,
⟨29424,143295837231,49674828855,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 122740024, 131204537, 149941101, 175564159],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 2413767, 3795480, 3192786, 2968241, 2572591, 2169163]⟩,
⟨50208,96818100461,16816042770,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 86967597, 94696002, 94696002, 147893835, 170258270],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 3034285, 3034285, 4020454, 6429181, 6429181, 6429181, 3322846, 6429181, 6429181, 6429181, 3322846, 6882928, 4576667, 4186229, 4186229, 2606692, 2234169]⟩,
⟨47855,128649642152,42503599573,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 197874644, 197874644, 170456466, 202924353, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 170456466, 137479435, 85188993, 113409823, 123236843, 147679255, 174016752],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1899633, 1899633, 2230868, 1838628, 1838628, 2622493, 2622493, 2622493, 1838628, 2622493, 2622493, 2622493, 2230868, 2830411, 4682475, 3466028, 3178872, 2610267, 2187857]⟩,
⟨75098,114994621039,30188445092,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 170456466, 172243401, 146055344, 104256327, 104256327, 104256327, 146055344, 104256327, 104256327, 104256327, 146055344, 99704522, 57503469, 99631658, 109553930, 144339123, 171731653],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3019881, 3019881, 2230868, 2209280, 2642040, 3784370, 3784370, 3784370, 2642040, 3784370, 3784370, 3784370, 2642040, 3974437, 7030913, 3977517, 3600129, 2679737, 2215463]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_8_0 lg mn ≤ 112454020008109437 := by decide +kernel
theorem cert : Cert pk1_30_14_8_0 ![5000000000000,1490000000000,0,0] 112454020008109437 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_8_0 112454020008109437 ≤ 114972566821967201 := by decide +kernel
end pk1_30_14_8_0_v

namespace pk1_30_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,24434807908,0,293818893],
![0,0,0,0],
![932676829249,102649500644,5958511830,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,823173519],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,237519800],
![0,0,0,0],
![0,366841880160,64992787958,1786886783],
![4432730051627,0,0,0],
![39980647603178,0,0,0],
![0,1071003295546,61733191339,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416720947,108797367911,31417696414,378136459]
  | some i => match i.val with
    | 1 => ![448961398827,134049784902,16387957077,402054099]
    | 3 => ![414257560091,123816732206,18703446052,437450760]
    | 4 => ![414257560091,134049784902,16387957077,437450760]
    | 5 => ![1065815792249,96832961954,16820000510,571080115]
    | 7 => ![1158822202698,96841355076,16825630192,519071716]
    | 9 => ![1046388546821,95627248915,17793027635,626121198]
    | 10 => ![1158419075559,96834123262,16819776861,519319263]
    | 12 => ![1003619624609,96834172013,17359052158,605860103]
    | 13 => ![1179812627805,97218089907,21035877266,508473790]
    | 15 => ![2794092838198,96832961954,16820000510,519309361]
    | 16 => ![3414533483564,129722931517,45291444948,273956488]
    | 17 => ![3168577629486,96832961954,16820000510,519309361]
    | 18 => ![2903548077210,128671203531,39418270900,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134027354842,16384231848,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 149947395, 149947395, 115165761, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 97024883, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2572486, 2572486, 3404959, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4365826, 4087740, 2830838, 2311701]⟩,
⟨67524,123795954861,18699346855,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 165484602, 165484602, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 99597154, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2313684, 2313684, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4391589, 3978976, 2833107, 2311701]⟩,
⟨67524,134027354842,16384231848,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 149947395, 149947395, 115165761, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 97024883, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2572486, 2572486, 3404959, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4391589, 4087740, 2833107, 2311701]⟩,
⟨52162,96816542686,16816261970,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 96144418, 97504839, 138473479, 166083616],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7785783, 4124968, 4067446, 2808577, 2303706]⟩,
⟨53724,96824934454,16821886565,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152884231, 152884231, 117421372, 74687653, 74687653, 74687653, 140615717, 74687653, 74687653, 74687653, 140615717, 69876485, 54354662, 97511093, 97511093, 138750305, 166089870],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2523568, 2523568, 3341738, 5363418, 5363418, 5363418, 2761522, 5363418, 5363418, 5363418, 2761522, 5746501, 7450030, 4067181, 4067181, 2802497, 2303602]⟩,
⟨51492,95611024380,17789134914,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159375586, 159375586, 122407000, 77858839, 77858839, 77858839, 144103467, 77858839, 77858839, 77858839, 144103467, 72843392, 51580834, 94698049, 94698049, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2415442, 2415442, 3202113, 5143230, 5143230, 5143230, 2684913, 5143230, 5143230, 5143230, 2684913, 5510265, 7861319, 4186125, 4186125, 2809847, 2299634]⟩,
⟨54930,96817703807,16816036893,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152844955, 152844955, 117391207, 74668465, 74668465, 74668465, 140579593, 74668465, 74668465, 74668465, 140579593, 69858533, 54344716, 97504591, 97504591, 138749105, 166083367],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2524222, 2524222, 3342583, 5364945, 5364945, 5364945, 2762316, 5364945, 5364945, 5364945, 2762316, 5747938, 7451450, 4067456, 4067456, 2802523, 2303710]⟩,
⟨51440,96817752551,17355222179,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 156463559, 156463559, 120170443, 76436242, 76436242, 76436242, 141155671, 76436242, 76436242, 76436242, 141155671, 71512435, 50525691, 95230480, 97507712, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2463947, 2463947, 3264749, 5241660, 5241660, 5241660, 2749662, 5241660, 5241660, 5241660, 2749662, 5616241, 8027610, 4163613, 4067324, 2812643, 2301084]⟩,
⟨59598,97201608439,21031417795,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181135492, 181135492, 139119506, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82788871, 54872511, 97819535, 98401235, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2101856, 2101856, 2794387, 4765000, 4765000, 4765000, 2516650, 4765000, 4765000, 4765000, 2516650, 4825256, 7376094, 4054139, 4029543, 2801124, 2295108]⟩,
⟨49350,96816542686,16816273900,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807108, 103807108, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 94698049, 97504839, 97504839, 143617550, 166083616],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800967, 3800967, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 4186125, 4067446, 4067446, 2695587, 2303706]⟩,
⟨29424,129701200276,45283205786,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 168000249, 168000249, 168000249, 202924353, 168000249, 168000249, 168000249, 202924353, 157178147, 110004802, 129133695, 129133695, 145464239, 171150287],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 2271781, 2271781, 2271781, 1838628, 2271781, 2271781, 2271781, 1838628, 2452044, 3584448, 3013727, 3013727, 2655024, 2222486]⟩,
⟨50208,96816542686,16816266578,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807108, 103807108, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 103936881, 97504839, 97504839, 144732172, 166083616],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800967, 3800967, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 3795480, 4067446, 4067446, 2671104, 2303706]⟩,
⟨47855,128649642152,39410896721,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 233855893, 148747643, 148747643, 148747643, 202924353, 148747643, 148747643, 148747643, 170456466, 139165740, 97398397, 122609201, 122609201, 143943334, 170109784],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1583846, 2592471, 2592471, 2592471, 1838628, 2592471, 2592471, 2592471, 2230868, 2793371, 4071946, 3196450, 3196450, 2688431, 2236643]⟩,
⟨75098,108779016304,31411460517,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 202924353, 179532217, 98141933, 98141933, 98141933, 179532217, 98141933, 98141933, 98141933, 170456466, 98141933, 64262309, 103412288, 113721383, 139945617, 167374808],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3402587, 3402587, 1838628, 1838628, 2121225, 4040508, 4040508, 4040508, 2121225, 4040508, 4040508, 4040508, 2230868, 4040508, 6271458, 3817661, 3455192, 2776241, 2282199]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_0_0 lg mn ≤ 113605776911582665 := by decide +kernel
theorem cert : Cert pk1_30_18_0_0 ![5000000000000,1490000000000,0,0] 113605776911582665 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_0_0 113605776911582665 ≤ 116124323725440429 := by decide +kernel
end pk1_30_18_0_0_v

namespace pk1_30_18_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,23355277923,0,293818893],
![0,0,0,0],
![932676829249,103730271990,5958285304,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,823143348],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,237522329],
![0,0,0,0],
![0,316309452651,55772024284,2231814873],
![3201228218620,0,0,0],
![39512731459532,0,0,0],
![0,1145202319035,66635228490,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416721205,108306396042,31514293277,378136459]
  | some i => match i.val with
    | 1 => ![448961398827,134920381779,16190962695,402054099]
    | 3 => ![414257560091,124622660793,18521084162,437450760]
    | 4 => ![414257560091,134920381779,16190962695,437450760]
    | 5 => ![1065815792249,96831686101,16820226884,566135063]
    | 7 => ![1158822202698,96841355076,16825629846,519071908]
    | 9 => ![1046388546821,96706376716,17793027789,578059888]
    | 10 => ![1158419075559,96834464598,16819776797,519367165]
    | 12 => ![1003619624609,97913665387,17359052484,604312031]
    | 13 => ![1179812605040,97218127055,21035877181,508473790]
    | 15 => ![3168577629486,96831686101,16820226884,519344660]
    | 16 => ![3479724263884,130932823493,46040961687,273956488]
    | 17 => ![2794092838198,96831686101,16820226884,519344660]
    | 18 => ![2909019415361,128671203531,39481384273,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134897811112,16187269282,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 148624017, 148624017, 114149352, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 86562480, 86562485, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2594530, 2594530, 3440308, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4600767, 4600767, 2941942, 2395265]⟩,
⟨67524,124601753284,18517014417,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 164259412, 164259412, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 89151011, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2334092, 2334092, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4600767, 4466361, 2944211, 2395265]⟩,
⟨67524,134897811112,16187269282,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 148624017, 148624017, 114149352, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 86562485, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2594530, 2594530, 3440308, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4600767, 4600767, 2944211, 2395265]⟩,
⟨52162,96815267040,16816488307,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 87261528, 87261533, 133415305, 161285953],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7785783, 4561818, 4561818, 2919681, 2383621]⟩,
⟨53724,96824934454,16821886219,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152882711, 152882711, 117420205, 74686910, 74686910, 74686910, 140614319, 74686910, 74686910, 74686910, 140614319, 69875790, 54354662, 87267530, 87267535, 133692131, 161291955],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2523593, 2523593, 3341771, 5363477, 5363477, 5363477, 2761553, 5363477, 5363477, 5363477, 2761553, 5746557, 7450030, 4561515, 4561515, 2913600, 2383521]⟩,
⟨51492,96689977893,17789135068,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159374066, 159374066, 122405833, 77858096, 77858096, 77858096, 144103467, 77858096, 77858096, 77858096, 144103467, 72842698, 51580834, 86967597, 88342215, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2415467, 2415467, 3202145, 5143282, 5143282, 5143282, 2684913, 5143282, 5143282, 5143282, 2684913, 5510320, 7861319, 4576667, 4507222, 2920951, 2383198]⟩,
⟨54930,96818045089,16816036829,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152843435, 152843435, 117390039, 74667723, 74667723, 74667723, 140578195, 74667723, 74667723, 74667723, 140578195, 69857839, 54344716, 87261028, 87261033, 133690931, 161285453],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2524247, 2524247, 3342616, 5365004, 5365004, 5365004, 2762347, 5365004, 5365004, 5365004, 2762347, 5748001, 7451450, 4561843, 4561843, 2913627, 2383629]⟩,
⟨51440,97897071578,17355222505,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 156462039, 146945235, 120169276, 76435499, 76435499, 76435499, 141155671, 76435499, 76435499, 76435499, 141155671, 71511740, 50525691, 87860108, 87860113, 133230183, 161224265],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2463972, 2622493, 3264781, 5241712, 5241712, 5241712, 2749662, 5241712, 5241712, 5241712, 2749662, 5616296, 8027610, 4531578, 4531577, 2923747, 2384648]⟩,
⟨59598,97201645580,21031417710,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181133972, 181133972, 139118338, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82788176, 54872511, 88168004, 91944688, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2101874, 2101874, 2794413, 4765000, 4765000, 4765000, 2516650, 4765000, 4765000, 4765000, 2516650, 4825297, 7376094, 4516023, 4325225, 2912228, 2378672]⟩,
⟨49350,96815267040,16816500237,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 103808506, 103808506, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 103936881, 87261528, 87261533, 139673998, 161285953],[3485524, 3485524, 3485524, 3485524, 3485524, 3485524, 3800908, 3800908, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 3795480, 4561818, 4561818, 2782207, 2383621]⟩,
⟨29424,130910896846,46032601473,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476141, 111613107, 119722769, 119722773, 140600100, 166266278],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2413767, 3528514, 3277286, 3277286, 2761865, 2300664]⟩,
⟨50208,96815267040,16816492915,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 103808506, 103808506, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 94698049, 87261528, 87261533, 138559376, 161285953],[3485524, 3485524, 3485524, 3485524, 3485524, 3485524, 3800908, 3800908, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 4186125, 4561818, 4561818, 2806690, 2383621]⟩,
⟨47855,128649642152,39473999901,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 148953789, 148953789, 148953789, 170456466, 148953789, 148953789, 148953789, 170456466, 139358606, 97533379, 112435751, 112435755, 138901445, 165104170],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 2589037, 2589037, 2589037, 2230868, 2589037, 2589037, 2589037, 2230868, 2789135, 4066239, 3499904, 3499904, 2799177, 2320021]⟩,
⟨75098,108288123730,31508041780,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 202924353, 179532217, 98141933, 98141933, 98141933, 170456466, 98141933, 98141933, 98141933, 170456466, 98141933, 64262309, 101815467, 103585134, 134887443, 162358053],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3402587, 3402587, 1838628, 1838628, 2121225, 4040508, 4040508, 4040508, 2230868, 4040508, 4040508, 4040508, 2230868, 4040508, 6271458, 3885179, 3810353, 2887345, 2365763]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_16_0 lg mn ≤ 111721620977640331 := by decide +kernel
theorem cert : Cert pk1_30_18_16_0 ![5000000000000,1490000000000,0,0] 111721620977640331 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_16_0 111721620977640331 ≤ 114240167791498095 := by decide +kernel
end pk1_30_18_16_0_v

namespace pk1_30_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80902616437,0,0,535290638],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![248347208646,35169829642,0,309360663],
![0,0,0,0],
![991486786094,101703708498,5102058921,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,748138759],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,237517303],
![0,0,0,0],
![0,365635809233,62466190851,1893709298],
![4432730051627,0,0,0],
![39980647603178,0,0,0],
![0,1070837031400,64767487348,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890563418,95063358680,27693527500,452920975]
  | some i => match i.val with
    | 1 => ![448961398827,132508504361,16736711345,402054099]
    | 3 => ![414257560091,122389938614,19026294460,437450629]
    | 4 => ![414257560091,130868104255,17107893400,437450629]
    | 5 => ![763108713684,90783628430,16736711345,664096239]
    | 7 => ![822433841537,89573213854,17787941665,574080862]
    | 9 => ![749842123237,90480177350,16792159010,659063135]
    | 10 => ![822623187003,87494704556,18275165645,573932334]
    | 12 => ![725617599065,91966826435,16736711345,664096239]
    | 13 => ![850192953801,87217740604,23149551390,563411111]
    | 15 => ![2526473004579,87043690460,17676453330,578794169]
    | 16 => ![3284268750160,124541641641,46897187983,332400310]
    | 17 => ![2099986177831,87043690460,17676453330,578794169]
    | 18 => ![1826741232159,110117336043,30144630299,332400310]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132486323229,16732929790,140361184,2767113,103142248,3829079,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 53637224, 53637224, 146540690, 146540690, 112549259, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 93654092, 137460021, 165603660],[6090255, 6090255, 6090255, 6090255, 6090255, 6090255, 7552461, 7552461, 2631379, 2631379, 3495956, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4365826, 4238866, 2830838, 2311701]⟩,
⟨67524,122369391706,19022143120,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 161904067, 161904067, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96197584, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7914198, 7914198, 2373325, 2373325, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4391589, 4122720, 2833107, 2311701]⟩,
⟨67524,130846188060,17104051897,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 149031368, 149031368, 114462202, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 94066437, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7914198, 7914198, 2587745, 2587745, 3429428, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4391589, 4218034, 2833107, 2311701]⟩,
⟨52162,90768186175,16732986257,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69713321, 69713321, 146540690, 146540690, 112549259, 71588669, 71588669, 71588669, 134781212, 71588669, 71588669, 71588669, 134781212, 66977129, 49414143, 93654092, 93654092, 138154254, 165603660],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5761122, 5761122, 2631379, 2631379, 3495956, 5610171, 5610171, 5610171, 2889678, 5610171, 5610171, 5610171, 2889678, 6009539, 8213994, 4238866, 4238866, 2815589, 2311701]⟩,
⟨53724,89557967089,17784042617,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73802224, 73802224, 153594572, 153594572, 117966932, 75034664, 75034664, 75034664, 141269042, 75034664, 75034664, 75034664, 141269042, 70201143, 50877737, 94821901, 94821901, 138330830, 166270077],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5433919, 5433919, 2511736, 2511736, 3326460, 5338636, 5338636, 5338636, 2747172, 5338636, 5338636, 5338636, 2747172, 5720651, 7972127, 4180888, 4180888, 2811710, 2300600]⟩,
⟨51492,90464784105,16788427937,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68798938, 68798938, 146912750, 146912750, 112835017, 71770430, 71770430, 71770430, 135123416, 71770430, 71770430, 71770430, 135123416, 67147181, 49086846, 93715688, 93715688, 138114767, 165665257],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5844138, 5844138, 2623207, 2623207, 3486018, 5595698, 5595698, 5595698, 2882162, 5595698, 5595698, 5595698, 2882162, 5994101, 8270669, 4235754, 4235754, 2816456, 2310675]⟩,
⟨54930,87479793487,18271190621,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73815272, 73815272, 146945235, 156863902, 120477912, 76631812, 76631812, 76631812, 142152246, 76631812, 76631812, 76631812, 142152246, 71695407, 50882408, 95363157, 94825810, 138331394, 166270462],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5432880, 5432880, 2622493, 2457279, 3256138, 5228129, 5228129, 5228129, 2727772, 5228129, 5228129, 5228129, 2727772, 5601672, 7971391, 4158003, 4180723, 2811698, 2300594]⟩,
⟨51440,91951193085,16732981879,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66983255, 67129293, 146540690, 146540690, 112549259, 71588669, 71588669, 71588669, 134781212, 71588669, 71588669, 71588669, 134781212, 66977129, 48489208, 93654092, 93654092, 138042665, 165603660],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 6008983, 5995725, 2631379, 2631379, 3495956, 5610171, 5610171, 5610171, 2889678, 5610171, 5610171, 5610171, 2889678, 6009539, 8374155, 4238866, 4238866, 2818040, 2311701]⟩,
⟨59598,87202874266,23144750546,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75715477, 75715477, 189571612, 189571612, 144052452, 78746791, 78746791, 78746791, 144052452, 78746791, 78746791, 78746791, 144052452, 78746791, 51562573, 95102284, 95102284, 138413452, 166326602],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5291530, 5291530, 1999940, 1999940, 2686034, 5081793, 5081793, 5081793, 2686034, 5081793, 5081793, 5081793, 2686034, 5081793, 7864197, 4169033, 4169033, 2809896, 2299659]⟩,
⟨49350,87028852233,17672588397,0,0,0,0,[105379413, 105379413, 105379413, 105379413, 105379413, 105379413, 109092838, 109092838, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 92917701, 94698049, 94698049, 143402759, 166647617],[3745311, 3745311, 3745311, 3745311, 3745311, 3745311, 3616165, 3616165, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 4276068, 4186125, 4186125, 2700304, 2294312]⟩,
⟨29424,124520747217,46888689482,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476141, 111613107, 127159289, 127159289, 145658274, 171283033],[1838628, 2230868, 1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2413767, 3528514, 3069022, 3069022, 2650762, 2220882]⟩,
⟨50208,87028852233,17672581074,0,0,0,0,[105379413, 105379413, 105379413, 105379413, 105379413, 105379413, 109092838, 109092838, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 82395941, 94698049, 94698049, 142133357, 166647617],[3745311, 3745311, 3745311, 3745311, 3745311, 3745311, 3616165, 3616165, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 4848631, 4186125, 4186125, 2728187, 2294312]⟩,
⟨47855,110098771251,30138753882,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 143022848, 143022848, 170456466, 202924353, 170456466, 115540608, 115540608, 115540608, 202924353, 115540608, 115540608, 115540608, 202924353, 108097808, 75654779, 108548915, 108548915, 141320066, 168315116],[2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2708649, 2708649, 2230868, 1838628, 2230868, 3394410, 3394410, 3394410, 1838628, 3394410, 3394410, 3394410, 1838628, 3650770, 5295730, 3635081, 3635081, 2746051, 2266536]⟩,
⟨66114,95047225217,27687940252,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 87963072, 87963072, 202924353, 170456466, 156300046, 85441983, 85441983, 85441983, 156300046, 85441983, 85441983, 85441983, 156300046, 85441983, 55946514, 98459233, 105825991, 138942355, 166688442],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4526376, 4526376, 1838628, 2230868, 2466671, 4667425, 4667425, 4667425, 2466671, 4667425, 4667425, 4667425, 2466671, 4667425, 7231261, 4027091, 3729780, 2798278, 2293632]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_2_0 lg mn ≤ 104862204043595960 := by decide +kernel
theorem cert : Cert pk1_30_18_2_0 ![5000000000000,1490000000000,0,0] 104862204043595960 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_2_0 104862204043595960 ≤ 107280199233962514 := by decide +kernel
end pk1_30_18_2_0_v

namespace pk1_30_22_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10412186139,0,257100261],
![0,0,0,0],
![939632053681,121580394333,4491409667,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,976730011],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8940381232,65572974,247945602],
![0,0,0,0],
![8077081805,310862704151,57173777057,2104592957],
![3297897564150,0,0,0],
![39512731459532,0,0,0],
![0,1145202319034,66635228490,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416721205,108306396042,31514293318,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,134922370992,16190512585,402054099]
    | 3 => ![414257556758,124624502245,18520667488,437450702]
    | 4 => ![414257556758,134922370992,16190512585,437450702]
    | 5 => ![1065815776994,96834152700,16819776774,566135063]
    | 7 => ![1158822203161,96841355076,16825630211,519071218]
    | 9 => ![1046388546821,96708843316,17793027775,578059888]
    | 10 => ![1158419071356,96834152700,16819776774,519275272]
    | 12 => ![1003619624609,97153404113,17359052461,604312031]
    | 13 => ![1179812604876,97218112749,21035877240,508473790]
    | 15 => ![2890762137354,96834152700,16819776774,519275272]
    | 16 => ![3584470728352,133722531698,47507837289,273956488]
    | 17 => ![3265246975016,96834152700,16819776774,519275272]
    | 18 => ![2901943774870,128671203531,39662997256,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134899800003,16186819245,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 138778087, 138778087, 106587284, 62731061, 62731061, 62731061, 127641562, 62731061, 62731061, 62731061, 128046256, 62731061, 41274909, 86562480, 86562485, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6740324, 6740324, 2801886, 2801886, 3703303, 6428698, 6428698, 6428698, 3055515, 6428698, 6428698, 6428698, 3044182, 6428698, 9872531, 4600767, 4600767, 2941942, 2395265]⟩,
⟨67524,124603594438,18516597810,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 154413706, 154413706, 118596084, 61423510, 61423510, 61423510, 134683050, 61423510, 61423510, 61423510, 134683050, 61423510, 40418738, 86562480, 89151048, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 2498091, 2498091, 3308840, 6567212, 6567212, 6567212, 2891835, 6567212, 6567212, 6567212, 2891835, 6567212, 10083530, 4600767, 4466360, 2944211, 2395265]⟩,
⟨67524,134899800003,16186819245,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 138778087, 138778087, 106587284, 61423510, 61423510, 61423510, 127641562, 61423510, 61423510, 61423510, 128046256, 61423510, 40418738, 86562480, 86562485, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 2801886, 2801886, 3703303, 6567212, 6567212, 6567212, 3055515, 6567212, 6567212, 6567212, 3044182, 6567212, 10083530, 4600767, 4600767, 2944211, 2395265]⟩,
⟨52162,96817733241,16816038270,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 143000525, 143000525, 109830291, 69859219, 69859219, 69859219, 131525163, 69859219, 69859219, 69859219, 131929857, 65560191, 49675214, 87261528, 87261533, 133415305, 161285953],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4521860, 4521860, 2709140, 2709140, 3590517, 5747876, 5747876, 5747876, 2961198, 5747876, 5747876, 5747876, 2952309, 6138183, 8168787, 4561818, 4561818, 2919681, 2383621]⟩,
⟨53724,96824934454,16821886584,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 143039801, 143039801, 109860456, 69878406, 69878406, 69878406, 131561287, 69878406, 69878406, 69878406, 131965981, 65578142, 51969754, 87268031, 87268035, 133692131, 161292456],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4142230, 4142230, 2708277, 2708277, 3589468, 5746348, 5746348, 5746348, 2960405, 5746348, 5746348, 5746348, 2951516, 6136553, 7800025, 4561489, 4561489, 2913600, 2383512]⟩,
⟨51492,96692444095,17789135054,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 149531156, 149531156, 114846084, 73049593, 73049593, 73049593, 137531731, 73049593, 73049593, 73049593, 137936424, 68545050, 49195926, 86967597, 88342715, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4607610, 4607610, 2579420, 2579420, 3416077, 5493846, 5493846, 5493846, 2829263, 5493846, 5493846, 5493846, 2820374, 5867189, 8251780, 4576667, 4507196, 2920951, 2383198]⟩,
⟨54930,96817733241,16816036806,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 143000525, 143000525, 109830291, 69859219, 69859219, 69859219, 131525163, 69859219, 69859219, 69859219, 131929857, 65560191, 51959809, 87261528, 87261533, 133690931, 161285953],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4143638, 4143638, 2709140, 2709140, 3590517, 5747876, 5747876, 5747876, 2961198, 5747876, 5747876, 5747876, 2952309, 6138183, 7801592, 4561818, 4561818, 2913627, 2383621]⟩,
⟨51440,97136933092,17355222482,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 146619128, 146619128, 112609527, 71626996, 71626996, 71626996, 134853384, 71626996, 71626996, 71626996, 135258078, 67214092, 48140783, 87860608, 87860613, 133230183, 161224265],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4817806, 4817806, 2629656, 2629656, 3493860, 5607119, 5607119, 5607119, 2888093, 5607119, 5607119, 5607119, 2879204, 5988026, 8434488, 4531552, 4531552, 2923747, 2384648]⟩,
⟨59598,97201631277,21031417769,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 171291062, 171291062, 131558590, 79855182, 79855182, 79855182, 157545472, 79855182, 79855182, 79855182, 157950165, 78490528, 52487604, 88162218, 91945188, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4068906, 4068906, 2220785, 2220785, 2960464, 5005103, 5005103, 5005103, 2445926, 5005103, 5005103, 5005103, 2439185, 5099524, 7718412, 4516315, 4325200, 2912228, 2378672]⟩,
⟨49350,96817733241,16816050201,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98633704, 98633704, 143000525, 143000525, 109830291, 69859219, 69859219, 69859219, 131525163, 69859219, 69859219, 69859219, 131929857, 65560191, 94698049, 87261528, 87261533, 138847104, 161285953],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4019714, 4019714, 2709140, 2709140, 3590517, 5747876, 5747876, 5747876, 2961198, 5747876, 5747876, 5747876, 2952309, 6138183, 4186125, 4561818, 4561818, 2800370, 2383621]⟩,
⟨29424,133700154492,47499240164,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 205600895, 170456466, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159677247, 111812375, 121352817, 121352822, 140911869, 166479570],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1816581, 2230868, 2230868, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2410417, 3521584, 3231636, 3231636, 2755017, 2297111]⟩,
⟨50208,96817733241,16816042878,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98633704, 98633704, 143000525, 143000525, 109830291, 69859219, 69859219, 69859219, 131525163, 69859219, 69859219, 69859219, 131929857, 65560191, 103936881, 87261528, 87261533, 139961726, 161285953],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4019714, 4019714, 2709140, 2709140, 3590517, 5747876, 5747876, 5747876, 2961198, 5747876, 5747876, 5747876, 2952309, 6138183, 3795480, 4561818, 4561818, 2775887, 2383621]⟩,
⟨47855,128649642152,39655583553,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 194601392, 194601392, 202924353, 202924353, 202924353, 144740623, 144740623, 144740623, 170456466, 144740623, 144740623, 144740623, 202924353, 135617946, 94973910, 112638004, 112638009, 138880385, 165089762],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1939176, 1939176, 1838628, 1838628, 1838628, 2670918, 2670918, 2670918, 2230868, 2670918, 2670918, 2670918, 1838628, 2871299, 4174461, 3492870, 3492870, 2799639, 2320261]⟩,
⟨75098,108288123730,31508041821,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 202924353, 202924353, 185560659, 94195359, 94195359, 94195359, 170456466, 94195359, 94195359, 94195359, 170456466, 94195359, 61877401, 101815467, 103585634, 134887443, 162358053],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3019881, 3019881, 1838628, 1838628, 2048396, 4211521, 4211521, 4211521, 2230868, 4211521, 4211521, 4211521, 2230868, 4211521, 6516358, 3885179, 3810331, 2887345, 2365763]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_22_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_22_16_0 lg mn ≤ 111200219701803008 := by decide +kernel
theorem cert : Cert pk1_30_22_16_0 ![5000000000000,1490000000000,0,0] 111200219701803008 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_22_16_0 111200219701803008 ≤ 113718766515660772 := by decide +kernel
end pk1_30_22_16_0_v

namespace pk1_30_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11255104117,0,228564036],
![0,0,0,0],
![445757230131,85707779558,3079500808,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047131615],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,254677825],
![0,0,0,0],
![204768357123,388319728168,60914064080,1912250671],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1069446353922,67703416426,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2147215386563,121154782840,34920599450,325972406]
  | some i => match i.val with
    | 1 => ![448961411439,129685592307,17375466854,402054256]
    | 3 => ![414257558138,119776713621,19617603222,437450639]
    | 4 => ![414257558138,129685592307,17375466854,437450639]
    | 5 => ![1379896525519,105722729943,18231680879,524585427]
    | 7 => ![1510636588171,105741497675,18246188566,477003111]
    | 9 => ![1353830316686,105922755995,20651633259,535532923]
    | 10 => ![1509435478983,105722729943,18231680879,477409669]
    | 12 => ![1289366760072,106539341488,20342252586,562606809]
    | 13 => ![1519722013252,105885553567,19203984787,473930438]
    | 15 => ![3366479110774,105722729943,18231680879,477409669]
    | 16 => ![3127884132046,132484532998,46491222559,273956488]
    | 17 => ![3562430523248,105722729943,18231680879,477409669]
    | 18 => ![3712363130942,138914301246,49159842340,332400310]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129663867097,17371582135,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 112171962, 112171962, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62733167, 39196622, 84937980, 90392575, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 3509078, 3509078, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 6408043, 6408043, 4156792, 6428482, 10403645, 4697407, 4403638, 2830838, 2311701]⟩,
⟨67524,119756588768,19613356382,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 92883359, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 3606898, 3606898, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4727744, 4277803, 2833107, 2311701]⟩,
⟨67524,129663867097,17371582135,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 90392575, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 3606898, 3606898, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4727744, 4403638, 2833107, 2311701]⟩,
⟨52162,105704874912,18227714342,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 125830878, 69859219, 69859219, 69859219, 125830878, 65359085, 50092081, 91343741, 91343741, 138774508, 166554826],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2709141, 2709141, 3590519, 5747876, 5747876, 5747876, 3106225, 5747876, 5747876, 5747876, 3106225, 6158834, 8096603, 4355585, 4355585, 2801965, 2295857]⟩,
⟨53724,105723639613,18242215508,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 143097829, 143097829, 109905022, 69906776, 69906776, 69906776, 131614656, 69906776, 69906776, 69906776, 131614656, 65403579, 53317536, 91359858, 91359858, 139163645, 166570942],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2707002, 2707002, 3587918, 5744089, 5744089, 5744089, 2959232, 5744089, 5744089, 5744089, 2959232, 6154265, 7598104, 4354771, 4354771, 2793417, 2295589]⟩,
⟨51492,105904868659,20647278852,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 145852910, 145852910, 122301837, 77791963, 77791963, 77791963, 124034295, 77791963, 77791963, 77791963, 124034295, 72780825, 49449007, 91044509, 94032060, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2646486, 2646486, 3205058, 5147858, 5147858, 5147858, 3156539, 5147858, 5147858, 5147858, 3156539, 5515247, 8207957, 4370702, 4219771, 2803669, 2296429]⟩,
⟨54930,105704874912,18227712878,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 53287903, 91343741, 91343741, 139160070, 166554826],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2709141, 2709141, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 7602335, 4355585, 4355585, 2793496, 2295857]⟩,
⟨51440,106521354569,20337940798,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 140628270, 140628270, 119591226, 76777796, 76777796, 76777796, 119591226, 76777796, 76777796, 76777796, 119591226, 71831987, 47858641, 90097255, 93688370, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2761247, 2761247, 3280970, 5218028, 5218028, 5218028, 3280970, 5218028, 5218028, 5218028, 3280970, 5590797, 8483708, 4418557, 4237134, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821181,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 149524756, 149524756, 114841167, 73046488, 73046488, 73046488, 135468169, 73046488, 73046488, 73046488, 135468169, 68341039, 53541682, 92423871, 92423871, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2579526, 2579526, 3416248, 5494093, 5494093, 5494093, 2874589, 5494093, 5494093, 5494093, 2874589, 5885711, 7566102, 4301017, 4301017, 2792823, 2290802]⟩,
⟨49350,105704874912,18227726272,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 99102608, 91343741, 91343741, 144687403, 166554826],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 2709141, 2709141, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 3999887, 4355585, 4355585, 2672087, 2295857]⟩,
⟨29424,132462355738,46482789624,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 194588145, 170456466, 170456466, 202924353, 170456466, 162495639, 162495639, 162495639, 202924353, 162495639, 162495639, 162495639, 170456466, 152028129, 93216283, 117113183, 122737195, 143977245, 170132984],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1939336, 2230868, 2230868, 1838628, 2230868, 2363471, 2363471, 2363471, 1838628, 2363471, 2363471, 2363471, 2230868, 2537828, 4260984, 3350369, 3192865, 2687686, 2236256]⟩,
⟨50208,105704874912,18227718950,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 103936881, 91343741, 91343741, 145270636, 166554826],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 2709141, 2709141, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 3795480, 4355585, 4355585, 2659276, 2295857]⟩,
⟨47855,138891085531,49150894825,0,0,0,0,[170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 146945235, 170456466, 202924353, 250671240, 146945235, 171243530, 171243530, 171243530, 146945235, 171243530, 171243530, 171243530, 250671240, 160212505, 107635831, 125701758, 125701758, 145716898, 171323140],[2230868, 2230868, 2230868, 1838628, 1838628, 1838628, 2622493, 2230868, 1838628, 1445339, 2622493, 2221360, 2221360, 2221360, 2622493, 2221360, 2221360, 2221360, 1445339, 2401501, 3666837, 3109841, 3109841, 2649474, 2220398]⟩,
⟨83394,121134435419,34913754254,0,0,0,0,[174027438, 174027438, 174027438, 174027438, 174027438, 174027438, 147994104, 147994104, 202924353, 202924353, 178717358, 117904038, 117904038, 117904038, 170456466, 117904038, 117904038, 117904038, 178717358, 116542244, 69022429, 102702835, 109883419, 141058368, 168136079],[2187728, 2187728, 2187728, 2187728, 2187728, 2187728, 2605022, 2605022, 1838628, 1838628, 2131069, 3328221, 3328221, 3328221, 2230868, 3328221, 3328221, 3328221, 2131069, 3366359, 5823848, 3847659, 3588670, 2751799, 2269519]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_24_0_0 lg mn ≤ 121938368256606058 := by decide +kernel
theorem cert : Cert pk1_30_24_0_0 ![5000000000000,1490000000000,0,0] 121938368256606058 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_24_0_0 121938368256606058 ≤ 124549766391532730 := by decide +kernel
end pk1_30_24_0_0_v

namespace pk1_30_26_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,25084952060,0,293818893],
![0,0,0,0],
![546998270584,80767740183,4491136415,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,939969956],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,254681021],
![0,0,0,0],
![204768357123,390396372745,60877083424,1914115378],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1070344060353,67197631718,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416720947,108306396042,31514293473,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,133525470177,16506596612,402054099]
    | 3 => ![414257554518,123331363792,18813273017,437450760]
    | 4 => ![414257554518,133525470177,16506596612,437450760]
    | 5 => ![1065815783424,96832677736,16820045500,581211427]
    | 7 => ![1158822202935,96841355076,16825630173,519071580]
    | 9 => ![1046388546821,94977104764,17793027695,594191923]
    | 10 => ![1158419076215,96834166012,16819776727,519340732]
    | 12 => ![1003619624609,96183991249,17359052190,622766117]
    | 13 => ![1179812627805,97218071984,21035877381,508473790]
    | 15 => ![2975003064177,96832677736,16820045500,519316427]
    | 16 => ![3349487831028,129373933623,47508106015,332400310]
    | 17 => ![2975003064177,96832677736,16820045500,519316427]
    | 18 => ![2769508737376,128671203531,43062259209,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133503124799,16502852222,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 84937980, 90954450, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2888333, 2888333, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 10403645, 4697407, 4375252, 2830838, 2311701]⟩,
⟨67524,123310664837,18809156082,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 93516931, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2962600, 2962600, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4727744, 4245795, 2833107, 2311701]⟩,
⟨67524,133503124799,16502852222,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 90954450, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2962600, 2962600, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4727744, 4375252, 2833107, 2311701]⟩,
⟨52162,96816258515,16816306952,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 89941372, 91302660, 138473479, 165951869],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3301447, 5747876, 5747876, 5747876, 3301447, 6158834, 8533290, 4426432, 4357660, 2808577, 2305901]⟩,
⟨53724,96824934454,16821886546,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 143037968, 143037968, 109859036, 69869305, 69877526, 69877526, 125270416, 69877526, 69877526, 69877526, 125270416, 65376213, 49891467, 91308047, 91308864, 138750305, 165958073],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2708317, 2708317, 3589518, 5747073, 5746418, 5746418, 3121921, 5746418, 5746418, 5746418, 3121921, 6157075, 8131341, 4357388, 4357347, 2802497, 2305797]⟩,
⟨51492,94960985231,17789134974,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 149529322, 149529322, 114844664, 73048712, 73048712, 73048712, 117521059, 73048712, 73048712, 73048712, 117521059, 68343120, 47117639, 89655899, 92383543, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2579450, 2579450, 3416126, 5493916, 5493916, 5493916, 3338946, 5493916, 5493916, 5493916, 3338946, 5885522, 8624091, 4440854, 4303054, 2809847, 2299634]⟩,
⟨54930,96817746550,16816036759,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 142998692, 142998692, 109828870, 69858338, 69858338, 69858338, 125242631, 69858338, 69858338, 69858338, 125242631, 65358261, 49881522, 91302123, 91302361, 138749105, 165951571],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2709180, 2709180, 3590567, 5747956, 5747956, 5747956, 3122699, 5747956, 5747956, 5747956, 3122699, 6158918, 8133063, 4357687, 4357675, 2802523, 2305906]⟩,
⟨51440,96167676796,17355222211,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 146617295, 146617295, 112608106, 71626115, 71626115, 71626115, 114573263, 71626115, 71626115, 71626115, 114573263, 67012163, 46062496, 89027434, 91901441, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2629697, 2629697, 3493910, 5607189, 5607189, 5607189, 3425565, 5607189, 5607189, 5607189, 3425565, 6006359, 8823987, 4472604, 4327410, 2812643, 2301084]⟩,
⟨59598,97201590519,21031417910,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 171289229, 171289229, 126717152, 83598281, 83598281, 83598281, 126717152, 83598281, 83598281, 83598281, 126717152, 78288599, 50409317, 91616489, 95986017, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2220807, 2220807, 3081404, 4777105, 4777105, 4777105, 3081404, 4777105, 4777105, 4777105, 3081404, 5113495, 8045950, 4341806, 4131666, 2801124, 2295108]⟩,
⟨49350,96816258515,16816318883,0,0,0,0,[112854638, 112854638, 112854638, 112854638, 112854638, 112854638, 103807386, 103807386, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 94698049, 91302660, 91302660, 144156014, 165951869],[3485336, 3485336, 3485336, 3485336, 3485336, 3485336, 3800955, 3800955, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 4186125, 4357660, 4357660, 2683759, 2305901]⟩,
⟨29424,129352258748,47499508846,0,0,0,0,[204463469, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 103936881, 123498588, 125393949, 145270636, 171017837],[1825950, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3795480, 3171542, 3118461, 2659276, 2224086]⟩,
⟨50208,96816258515,16816311561,0,0,0,0,[112854638, 112854638, 112854638, 112854638, 112854638, 112854638, 103807386, 103807386, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 94698049, 91302660, 91302660, 144156014, 165951869],[3485336, 3485336, 3485336, 3485336, 3485336, 3485336, 3800955, 3800955, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 4186125, 4357660, 4357660, 2683759, 2305901]⟩,
⟨47855,128649642152,43054296499,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 198583771, 198583771, 202924353, 202924353, 170456466, 155882721, 155882721, 155882721, 202924353, 155882721, 155882721, 155882721, 236284936, 145841196, 89628343, 114976134, 120455069, 143544377, 169836844],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1891066, 1891066, 1838628, 1838628, 2230868, 2473622, 2473622, 2473622, 1838628, 2473622, 2473622, 2473622, 1563838, 2646744, 4442247, 3411554, 3256778, 2697194, 2241189]⟩,
⟨75098,108288123730,31508041976,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 216204438, 202924353, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 59799114, 97209242, 107626463, 139945617, 167374808],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3402587, 3402587, 1729240, 1838628, 2522475, 3923694, 3923694, 3923694, 2522475, 3923694, 3923694, 3923694, 2522475, 3923694, 6754533, 4079944, 3667163, 2776241, 2282199]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_26_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_0_0 lg mn ≤ 112522103074414982 := by decide +kernel
theorem cert : Cert pk1_30_26_0_0 ![5000000000000,1490000000000,0,0] 112522103074414982 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_0_0 112522103074414982 ≤ 115040649888272746 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![255671003310,34656954226,0,299704436],
![0,0,0,0],
![221516388539,53792467800,2061487079,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1017932487],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493675,0,274425318],
![0,0,0,0],
![496008995722,412306035699,58286237395,1972434115],
![4097909701860,0,0,0],
![40589429354778,0,0,0],
![0,1069931991243,72003872744,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890520206,93738854280,27955317556,452920975]
  | some i => match i.val with
    | 1 => ![448961411439,132578596346,16720850951,402054099]
    | 3 => ![414257574097,122454824138,19011612844,437450647]
    | 4 => ![414257574097,130957901334,17087574808,437450647]
    | 5 => ![763108762300,90857194451,16720850996,695826583]
    | 7 => ![822433812930,89757902376,17747628517,574081480]
    | 9 => ![749842133345,90628047833,16762719865,690440027]
    | 10 => ![822623069264,87724036750,18223321800,573932051]
    | 12 => ![725617692875,92042774848,16720850996,695826583]
    | 13 => ![850192850270,87217426106,23149551334,554621258]
    | 15 => ![2498429713619,87222917918,17938233865,554511875]
    | 16 => ![2865274944499,145961735031,53518025205,332400310]
    | 17 => ![2073942398959,87222917918,17938233865,554511875]
    | 18 => ![1617902726168,124040069855,35628895378,275988792]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132556403895,16717071957,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 53637224, 53637224, 124692537, 124692537, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 82195337, 85615209, 137460021, 165603660],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7552461, 7552461, 3138105, 3138105, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 4860565, 4657120, 2830838, 2311701]⟩,
⟨67524,122434266751,19007463876,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 81685385, 88160011, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7914198, 7914198, 3259327, 3259327, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4890901, 4516427, 2833107, 2311701]⟩,
⟨67524,130935970637,17083736586,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 81685385, 86022602, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7914198, 7914198, 3259327, 3259327, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4890901, 4632884, 2833107, 2311701]⟩,
⟨52162,90841740315,16717128469,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70218104, 70218104, 126031668, 126031668, 85485842, 61569539, 61569539, 61569539, 85485842, 61569539, 61569539, 61569539, 85485842, 57603401, 42835987, 85615209, 85615209, 138176053, 165603660],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5719300, 5719300, 3100602, 3100602, 4664816, 6550372, 6550372, 6550372, 4664816, 6550372, 6550372, 6550372, 4664816, 7018054, 9505535, 4657120, 4657120, 2815110, 2311701]⟩,
⟨53724,89742625783,17743735980,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74307007, 74307007, 132921467, 132921467, 89574744, 64935375, 64935375, 64935375, 89574744, 64935375, 64935375, 64935375, 89574744, 60752419, 44299582, 86602096, 86755854, 138352629, 166284990],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5393726, 5393726, 2930528, 2930528, 4444954, 6202343, 6202343, 6202343, 4444954, 6202343, 6202343, 6202343, 4444954, 6644600, 9183881, 4598411, 4589264, 2811232, 2300352]⟩,
⟨51492,90612630706,16758993546,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69303721, 69303721, 126312613, 126312613, 84571458, 61706788, 61706788, 61706788, 84571458, 61706788, 61706788, 61706788, 84571458, 57731808, 42508690, 85535405, 85661721, 138136566, 165650172],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5798309, 5798309, 3092733, 3092733, 4719211, 6534545, 6534545, 6534545, 4719211, 6534545, 6534545, 6534545, 4719211, 7001530, 9578924, 4661867, 4654353, 2815977, 2310926]⟩,
⟨54930,87709088642,18219355149,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74320055, 74320055, 136113426, 136113426, 89587792, 66494726, 66494726, 64940125, 89587792, 66494726, 66494726, 66494726, 89587792, 62211321, 44304252, 86604878, 87284300, 138353192, 166285375],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5392687, 5392687, 2860416, 2860416, 4444295, 6053337, 6053337, 6201855, 4444295, 6053337, 6053337, 6053337, 4444295, 6482069, 9182917, 4598245, 4560668, 2811219, 2300346]⟩,
⟨51440,92027129231,16717124091,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67634077, 67634077, 126031668, 126031668, 82901814, 61569539, 61569539, 61569539, 82901814, 61569539, 61569539, 61569539, 82901814, 57603401, 41911053, 85179440, 85615209, 138064464, 165603660],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5949895, 5949895, 3100602, 3100602, 4818537, 6550372, 6550372, 6550372, 4818537, 6550372, 6550372, 6550372, 4818537, 7018054, 9718129, 4683043, 4657120, 2817561, 2311701]⟩,
⟨59598,87202559819,23144750490,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76220260, 76220260, 165559493, 165559493, 91487998, 78277981, 78277981, 78277981, 91487998, 78277981, 78277981, 78277981, 91487998, 74860384, 44984417, 87009998, 92756836, 138435251, 166341515],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5256604, 5256604, 2312437, 2312437, 4348297, 5114230, 5114230, 5114230, 4348297, 5114230, 5114230, 5114230, 4348297, 5350695, 9042481, 4574525, 4284195, 2809417, 2299410]⟩,
⟨49350,87208050745,17934326652,0,0,0,0,[106062707, 106062707, 106062707, 106062707, 106062707, 106062707, 110708457, 110708457, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 85647697, 86967597, 86967597, 143341089, 166956047],[3721547, 3721547, 3721547, 3721547, 3721547, 3721547, 3559976, 3559976, 2902435, 2902435, 3832073, 6138183, 6138183, 6138183, 3173428, 6138183, 6138183, 6138183, 3173428, 6577190, 4655187, 4576667, 4576667, 2701659, 2289174]⟩,
⟨29424,145937381103,53508457389,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 182192815, 182192815, 182192815, 202924353, 182192815, 182192815, 170456466, 202924353, 170456466, 94698049, 116620442, 126493097, 144432973, 170444762],[2230868, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2089083, 2089083, 2089083, 1838628, 2089083, 2089083, 2230868, 1838628, 2230868, 4186125, 3364169, 3087679, 2677676, 2231063]⟩,
⟨50208,87208050745,17934319330,0,0,0,0,[106062707, 106062707, 106062707, 106062707, 106062707, 106062707, 110708457, 110708457, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 75175267, 86967597, 86967597, 142077638, 166956047],[3721547, 3721547, 3721547, 3721547, 3721547, 3721547, 3559976, 3559976, 2902435, 2902435, 3832073, 6138183, 6138183, 6138183, 3173428, 6138183, 6138183, 6138183, 3173428, 6577190, 5328908, 4576667, 4576667, 2729411, 2289174]⟩,
⟨47855,124019256438,35622133211,0,0,0,0,[201795352, 201795352, 201795352, 201795352, 201795352, 201795352, 129133695, 129133695, 202924353, 202924353, 144401433, 123551208, 123551208, 123551208, 144401433, 123551208, 123551208, 123551208, 144401433, 115592385, 63924414, 98291043, 106620108, 140720275, 167904778],[1852267, 1852267, 1852267, 1852267, 1852267, 1852267, 3013727, 3013727, 1838628, 1838628, 2678368, 3170068, 3170068, 3170068, 2678368, 3170068, 3170068, 3170068, 2678368, 3392960, 6306156, 4034203, 3702162, 2759226, 2273371]⟩,
⟨66114,93722934734,27949688027,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88467855, 88467855, 187723117, 187723117, 103735592, 88757137, 88757137, 88757137, 103735592, 88757137, 88757137, 88757137, 103735592, 84882023, 49368359, 89621162, 98095550, 138964153, 166703355],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4500874, 4500874, 2022272, 2022272, 3803991, 4486260, 4486260, 4486260, 3803991, 4486260, 4486260, 4486260, 3803991, 4700736, 8221922, 4442609, 4042469, 2797799, 2293383]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_10_0 lg mn ≤ 102597274418256642 := by decide +kernel
theorem cert : Cert pk1_30_26_10_0 ![5000000000000,1490000000000,0,0] 102597274418256642 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_10_0 102597274418256642 ≤ 105015269608623196 := by decide +kernel
end pk1_30_26_10_0_v

namespace pk1_30_26_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,25084952060,0,293818893],
![0,0,0,0],
![546998270584,80766267688,4491405118,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,940011379],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,254677824],
![0,0,0,0],
![204768357123,340318370230,57278899554,2095863308],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1145170902689,66279599101,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416721205,108306396042,31514293528,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,133525470177,16506596612,402054383]
    | 3 => ![414257554518,123331363792,18813273017,437450760]
    | 4 => ![414257554518,133525470177,16506596612,437450760]
    | 5 => ![1065815783424,96834254922,16819776727,566135526]
    | 7 => ![1158822202935,96841355076,16825630228,519071218]
    | 9 => ![1046388546821,94976723710,17793027685,578059888]
    | 10 => ![1158419076215,96834254922,16819776915,519275216]
    | 12 => ![1003619624609,96183991249,17359052162,604312031]
    | 13 => ![1179812607391,97218071984,21035877436,508473790]
    | 15 => ![3349487831028,96834254922,16819776915,519275216]
    | 16 => ![3348126067189,139076387352,51088111500,332400310]
    | 17 => ![2975003064177,96834254922,16819776915,519275216]
    | 18 => ![2769515321834,128671203531,43062084630,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133503124799,16502852222,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 80968007, 86957552, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2888333, 2888333, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 10403645, 4933577, 4577265, 2941942, 2395265]⟩,
⟨67524,123310664837,18809156082,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 80359434, 89520033, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2962600, 2962600, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4970213, 4447718, 2944211, 2395265]⟩,
⟨67524,133503124799,16502852222,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 80359434, 86957552, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2962600, 2962600, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4970213, 4577265, 2944211, 2395265]⟩,
⟨52162,96817835446,16816038223,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 86379283, 87305463, 133415305, 160934816],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3301447, 5747876, 5747876, 5747876, 3301447, 6158834, 8533290, 4611666, 4559598, 2919681, 2389470]⟩,
⟨53724,96824934454,16821886601,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 143039771, 143039771, 109860420, 69878406, 69878406, 69878406, 125270416, 69878406, 69878406, 69878406, 125270416, 65377037, 49891467, 87311961, 87311966, 133692131, 160941318],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2708278, 2708278, 3589469, 5746348, 5746348, 5746348, 3121921, 5746348, 5746348, 5746348, 3121921, 6156990, 8131341, 4559270, 4559270, 2913600, 2389361]⟩,
⟨51492,94960604239,17789134964,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 149531125, 149531125, 114846048, 73049593, 73049593, 73049593, 117521059, 73049593, 73049593, 73049593, 117521059, 68343944, 47117639, 86598328, 88386645, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2579420, 2579420, 3416078, 5493846, 5493846, 5493846, 3338946, 5493846, 5493846, 5493846, 3338946, 5885447, 8624091, 4598635, 4504977, 2920951, 2383198]⟩,
⟨54930,96817835446,16816036947,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 125242631, 69859219, 69859219, 69859219, 125242631, 65359085, 49881522, 87305459, 87305463, 133690931, 160934816],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3122699, 5747876, 5747876, 5747876, 3122699, 6158834, 8133063, 4559599, 4559598, 2913627, 2389470]⟩,
⟨51440,96167676796,17355222183,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 146619098, 146619098, 112609491, 71626996, 71626996, 71626996, 114573263, 71626996, 71626996, 71626996, 114573263, 67012987, 46062496, 85848324, 87904543, 133230183, 161224265],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2629657, 2629657, 3493862, 5607119, 5607119, 5607119, 3425565, 5607119, 5607119, 5607119, 3425565, 6006284, 8823987, 4643252, 4529333, 2923747, 2384648]⟩,
⟨59598,97201590519,21031417965,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 171291032, 171291032, 126717152, 83598281, 83598281, 83598281, 126717152, 83598281, 83598281, 83598281, 126717152, 78289423, 50409317, 88938079, 91989119, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2220786, 2220786, 3081404, 4777105, 4777105, 4777105, 3081404, 4777105, 4777105, 4777105, 3081404, 5113438, 8045950, 4477119, 4322980, 2912228, 2378672]⟩,
⟨49350,96817835446,16816050342,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 103936881, 87305459, 87305463, 140212462, 160934816],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 3795480, 4559599, 4559598, 2770380, 2389470]⟩,
⟨29424,139053145459,51078936134,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 182192813, 182192813, 170456466, 202924353, 182192813, 182192813, 182192813, 202924353, 170456466, 103903285, 125374065, 125374070, 140208409, 165998309],[2230868, 1838628, 2230868, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 2230868, 2089083, 2089083, 2230868, 1838628, 2089083, 2089083, 2089083, 1838628, 2230868, 3796900, 3119018, 3119018, 2770469, 2305127]⟩,
⟨50208,96817835446,16816043019,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 94698049, 87305459, 87305463, 139097840, 160934816],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 4186125, 4559599, 4559598, 2794863, 2389470]⟩,
⟨47855,128649642152,43054121949,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 198584240, 198584240, 202924353, 250671240, 202924353, 155883030, 155883030, 155883030, 202924353, 155883030, 155883030, 155883030, 170456466, 145841485, 89628511, 116457972, 116457977, 138486223, 164820102],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1891060, 1891060, 1838628, 1445339, 1838628, 2473617, 2473617, 2473617, 1838628, 2473617, 2473617, 2473617, 2230868, 2646737, 4442238, 3368719, 3368719, 2808297, 2324753]⟩,
⟨75098,108288123730,31508042031,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 216204438, 202924353, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 59799114, 95612421, 103629565, 134887443, 162358053],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3402587, 3402587, 1729240, 1838628, 2522475, 3923694, 3923694, 3923694, 2522475, 3923694, 3923694, 3923694, 2522475, 3923694, 6754533, 4147463, 3808474, 2887345, 2365763]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_26_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_16_0 lg mn ≤ 110683023761760157 := by decide +kernel
theorem cert : Cert pk1_30_26_16_0 ![5000000000000,1490000000000,0,0] 110683023761760157 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_16_0 110683023761760157 ≤ 113201570575617921 := by decide +kernel
end pk1_30_26_16_0_v

namespace pk1_30_26_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,25084952060,0,293818893],
![0,0,0,0],
![162706431695,55806802163,2214318466,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1158193489],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11606573314,0,284211943],
![0,0,0,0],
![496008995722,361537142103,53690144835,2194306468],
![2802245993543,0,0,0],
![40185675086441,0,0,0],
![0,1144694655985,72145440471,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416728722,108306396042,31514293277,378136459]
  | some i => match i.val with
    | 1 => ![448961414032,133525470175,16506596629,402054099]
    | 3 => ![414257560475,123331363792,18813273035,437451355]
    | 4 => ![414257560475,133525470175,16506596629,437451355]
    | 5 => ![1065815782767,96834254922,16819776744,566135063]
    | 7 => ![1158822202278,96841355076,16825630181,519071218]
    | 9 => ![1046388546821,94976721720,17793027688,578059888]
    | 10 => ![1158419075559,96834254922,16819776744,519275582]
    | 12 => ![1003619624609,96183991249,17359052431,604312031]
    | 13 => ![1179812614908,97218071984,21035877181,508473790]
    | 15 => ![3068054252886,96834254922,16819776744,519275582]
    | 16 => ![3349444737886,153519402833,53365194158,332400310]
    | 17 => ![3068054252886,96834254922,16819776744,519275582]
    | 18 => ![2727857599714,128096669816,44131328556,276435878]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133503124797,16502852239,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 75370193, 80441204, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 4071810, 4071810, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 5315421, 4964916, 2941942, 2395265]⟩,
⟨67524,123310664837,18809156100,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74761620, 83003685, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 5357528, 4812477, 2944211, 2395265]⟩,
⟨67524,133503124797,16502852239,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74761620, 80441204, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 5357528, 4964916, 2944211, 2395265]⟩,
⟨52162,96817835446,16816038240,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 80789110, 80789115, 133415305, 160934816],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 3053291, 3053291, 4303575, 6463227, 6463227, 6463227, 4303575, 6463227, 6463227, 6463227, 4303575, 6918699, 8977057, 4944220, 4944220, 2919681, 2389470]⟩,
⟨53724,96824934454,16821886554,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 80795613, 80795617, 133692131, 160941318],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 3052192, 3052192, 4041219, 6461256, 6461256, 6461256, 4013377, 6461256, 6461256, 6461256, 4013377, 6916629, 8533499, 4943833, 4943833, 2913600, 2389361]⟩,
⟨51492,94960602249,17789134967,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65585187, 65585187, 65585187, 91034230, 65585187, 65585187, 65585187, 91034230, 61360372, 44821994, 81000514, 81870297, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 3026356, 3026356, 4371221, 6135913, 6135913, 6135913, 4371221, 6135913, 6135913, 6135913, 4371221, 6574493, 9076017, 4931644, 4879901, 2920951, 2383198]⟩,
⟨54930,96817835446,16816036776,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 80789110, 80789115, 133690931, 160934816],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 4014551, 6463227, 6463227, 6463227, 4014551, 6918699, 8535383, 4944220, 4944220, 2913627, 2389470]⟩,
⟨51440,96167676796,17355222452,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 80250510, 81388195, 133230183, 161224265],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 3143053, 3143053, 4520144, 6281698, 6281698, 6281698, 4520144, 6281698, 6281698, 6281698, 4520144, 6727975, 9296809, 4977750, 4908581, 2923747, 2384648]⟩,
⟨59598,97201590519,21031417710,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 83340265, 85472770, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2738100, 2738100, 3952204, 5256938, 5256938, 5256938, 3952204, 5256938, 5256938, 5256938, 3952204, 5632690, 8439182, 4792454, 4665593, 2912228, 2378672]⟩,
⟨49350,96817835446,16816050171,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 94698049, 80789110, 80789115, 139374799, 160934816],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 4186125, 4944220, 4944220, 2788779, 2389470]⟩,
⟨29424,153493828286,53355651025,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 182192815, 182192815, 182192815, 202924353, 182192815, 182192815, 182192815, 202924353, 170456466, 101640171, 121387322, 121387327, 140212334, 166000994],[1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2089083, 2089083, 2089083, 1838628, 2089083, 2089083, 2089083, 1838628, 2230868, 3892592, 3230669, 3230669, 2770383, 2305083]⟩,
⟨50208,96817835446,16816042848,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 94698049, 80789110, 80789115, 139374799, 160934816],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 4186125, 4944220, 4944220, 2788779, 2389470]⟩,
⟨47855,128075201229,44123193183,0,0,0,0,[201546986, 201546986, 201546986, 201546986, 201546986, 201546986, 195713033, 195713033, 202924353, 170456466, 202924353, 151923667, 151923667, 151923667, 202924353, 151923667, 151923667, 151923667, 202924353, 142137171, 86305138, 110487059, 111129449, 138362232, 164735276],[1855268, 1855268, 1855268, 1855268, 1855268, 1855268, 1925747, 1925747, 1838628, 2230868, 1838628, 2539568, 2539568, 2539568, 1838628, 2539568, 2539568, 2539568, 1838628, 2728103, 4616076, 3567676, 3545335, 2811021, 2326165]⟩,
⟨75098,108288123730,31508041780,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 178763593, 178763593, 126462980, 108202901, 108202901, 108202901, 126462980, 108202901, 108202901, 108202901, 126462980, 103442051, 57503469, 90014607, 97113216, 134887443, 162358053],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3402587, 3402587, 2130511, 2130511, 3088522, 3647115, 3647115, 3647115, 3088522, 3647115, 3647115, 3647115, 3088522, 3816403, 7030913, 4422733, 4084005, 2887345, 2365763]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_24_0 lg mn ≤ 109541216865542998 := by decide +kernel
theorem cert : Cert pk1_30_26_24_0 ![5000000000000,1490000000000,0,0] 109541216865542998 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_24_0 109541216865542998 ≤ 112059763679400762 := by decide +kernel
end pk1_30_26_24_0_v

namespace pk1_30_26_26_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![255671003310,34886691582,0,299704436],
![0,0,0,0],
![221516388539,53541339520,2091454193,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1008961840],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,273321977],
![0,0,0,0],
![496008995722,362402075060,52377858166,2324953536],
![2779700037100,0,0,0],
![40208221042885,0,0,0],
![0,1144604710130,73366337075,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890520206,93738854280,27955317888,452920975]
  | some i => match i.val with
    | 1 => ![448961411439,132578596346,16720850951,402054099]
    | 3 => ![414257559585,122454824138,19011612456,437450647]
    | 4 => ![414257559585,130957901334,17087574507,437450647]
    | 5 => ![763108762300,90857283362,16720851000,702045205]
    | 7 => ![822433812930,89494894454,17805036970,574080923]
    | 9 => ![749842138738,90398202674,16804642661,691264921]
    | 10 => ![822623053399,87494478968,18275165607,573931944]
    | 12 => ![725617692875,92042774848,16720851000,702045205]
    | 13 => ![850192850270,87217515016,23149551334,554621258]
    | 15 => ![2498242854576,87244345538,17908267046,563483051]
    | 16 => ![2859273094279,135568395531,49907783416,273956488]
    | 17 => ![2073720576548,87244345538,17908267046,563483051]
    | 18 => ![1625620631325,124467729633,35737771745,274256036]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132556403895,16717071957,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 53637224, 53637224, 124692537, 124692537, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 74974823, 79084913, 132401847, 160586905],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7552461, 7552461, 3138105, 3138105, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 5342776, 5058398, 2941942, 2395265]⟩,
⟨67524,122434266751,19007463488,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74366250, 81629714, 132298554, 160586905],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7914198, 7914198, 3259327, 3259327, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 5389009, 4894213, 2944211, 2395265]⟩,
⟨67524,130935970637,17083736285,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74366250, 79492305, 132298554, 160586905],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7914198, 7914198, 3259327, 3259327, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 5389009, 5030210, 2944211, 2395265]⟩,
⟨52162,90841829211,16717128473,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70218104, 70218104, 126232751, 126232751, 85485842, 61667773, 61667773, 61667773, 85485842, 61667773, 61667773, 61667773, 85485842, 57695307, 42835987, 79084908, 79084913, 133117879, 160586905],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5719300, 5719300, 3094970, 3094970, 4664816, 6539044, 6539044, 6539044, 4664816, 6539044, 6539044, 6539044, 4664816, 7006227, 9505535, 5058398, 5058398, 2926214, 2395265]⟩,
⟨53724,89479660339,17801135161,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74307007, 74307007, 133507768, 133507768, 89574744, 65221798, 65221798, 65221798, 89574744, 65221798, 65221798, 65221798, 89574744, 61020391, 44299582, 80233809, 80289332, 133294455, 161268235],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5393726, 5393726, 2917650, 2917650, 4444954, 6172931, 6172931, 6172931, 4444954, 6172931, 6172931, 6172931, 4444954, 6613698, 9183881, 4978905, 4975064, 2922335, 2383916]⟩,
⟨51492,90382822668,16800909572,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69303721, 69303721, 126795003, 126795003, 84571458, 61942447, 61942447, 61942447, 84571458, 61942447, 61942447, 61942447, 84571458, 57952287, 42508690, 78960830, 79177997, 133078392, 160679989],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5798309, 5798309, 3079224, 3079224, 4719211, 6509679, 6509679, 6509679, 4719211, 6509679, 6509679, 6509679, 4719211, 6973159, 9578924, 5066983, 5051957, 2927081, 2393714]⟩,
⟨54930,87479567935,18271190583,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74320055, 74320055, 136662386, 136662386, 89587792, 66762907, 66762907, 66762907, 89587792, 66762907, 66762907, 66762907, 89587792, 62462226, 44304252, 80237129, 80811597, 133295018, 161268620],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5392687, 5392687, 2848358, 2848358, 4444295, 6028989, 6028989, 6028989, 4444295, 6028989, 6028989, 6028989, 4444295, 6456304, 9182917, 4978676, 4942882, 2922323, 2383909]⟩,
⟨51440,92027129231,16717124095,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67634077, 67634077, 126232751, 126232751, 82901814, 61667773, 61667773, 61667773, 82901814, 61667773, 61667773, 61667773, 82901814, 57695307, 41911053, 78536024, 79084913, 133006290, 160586905],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5949895, 5949895, 3094970, 3094970, 4818537, 6539044, 6539044, 6539044, 4818537, 6539044, 6539044, 6539044, 4818537, 7006227, 9718129, 5096376, 5058398, 2928665, 2395265]⟩,
⟨59598,87202648714,23144750490,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76220260, 76220260, 165559493, 165559493, 91487998, 78277981, 78277981, 78277981, 91487998, 78277981, 78277981, 78277981, 91487998, 74860384, 44984417, 80720596, 86226540, 133377077, 161324760],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5256604, 5256604, 2312437, 2312437, 4348297, 5114230, 5114230, 5114230, 4348297, 5114230, 5114230, 5114230, 4348297, 5350695, 9042481, 4948296, 4620752, 2920521, 2382974]⟩,
⟨49350,87229474904,17904364673,0,0,0,0,[106144252, 106144252, 106144252, 106144252, 106144252, 106144252, 110523511, 110523511, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 85643085, 80404006, 80404010, 138282359, 161906002],[3718711, 3718711, 3718711, 3718711, 3718711, 3718711, 3566408, 3566408, 2902435, 2902435, 3832073, 6138183, 6138183, 6138183, 3173428, 6138183, 6138183, 6138183, 3173428, 6577190, 4655461, 4967129, 4967129, 2812775, 2373293]⟩,
⟨29424,135545720205,49898798681,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 214693579, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94549979, 115952188, 115952192, 139356935, 165415786],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1741685, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 4193606, 3382884, 3382884, 2789172, 2314830]⟩,
⟨50208,87229474904,17904357351,0,0,0,0,[106144252, 106144252, 106144252, 106144252, 106144252, 106144252, 110523511, 110523511, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 75169794, 80404006, 80404010, 137018804, 161906002],[3718711, 3718711, 3718711, 3718711, 3718711, 3718711, 3566408, 3566408, 2902435, 2902435, 3832073, 6138183, 6138183, 6138183, 3173428, 6138183, 6138183, 6138183, 3173428, 6577190, 5329286, 4967129, 4967129, 2840529, 2373293]⟩,
⟨47855,124446847146,35730991994,0,0,0,0,[202757976, 202757976, 202757976, 202757976, 202757976, 202757976, 129665640, 129665640, 170456466, 202924353, 144933377, 124006345, 124006345, 124006345, 144933377, 124006345, 124006345, 124006345, 144933377, 116018203, 64114819, 94318636, 100210762, 135685072, 162903739],[1840638, 1840638, 1840638, 1840638, 1840638, 1840638, 3002043, 3002043, 2230868, 1838628, 2666684, 3157322, 3157322, 3157322, 2666684, 3157322, 3157322, 3157322, 2666684, 3381035, 6286604, 4205293, 3953031, 2869825, 2356673]⟩,
⟨66114,93722934734,27949688358,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88467855, 88467855, 187723117, 170456466, 103735592, 88757137, 88757137, 88757137, 103735592, 88757137, 88757137, 88757137, 103735592, 84882023, 49368359, 83836736, 91565254, 133905979, 161686600],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4500874, 4500874, 2022272, 2230868, 3803991, 4486260, 4486260, 4486260, 3803991, 4486260, 4486260, 4486260, 3803991, 4700736, 8221922, 4762919, 4344394, 2908903, 2376947]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_26_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_26_0 lg mn ≤ 100798361251152261 := by decide +kernel
theorem cert : Cert pk1_30_26_26_0 ![5000000000000,1490000000000,0,0] 100798361251152261 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_26_0 100798361251152261 ≤ 103216356441518815 := by decide +kernel
end pk1_30_26_26_0_v

namespace pk1_30_26_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80902616437,0,0,535290638],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![248347208646,35169829642,0,309360663],
![0,0,0,0],
![605808227429,80442983650,3523240037,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,869663669],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632958,0,254677825],
![0,0,0,0],
![204768357123,388595222100,59017299534,2008056787],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1070151840315,69795197548,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890563418,93852585229,27932837144,452920975]
  | some i => match i.val with
    | 1 => ![448961411439,132508504361,16736711145,402054099]
    | 3 => ![414257554518,122389938614,19026294884,437450629]
    | 4 => ![414257554518,130868104255,17107893731,437450629]
    | 5 => ![763108730003,90783628430,16736711145,682008284]
    | 7 => ![822433841537,89573213854,17787941650,574081193]
    | 9 => ![749842123723,90480177350,16792159010,676315555]
    | 10 => ![822623187003,87494704556,18275165573,573932664]
    | 12 => ![725617605748,91966834357,16736711145,682008284]
    | 13 => ![850192953801,87217740604,23149551334,555512422]
    | 15 => ![2502017413585,87072563775,17787941650,574081193]
    | 16 => ![3279910221763,124541654978,50294685315,332400310]
    | 17 => ![2077578510161,87072563775,17787941650,574081193]
    | 18 => ![1639937657822,124541641641,31072852142,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132486323229,16732929590,140361184,2767113,103142248,3829079,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 53637224, 53637224, 135946628, 135946628, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62135072, 39196622, 84937980, 88068821, 137460021, 165603660],[6090255, 6090255, 6090255, 6090255, 6090255, 6090255, 7552461, 7552461, 2864080, 2864080, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 6408043, 6408043, 4156792, 6489899, 10403645, 4697407, 4521034, 2830838, 2311701]⟩,
⟨67524,122369391706,19022143544,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 151310005, 151310005, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 90612314, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7914198, 7914198, 2549789, 2549789, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4727744, 4392536, 2833107, 2311701]⟩,
⟨67524,130846188060,17104052228,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 138437305, 138437305, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 88481167, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7914198, 7914198, 2809372, 2809372, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4727744, 4500202, 2833107, 2311701]⟩,
⟨52162,90768186175,16732986057,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69713321, 69713321, 135946628, 135946628, 104412582, 66413224, 66413224, 66413224, 111467888, 66413224, 66413224, 66413224, 111467888, 62135072, 44950949, 88068821, 88068821, 138154254, 165603660],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5761122, 5761122, 2864080, 2864080, 3778936, 6060736, 6060736, 6060736, 3533565, 6060736, 6060736, 6060736, 3533565, 6489899, 9049392, 4521034, 4521034, 2815589, 2311701]⟩,
⟨53724,89557967089,17784042602,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73802224, 73802224, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 115556791, 69859219, 69859219, 69859219, 115556791, 65359085, 46414543, 89236630, 89236630, 138330830, 166270077],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5433919, 5433919, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3393957, 5747876, 5747876, 5747876, 3393957, 6158834, 8757292, 4462036, 4462036, 2811710, 2300600]⟩,
⟨51492,90464784105,16788427937,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68798938, 68798938, 136318688, 136318688, 104698340, 66594985, 66594985, 66594985, 110553505, 66594985, 66594985, 66594985, 110553505, 62305124, 44623651, 88130418, 88130418, 138114767, 165665257],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5844138, 5844138, 2855907, 2855907, 3768998, 6044234, 6044234, 6044234, 3565365, 6044234, 6044234, 6044234, 3565365, 6472437, 9116970, 4517922, 4517922, 2816456, 2310675]⟩,
⟨54930,87479793487,18271190549,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73815272, 73815272, 146269840, 146269840, 112341235, 71456367, 71456367, 71456367, 115569839, 71456367, 71456367, 71456367, 115569839, 66853350, 46419213, 89239902, 89777886, 138331394, 166270462],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5432880, 5432880, 2637328, 2637328, 3503191, 5620705, 5620705, 5620705, 3393592, 5620705, 5620705, 5620705, 3393592, 6020777, 8756407, 4461871, 4434692, 2811698, 2300594]⟩,
⟨51440,91951201005,16732981679,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66741763, 67129293, 135946628, 135946628, 104412582, 66413224, 66413224, 66413224, 108883860, 66413224, 66413224, 66413224, 108883860, 62135072, 44026014, 87814464, 88068821, 138042665, 165603660],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 6030908, 5995725, 2864080, 2864080, 3778936, 6060736, 6060736, 6060736, 3623433, 6060736, 6060736, 6060736, 3623433, 6489899, 9240365, 4533884, 4521034, 2818040, 2311701]⟩,
⟨59598,87202874266,23144750490,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75715477, 75715477, 170456466, 178977549, 117470044, 77497747, 77497747, 77497747, 117470044, 77497747, 77497747, 77497747, 117470044, 77497747, 47099379, 89645022, 95192829, 138413452, 166326602],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5291530, 5291530, 2230868, 2127926, 3340375, 5168214, 5168214, 5168214, 3340375, 5168214, 5168214, 5168214, 3340375, 5168214, 8627550, 4441404, 4165204, 2809896, 2299659]⟩,
⟨49350,87057720884,17784058710,0,0,0,0,[105489436, 105489436, 105489436, 105489436, 105489436, 105489436, 109780906, 109780906, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 87851169, 89236630, 89236630, 143329969, 166771469],[3741485, 3741485, 3741485, 3741485, 3741485, 3741485, 3592235, 3592235, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 4532029, 4462036, 4462036, 2701903, 2292249]⟩,
⟨29424,124520760552,50285638092,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 176418214, 176418214, 176418214, 202924353, 176418214, 176418214, 176418214, 170456466, 165053851, 107042386, 125348290, 125348290, 145645301, 171274158],[1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 2158845, 2158845, 2158845, 1838628, 2158845, 2158845, 2158845, 2230868, 2320859, 3687476, 3119740, 3119740, 2651047, 2220990]⟩,
⟨50208,87057720884,17784051388,0,0,0,0,[105489436, 105489436, 105489436, 105489436, 105489436, 105489436, 109780906, 109780906, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 77379934, 89236630, 89236630, 142066662, 166771469],[3741485, 3741485, 3741485, 3741485, 3741485, 3741485, 3592235, 3592235, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 5176366, 4462036, 4462036, 2729652, 2292249]⟩,
⟨47855,124520747217,31066825810,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 130147648, 130147648, 202924353, 170456466, 171902215, 113407928, 113407928, 113407928, 171902215, 113407928, 113407928, 113407928, 171902215, 106102509, 66582996, 101249859, 103994804, 140764061, 167934734],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2991456, 2991456, 1838628, 2230868, 2213402, 3466093, 3466093, 3466093, 2213402, 3466093, 3466093, 3466093, 2213402, 3720163, 6045323, 3909095, 3793465, 2758264, 2272872]⟩,
⟨66114,93836647315,27927211246,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 87963072, 87963072, 202924353, 202924353, 129717639, 85577772, 85577772, 85577772, 129717639, 85577772, 85577772, 85577772, 129717639, 85577772, 51483320, 92256187, 100506569, 138942355, 166688442],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4526376, 4526376, 1838628, 1838628, 3000901, 4659347, 4659347, 4659347, 3000901, 4659347, 4659347, 4659347, 3000901, 4659347, 7876687, 4309488, 3940524, 2798278, 2293632]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_2_0 lg mn ≤ 103787162474714078 := by decide +kernel
theorem cert : Cert pk1_30_26_2_0 ![5000000000000,1490000000000,0,0] 103787162474714078 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_2_0 103787162474714078 ≤ 106205157665080632 := by decide +kernel
end pk1_30_26_2_0_v

namespace pk1_30_26_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,25084952060,0,293818893],
![0,0,0,0],
![162706431695,55806802163,2214318466,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1158193489],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11606573314,0,284211943],
![0,0,0,0],
![496008995722,412330173168,59715356599,1840097791],
![4024617246580,0,0,0],
![40662721810058,0,0,0],
![0,1069154257594,70636176492,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416706506,108306396042,31514293277,378136459]
  | some i => match i.val with
    | 1 => ![448961412436,133525470175,16506596875,402054322]
    | 3 => ![414257559585,123331363792,18813273281,437450760]
    | 4 => ![414257559585,133525470175,16506596875,437450760]
    | 5 => ![1065815801736,96834166012,16819776727,587973664]
    | 7 => ![1158822202278,96841355076,16825629923,519071218]
    | 9 => ![1046388546821,94977104764,17785402552,603257702]
    | 10 => ![1158419075559,96834166012,16819776727,519275155]
    | 12 => ![1003619624609,96183991249,17359052130,636906172]
    | 13 => ![1179812612625,97218071984,21035877181,508473790]
    | 15 => ![3068054252886,96834166012,16819776727,519275155]
    | 16 => ![3442539031319,143104672409,49784918922,332400310]
    | 17 => ![2754709575996,96834166012,16819776727,519275155]
    | 18 => ![2732066716371,128671203531,44023293630,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133503124797,16502852485,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 81118348, 87134580, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 4071810, 4071810, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 4924634, 4568231, 2830838, 2311701]⟩,
⟨67524,123310664837,18809156346,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80608395, 89697061, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4954970, 4438775, 2833107, 2311701]⟩,
⟨67524,133503124797,16502852485,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80608395, 87134580, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4954970, 4568231, 2833107, 2311701]⟩,
⟨52162,96817746550,16816038223,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 86121740, 87482490, 138473479, 165951571],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 3053291, 3053291, 4303575, 6463227, 6463227, 6463227, 4303575, 6463227, 6463227, 6463227, 4303575, 6918699, 8977057, 4626987, 4550655, 2808577, 2305906]⟩,
⟨53724,96824934454,16821886296,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 87488414, 87488993, 138750305, 165958073],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 3052192, 3052192, 4041219, 6461256, 6461256, 6461256, 4013377, 6461256, 6461256, 6461256, 4013377, 6916629, 8533499, 4550356, 4550326, 2802497, 2305797]⟩,
⟨51492,94960985231,17781511062,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65560191, 65560191, 65560191, 91034230, 65560191, 65560191, 65560191, 91034230, 61336986, 44821994, 85836266, 88555202, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 3026356, 3026356, 4371221, 6138183, 6138183, 6138183, 4371221, 6138183, 6138183, 6138183, 4371221, 6577190, 9076017, 4643969, 4496462, 2809847, 2299634]⟩,
⟨54930,96817746550,16816036759,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 87482490, 87482490, 138749105, 165951571],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 4014551, 6463227, 6463227, 6463227, 4014551, 6918699, 8535383, 4550655, 4550655, 2802523, 2305906]⟩,
⟨51440,96167676796,17355222151,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 85207801, 88081570, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 3143053, 3143053, 4520144, 6281698, 6281698, 6281698, 4520144, 6281698, 6281698, 6281698, 4520144, 6727975, 9296809, 4681356, 4520389, 2812643, 2301084]⟩,
⟨59598,97201590519,21031417710,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 87796856, 92166146, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2738100, 2738100, 3952204, 5256938, 5256938, 5256938, 3952204, 5256938, 5256938, 5256938, 3952204, 5632690, 8439182, 4534773, 4314037, 2801124, 2295108]⟩,
⟨49350,96817746550,16816050154,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 94698049, 87482490, 87482490, 144432973, 165951571],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 4186125, 4550655, 4550655, 2677676, 2305906]⟩,
⟨29424,143080779919,49775954030,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 121046288, 124103384, 145547595, 171207314],[1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3795480, 3240220, 3154604, 2653193, 2221797]⟩,
⟨50208,96817746550,16816042831,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 86967597, 87482490, 87482490, 143500329, 165951571],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 4576667, 4550655, 4550655, 2698161, 2305906]⟩,
⟨47855,128649642152,44015175706,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 196003136, 196003136, 202924353, 202924353, 202924353, 151569523, 151569523, 151569523, 202924353, 151569523, 151569523, 151569523, 202924353, 141805839, 86408978, 110606315, 117702809, 143432934, 169760602],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1922242, 1922242, 1838628, 1838628, 1838628, 2545467, 2545467, 2545467, 1838628, 2545467, 2545467, 2545467, 1838628, 2735381, 4609899, 3563529, 3333856, 2699642, 2242459]⟩,
⟨75098,108288123730,31508041780,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 178763593, 178763593, 126462980, 108202901, 108202901, 108202901, 126462980, 108202901, 108202901, 108202901, 126462980, 103442051, 57503469, 93389609, 103806592, 139945617, 167374808],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3402587, 3402587, 2130511, 2130511, 3088522, 3647115, 3647115, 3647115, 3088522, 3647115, 3647115, 3647115, 3088522, 3816403, 7030913, 4252228, 3800989, 2776241, 2282199]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_8_0 lg mn ≤ 111327400450595763 := by decide +kernel
theorem cert : Cert pk1_30_26_8_0 ![5000000000000,1490000000000,0,0] 111327400450595763 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_8_0 111327400450595763 ≤ 113845947264453527 := by decide +kernel
end pk1_30_26_8_0_v

namespace pk1_30_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,25084952060,0,293818893],
![0,0,0,0],
![932676829249,101998131252,5958735414,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,823199639],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129891,0,237517303],
![0,0,0,0],
![0,422837942718,68423443504,1641867528],
![6049180484046,0,0,0],
![39840303583257,0,0,0],
![0,994679913458,62011904648,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416719886,108306396042,31514293277,378136459]
  | some i => match i.val with
    | 1 => ![448961423511,133111450256,16600279478,402054099]
    | 3 => ![414257560091,122948097441,18899996798,437450760]
    | 4 => ![414257560091,133111450256,16600279478,437450760]
    | 5 => ![1065815813027,96834485791,16819776781,566135063]
    | 7 => ![1158822202698,96841355076,16825629924,519071969]
    | 9 => ![1046388546821,94976839069,17793027709,578059888]
    | 10 => ![1158419075559,96834485791,16819776781,519275408]
    | 12 => ![1003619624609,96183991249,17359052468,604312031]
    | 13 => ![1179812605040,97218071984,21035877305,509264583]
    | 15 => ![2480748174163,96834485791,16819776781,519275408]
    | 16 => ![3479724263884,128671203531,46040511491,332400310]
    | 17 => ![2480748174163,96834485791,16819776781,519275408]
    | 18 => ![2909031609538,128671203531,39481073185,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133089171744,16596519958,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 151373602, 151373602, 116261147, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 101072092, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2548730, 2548730, 3374231, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4131125, 3916612, 2734334, 2239129]⟩,
⟨67524,122927460387,18895865857,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 166804981, 166804981, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 103626842, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2291691, 2291691, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 3808589, 2736602, 2239129]⟩,
⟨67524,133089171744,16596519958,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 151373602, 151373602, 116261147, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 101072092, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2548730, 2548730, 3374231, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 3916612, 2736602, 2239129]⟩,
⟨52162,96818066277,16816038277,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 100179363, 101315931, 142866985, 170204344],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7785783, 3954359, 3906301, 2712073, 2235068]⟩,
⟨53724,96824934454,16821886297,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152885732, 146945235, 117422524, 74688386, 74688386, 74688386, 140617097, 74688386, 74688386, 74688386, 140617097, 69877170, 54354662, 101321279, 101322433, 143143811, 170210846],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2523543, 2622493, 3341706, 5363359, 5363359, 5363359, 2761492, 5363359, 5363359, 5363359, 2761492, 5746447, 7450030, 3906075, 3906026, 2705992, 2234959]⟩,
⟨51492,94960719580,17789134988,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159377086, 159377086, 122408152, 77859572, 77859572, 77859572, 144103467, 77859572, 77859572, 77859572, 144103467, 72844078, 51580834, 99940837, 102397113, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2415417, 2415417, 3202080, 5143180, 5143180, 5143180, 2684913, 5143180, 5143180, 5143180, 2684913, 5510210, 7861319, 3964444, 3860586, 2713343, 2228108]⟩,
⟨54930,96818066277,16816036813,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54344716, 101315931, 101315931, 143142611, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7451450, 3906301, 3906301, 2706019, 2235068]⟩,
⟨51440,96167676796,17355222489,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 156465059, 156465059, 120171595, 76436975, 76436975, 76436975, 141155671, 76436975, 76436975, 76436975, 141155671, 71513121, 50525691, 99415727, 101915011, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2463922, 2463922, 3264717, 5241610, 5241610, 5241610, 2749662, 5241610, 5241610, 5241610, 2749662, 5616186, 8027610, 3986648, 3880970, 2716139, 2229160]⟩,
⟨59598,97201590519,21031417834,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181136993, 170456466, 139120658, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82789557, 54872511, 101578995, 105999586, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2101838, 2230868, 2794362, 4765000, 4765000, 4765000, 2516650, 4765000, 4765000, 4765000, 2516650, 4825215, 7376094, 3895178, 3723742, 2704620, 2224825]⟩,
⟨49350,96818066277,16816050208,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 86967597, 101315931, 101315931, 147078412, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 4576667, 3906301, 3906301, 2620275, 2235068]⟩,
⟨29424,128649642152,46032151349,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 111613107, 129816904, 133777171, 150051780, 175639878],[1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3528514, 2998720, 2911732, 2570748, 2168248]⟩,
⟨50208,96818066277,16816042885,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 86967597, 101315931, 101315931, 147078412, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 4576667, 3906301, 3906301, 2620275, 2235068]⟩,
⟨47855,128649642152,39473688863,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 148954245, 148954245, 148954245, 202924353, 148954245, 148954245, 148954245, 202924353, 139359033, 97533678, 122810040, 126490308, 148353161, 174477795],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2589029, 2589029, 2589029, 1838628, 2589029, 2589029, 2589029, 1838628, 2789126, 4066226, 3190825, 3087757, 2599041, 2182287]⟩,
⟨75098,108288123730,31508041780,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 202924353, 170456466, 98141933, 98141933, 98141933, 170456466, 98141933, 98141933, 98141933, 170456466, 98141933, 64262309, 106251985, 117640032, 144339123, 171731653],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3402587, 3402587, 1838628, 1838628, 2230868, 4040508, 4040508, 4040508, 2230868, 4040508, 4040508, 4040508, 2230868, 4040508, 6271458, 3714964, 3335615, 2679737, 2215463]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_0_0 lg mn ≤ 115249663104932148 := by decide +kernel
theorem cert : Cert pk1_30_2_0_0 ![5000000000000,1490000000000,0,0] 115249663104932148 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_0_0 115249663104932148 ≤ 117768209918789912 := by decide +kernel
end pk1_30_2_0_0_v

namespace pk1_30_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![78394717740,0,0,540665284],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![250855107343,35210505816,0,303986019],
![0,0,0,0],
![991486786094,102315894034,4939026057,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,758226573],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,237517303],
![0,0,0,0],
![0,421114380571,66303106314,1731504598],
![6049180484046,0,0,0],
![39840303583257,0,0,0],
![0,993683010794,64922431145,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890680370,94875505876,27730656649,452921116]
  | some i => match i.val with
    | 1 => ![448961423511,132097111269,16829799222,402054099]
    | 3 => ![414257560091,122009103971,19112468004,437450700]
    | 4 => ![414257560091,130341055445,17227151715,437450700]
    | 5 => ![763108798377,90351806924,16829799328,665732161]
    | 7 => ![822433962059,89337071912,17839485931,574080829]
    | 9 => ![749842169423,90314558797,16829799328,665732161]
    | 10 => ![822623070665,87395307216,18297583550,573931944]
    | 12 => ![725617728953,91521071691,16829799328,665732161]
    | 13 => ![850192756070,87244551285,23143888531,554621258]
    | 15 => ![2016737535674,86390815838,17839485931,574080829]
    | 16 => ![3412467179179,124541641641,47060220848,332400310]
    | 17 => ![2103325581039,86390815838,17839485931,574080829]
    | 18 => ![1823223009487,110117336043,30296050072,332400310]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132074996581,16826002633,140361184,2767113,103142248,3829079,[65775288, 65775288, 65775288, 65775288, 65775288, 65775288, 53637224, 53637224, 146071353, 146071353, 112188789, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 97838795, 141853527, 169960505],[6118654, 6118654, 6118654, 6118654, 6118654, 6118654, 7552461, 7552461, 2641688, 2641688, 3508493, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4131125, 4053325, 2734334, 2239129]⟩,
⟨67524,121988618571,19108302747,129511539,3005428,95169554,4166189,[61446799, 61446799, 61446799, 61446799, 61446799, 61446799, 51245306, 51245306, 161388332, 161388332, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 100374606, 141750234, 169960505],[6564526, 6564526, 6564526, 6564526, 6564526, 6564526, 7914198, 7914198, 2381915, 2381915, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 3946103, 2736602, 2239129]⟩,
⟨67524,130319224372,17223290951,129511539,3005428,95169554,4166189,[61446799, 61446799, 61446799, 61446799, 61446799, 61446799, 51245306, 51245306, 148737635, 148737635, 114236603, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 98280213, 141750234, 169960505],[6564526, 6564526, 6564526, 6564526, 6564526, 6564526, 7914198, 7914198, 2592637, 2592637, 3437274, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 4034661, 2736602, 2239129]⟩,
⟨52162,90336434412,16826059205,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69886175, 69886175, 146071353, 146071353, 112188789, 71359387, 71359387, 71359387, 134349538, 71359387, 71359387, 71359387, 134349538, 66762616, 49476015, 97838795, 97838795, 142555225, 169960505],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5745730, 5745730, 2641688, 2641688, 3508493, 5628427, 5628427, 5628427, 2899160, 5628427, 5628427, 5628427, 2899160, 6029015, 8203280, 4053325, 4053325, 2718921, 2239129]⟩,
⟨53724,89321863287,17835578559,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73975077, 73975077, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 50939609, 98960453, 98960453, 142731801, 170632029],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5420156, 5420156, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7962376, 4005898, 4005898, 2715042, 2228747]⟩,
⟨51492,90299192301,16826062176,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68971792, 68971792, 146071353, 146071353, 112188789, 71359387, 71359387, 71359387, 134349538, 71359387, 71359387, 71359387, 134349538, 66762616, 49148718, 97838795, 97838795, 142515738, 169960505],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5828445, 5828445, 2641688, 2641688, 3508493, 5628427, 5628427, 5628427, 2899160, 5628427, 5628427, 5628427, 2899160, 6029015, 8259955, 4053325, 4053325, 2719788, 2239129]⟩,
⟨54930,87380412200,18293604905,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73988125, 73988125, 155920360, 155920360, 119753232, 76170869, 76170869, 76170869, 142325100, 76170869, 76170869, 76170869, 142325100, 71264156, 50944280, 99469353, 99469353, 142732364, 170632414],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5419117, 5419117, 2472995, 2472995, 3276433, 5260022, 5260022, 5260022, 2723975, 5260022, 5260022, 5260022, 2723975, 5636010, 7961640, 3984380, 3984380, 2715030, 2228742]⟩,
⟨51440,91505510333,16826054827,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67302147, 67302147, 146071353, 146071353, 112188789, 71359387, 71359387, 71359387, 134349538, 71359387, 71359387, 71359387, 134349538, 66762616, 48551080, 97838795, 97838795, 142443636, 169960505],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5980031, 5980031, 2641688, 2641688, 3508493, 5628427, 5628427, 5628427, 2899160, 5628427, 5628427, 5628427, 2899160, 6029015, 8363441, 4053325, 4053325, 2721372, 2239129]⟩,
⟨59598,87229680617,23139088601,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75888331, 75888331, 188439641, 188439641, 144225305, 78841282, 78841282, 78841282, 144225305, 78841282, 78841282, 78841282, 144225305, 78841282, 51624445, 99962541, 104853101, 142814423, 170688553],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5279571, 5279571, 2013616, 2013616, 2682237, 5075255, 5075255, 5075255, 2682237, 5075255, 5075255, 5075255, 2682237, 5075255, 7854446, 3963527, 3763615, 2713227, 2228064]⟩,
⟨49350,86376083054,17835594667,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 110099020, 110099020, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 80404006, 98960453, 98960453, 146286545, 171082163],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 3581171, 3581171, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 4967129, 4005898, 4005898, 2636961, 2223309]⟩,
⟨29424,124520747217,47051696015,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476141, 114837735, 131421694, 131421694, 150440816, 175906031],[1838628, 1838628, 2230868, 1838628, 2230868, 1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 2413767, 3416367, 2963471, 2963471, 2564268, 2165033]⟩,
⟨50208,86376083054,17835587345,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 110099020, 110099020, 146945235, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 82540199, 98960453, 98960453, 146544267, 171082163],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 3581171, 3581171, 2622493, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 4840049, 4005898, 4005898, 2631301, 2223309]⟩,
⟨47855,110098771251,30290149199,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 142953208, 142953208, 202924353, 202924353, 181589106, 115502539, 115502539, 115502539, 202924353, 115502539, 115502539, 115502539, 202924353, 108062192, 75629852, 111909234, 112798419, 145710565, 172669904],[2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2710179, 2710179, 1838628, 1838628, 2096376, 3395476, 3395476, 3395476, 1838628, 3395476, 3395476, 3395476, 1838628, 3652009, 5297455, 3518215, 3487291, 2649613, 2204128]⟩,
⟨66114,94859402753,27725063404,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88135926, 88135926, 202924353, 219217403, 156472900, 85536474, 85536474, 85536474, 156472900, 85536474, 85536474, 85536474, 156472900, 85536474, 56008386, 102144283, 109948530, 143343325, 171050394],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4517643, 4517643, 1838628, 1704423, 2463791, 4661804, 4661804, 4661804, 2463791, 4661804, 4661804, 4661804, 2463791, 4661804, 7223299, 3871276, 3586405, 2701610, 2223693]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_2_0 lg mn ≤ 106514124158451609 := by decide +kernel
theorem cert : Cert pk1_30_2_2_0 ![5000000000000,1490000000000,0,0] 106514124158451609 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_2_0 106514124158451609 ≤ 108932119348818163 := by decide +kernel
end pk1_30_2_2_0_v

namespace pk1_30_30_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10087869066,0,257100261],
![0,0,0,0],
![571905965303,99241598481,3317747362,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1083265387],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7927224057,0,268639112],
![0,0,0,0],
![291562314172,384325548533,62050258292,1793646302],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1070344060354,67573112328,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416720947,108306396042,31514293416,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,135183919475,16131330223,402054099]
    | 3 => ![414257556758,124866622801,18465881535,437450702]
    | 4 => ![414257556758,135183919475,16131330223,437450702]
    | 5 => ![1065815776994,96996241066,16790270498,581145614]
    | 7 => ![1158822198280,96841355076,16825630116,519071218]
    | 9 => ![1046388546821,97033562572,17793027677,594126110]
    | 10 => ![1158419071356,96834488576,16819776594,519274918]
    | 12 => ![1003619624609,97477721186,17359052168,622700304]
    | 13 => ![1179812627805,97218071984,21035877324,508473790]
    | 15 => ![3349487831028,96834488576,16819776594,519274918]
    | 16 => ![3349487831028,132723471802,48681495066,332400310]
    | 17 => ![2975003064177,96834488576,16819776594,519274918]
    | 18 => ![2770281228903,132723471802,43042428426,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135161306244,16127646442,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 100233638, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 84937980, 90537330, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6740324, 6740324, 3090670, 3090670, 3952064, 6848341, 6848341, 6848341, 3683024, 6848341, 6848341, 6848341, 3683024, 6848341, 10403645, 4697407, 4396325, 2830838, 2311701]⟩,
⟨67524,124845675890,18461820706,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 93130777, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 3185361, 3185361, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4727744, 4265304, 2833107, 2311701]⟩,
⟨67524,135161306244,16127646442,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 100233638, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 90537330, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 3185361, 3185361, 3952064, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4727744, 4396325, 2833107, 2311701]⟩,
⟨52162,96979795428,16786536759,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 134927122, 134927122, 103629584, 65915178, 65915178, 65915178, 124099626, 65915178, 65915178, 65915178, 124099626, 61669108, 47596927, 89941372, 91269345, 138473479, 166335675],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4521860, 4521860, 2886473, 2886473, 3808473, 6105953, 6105953, 6105953, 3154710, 6105953, 6105953, 6105953, 3154710, 6538890, 8533290, 4426432, 4359343, 2808577, 2299508]⟩,
⟨53724,96824934454,16821886489,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 94785847, 94785847, 135164388, 135164388, 103811814, 66031088, 66031088, 66031088, 124317851, 66031088, 66031088, 66031088, 124317851, 61777552, 49891467, 91308047, 91308626, 138750305, 166374956],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4182413, 4182413, 2881262, 2881262, 3800768, 6095430, 6095430, 6095430, 3148598, 6095430, 6095430, 6095430, 3148598, 6526611, 8131341, 4357388, 4357359, 2802497, 2298853]⟩,
⟨51492,97017110907,17789134956,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 141655742, 141655742, 108797442, 69202274, 69202274, 69202274, 130288295, 69202274, 69202274, 69202274, 130288295, 64744459, 47117639, 89655899, 92383305, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4607610, 4607610, 2738678, 2738678, 3626438, 5807520, 5807520, 5807520, 2988366, 5807520, 5807520, 5807520, 2988366, 6221948, 8624091, 4440854, 4303066, 2809847, 2299634]⟩,
⟨54930,96818069062,16816036626,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49881522, 91302123, 91302123, 138749105, 166368453],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4186125, 4186125, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 8133063, 4357687, 4357687, 2802523, 2298962]⟩,
⟨51440,97461197785,17355222189,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 138743715, 138743715, 106560885, 67779677, 67779677, 67779677, 127609948, 67779677, 67779677, 67779677, 127609948, 63413502, 46062496, 89027434, 91901203, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4817806, 4817806, 2802641, 2802641, 3704221, 5936677, 5936677, 5936677, 3056401, 5936677, 5936677, 5936677, 3056401, 6358620, 8823987, 4472604, 4327422, 2812643, 2301084]⟩,
⟨59598,97201590519,21031417853,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 163415649, 163415649, 125509947, 79651707, 79651707, 79651707, 144718373, 79651707, 79651707, 79651707, 144718373, 74689938, 50409317, 91616489, 95985779, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4068906, 4068906, 2348146, 2348146, 3115213, 5019181, 5019181, 5019181, 2671407, 5019181, 5019181, 5019181, 2671407, 5363236, 8045950, 4341806, 4131676, 2801124, 2295108]⟩,
⟨49350,96818069062,16816050021,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 103936881, 91302123, 91302123, 145270636, 166368453],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4186125, 4186125, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 3795480, 4357687, 4357687, 2659276, 2298962]⟩,
⟨29424,132701255951,48672708386,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 103936881, 123498588, 126697226, 145270636, 171017837],[2230868, 2230868, 1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3795480, 3171542, 3081962, 2659276, 2224086]⟩,
⟨50208,96818069062,16816042698,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 94698049, 91302123, 91302123, 144156014, 166368453],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4186125, 4186125, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 4186125, 4357687, 4357687, 2683759, 2298962]⟩,
⟨47855,132701255951,43034468919,0,0,0,0,[211799686, 202924353, 211799686, 202924353, 202924353, 211799686, 202924353, 202924353, 202924353, 202924353, 202924353, 151971278, 151971278, 151971278, 202924353, 151971278, 151971278, 151971278, 202924353, 142181717, 89647404, 114987487, 120432801, 143546676, 169838417],[1765522, 1838628, 1765522, 1838628, 1838628, 1765522, 1838628, 1838628, 1838628, 1838628, 1838628, 2538775, 2538775, 2538775, 1838628, 2538775, 2538775, 2538775, 1838628, 2727125, 4441284, 3411159, 3257401, 2697143, 2241163]⟩,
⟨75098,108288123730,31508041919,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 202924353, 202924353, 176162012, 96958007, 96958007, 96958007, 176162012, 96958007, 96958007, 96958007, 176162012, 96958007, 59799114, 97209242, 107626225, 139945617, 167374808],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3019881, 3019881, 1838628, 1838628, 2161940, 4090567, 4090567, 4090567, 2161940, 4090567, 4090567, 4090567, 2161940, 4090567, 6754533, 4079944, 3667171, 2776241, 2282199]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_0_0 lg mn ≤ 112056417039590807 := by decide +kernel
theorem cert : Cert pk1_30_30_0_0 ![5000000000000,1490000000000,0,0] 112056417039590807 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_0_0 112056417039590807 ≤ 114574963853448571 := by decide +kernel
end pk1_30_30_0_0_v

namespace pk1_30_30_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84382371878,14367664044,0,403872105],
![0,0,0,0],
![325881937026,69523022533,2535186754,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1050139967],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11871385717,0,293524650],
![0,0,0,0],
![562932078667,408914164306,59744031565,1819229799],
![4095024174521,0,0,0],
![40592314882116,0,0,0],
![0,1069926447514,71456135519,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890520206,95496075281,27608013254,452920975]
  | some i => match i.val with
    | 1 => ![448961411439,138693958761,15337094331,402054099]
    | 3 => ![414257582595,128115934936,17730641843,437450751]
    | 4 => ![414257582595,138693958761,15337094331,437450751]
    | 5 => ![763108762300,97194994563,15471312573,640714525]
    | 7 => ![822433812930,97833161379,15984987837,574080879]
    | 9 => ![749842141199,97171933894,15475540169,640110983]
    | 10 => ![822623077762,94844623902,16616456050,573932123]
    | 12 => ![725617692875,98664330257,15338089922,659731480]
    | 13 => ![850192850270,94290684634,21654601438,554621258]
    | 15 => ![2472175408121,94247303261,16305131456,537169955]
    | 16 => ![3239759722932,140105740057,49464050681,332400310]
    | 17 => ![2033191855537,94247303261,16305131456,537169955]
    | 18 => ![1650267271264,124541641641,34533493881,332400310]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138670778633,15333538824,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 82152936, 86223689, 137460021, 165603660],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 8088244, 8088244, 3371870, 3371870, 5198245, 7356586, 7356586, 7356586, 5198245, 7356586, 7356586, 7356586, 5198245, 7699521, 11065507, 4863087, 4620922, 2830838, 2311701]⟩,
⟨67524,128094463237,17726699761,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 81642984, 88882675, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 8594488, 8594488, 3514469, 3514469, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 4893424, 4479918, 2833107, 2311701]⟩,
⟨67524,138670778633,15333538824,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 81642984, 86223689, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 8594488, 8594488, 3514469, 3514469, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 4893424, 4620922, 2833107, 2311701]⟩,
⟨52162,97178516825,15467791856,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 120825697, 120825697, 92799096, 59026294, 59026294, 59026294, 96938308, 59026294, 59026294, 59026294, 96938308, 55223984, 42835987, 85687948, 86372792, 138176053, 165752762],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5735429, 5735429, 3246398, 3246398, 4282060, 6843652, 6843652, 6843652, 4091400, 6843652, 6843652, 6843652, 4091400, 7325913, 9505535, 4652792, 4612052, 2815110, 2309217]⟩,
⟨53724,97816580572,15981379979,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74916687, 74916687, 124272520, 124272520, 95446399, 60710152, 60710152, 60710152, 101839450, 60710152, 60710152, 60710152, 101839450, 56799373, 44299582, 86559695, 86943432, 138352629, 166284990],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5346799, 5346799, 3149868, 3149868, 4154483, 6649474, 6649474, 6649474, 3884165, 6649474, 6649474, 6649474, 3884165, 7121515, 9183881, 4600933, 4578105, 2811232, 2300352]⟩,
⟨51492,97155459880,15472021739,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 120854065, 120854065, 92820885, 59040153, 59040153, 59040153, 95842287, 59040153, 59040153, 59040153, 95842287, 55236950, 42508690, 85493004, 86377488, 138136566, 165757459],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5833190, 5833190, 3245604, 3245604, 4280960, 6842054, 6842054, 6842054, 4137743, 6842054, 6842054, 6842054, 4137743, 7324062, 9578924, 4664390, 4611772, 2815977, 2309139]⟩,
⟨54930,94828525767,16612748920,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 128509746, 128509746, 98700763, 62780141, 62780141, 62780141, 101855090, 62780141, 62780141, 62780141, 101855090, 58736019, 44304252, 86562477, 87644929, 138353192, 166285375],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5345717, 5345717, 3031201, 3031201, 4016879, 6423658, 6423658, 6423658, 3883504, 6423658, 6423658, 6423658, 3883504, 6877126, 9182917, 4600768, 4542449, 2811219, 2300346]⟩,
⟨51440,98647615210,15334586343,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 119931757, 119931757, 92112514, 58589583, 58589583, 58589583, 93840977, 58589583, 58589583, 58589583, 93840977, 54815405, 41911053, 85137039, 86224795, 138064464, 165604766],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 6014888, 6014888, 3271433, 3271433, 4316746, 6894013, 6894013, 6894013, 4229425, 6894013, 6894013, 6894013, 4229425, 7384248, 9718129, 4685566, 4620856, 2817561, 2311682]⟩,
⟨59598,94274675964,21650042039,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 157212411, 157212411, 104132762, 74331407, 74331407, 74331407, 104132762, 74331407, 74331407, 74331407, 104132762, 71086117, 44984417, 86967597, 93241792, 138435251, 166341515],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5188124, 5188124, 2451473, 2451473, 3788667, 5391783, 5391783, 5391783, 3788667, 5391783, 5391783, 5391783, 3788667, 5650186, 9042481, 4576667, 4259695, 2809417, 2299410]⟩,
⟨49350,94231301597,16301488001,0,0,0,0,[109409315, 109409315, 109409315, 109409315, 109409315, 109409315, 100629530, 100629530, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 84999983, 87299079, 87299079, 143262945, 166679050],[3605158, 3605158, 3605158, 3605158, 3605158, 3605158, 3935324, 3935324, 3089706, 3089706, 4084720, 6528455, 6528455, 6528455, 3373820, 6528455, 6528455, 6528455, 3373820, 6995172, 4693719, 4559921, 4559921, 2703375, 2293788]⟩,
⟨29424,140082331915,49455137612,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 122080876, 124135239, 145547595, 171207314],[1838628, 2230868, 1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 2413767, 3795480, 3211246, 3153712, 2653193, 2221797]⟩,
⟨50208,94231301597,16301480679,0,0,0,0,[109409315, 109409315, 109409315, 109409315, 109409315, 109409315, 100629530, 100629530, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 74169918, 87299079, 87299079, 141956348, 166679050],[3605158, 3605158, 3605158, 3605158, 3605158, 3605158, 3935324, 3935324, 3089706, 3089706, 4084720, 6528455, 6528455, 6528455, 3373820, 6528455, 6528455, 6528455, 3373820, 6995172, 5404642, 4559921, 4559921, 2732075, 2293788]⟩,
⟨47855,124520747217,34526908630,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 143308220, 143308220, 248735203, 202924353, 170230983, 121513233, 121513233, 121513233, 170230983, 121513233, 121513233, 121513233, 170230983, 113685691, 64722874, 98724221, 107548921, 140816605, 167970681],[1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2702381, 2702381, 1461286, 1838628, 2234624, 3227143, 3227143, 3227143, 2234624, 3227143, 3227143, 3227143, 2234624, 3456433, 6224164, 4015887, 3669859, 2757110, 2272274]⟩,
⟨66114,95479871931,27602439817,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 91890515, 91890515, 179376035, 179376035, 118813278, 84810563, 84810563, 84810563, 118813278, 84810563, 84810563, 84810563, 118813278, 81107755, 49368359, 89578761, 99855422, 138964153, 166703355],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4327962, 4327962, 2123112, 2123112, 3302757, 4704987, 4704987, 4704987, 3302757, 4704987, 4704987, 4704987, 3302757, 4925264, 8221922, 4444751, 3968056, 2797799, 2293383]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_10_0 lg mn ≤ 102202216371696112 := by decide +kernel
theorem cert : Cert pk1_30_30_10_0 ![5000000000000,1490000000000,0,0] 102202216371696112 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_10_0 102202216371696112 ≤ 104620211562062666 := by decide +kernel
end pk1_30_30_10_0_v

namespace pk1_30_30_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116277511],
![0,0,0,0],
![132072214288,86414197290,489163247,230402760],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1314805921],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13138870368,0,314561465],
![0,0,0,0],
![638344864895,406187800760,61440511818,1600274459],
![4024617246580,0,0,0],
![40662721810058,0,0,0],
![0,1069118167998,70579062328,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416705767,112780174175,30634014891,378136459]
  | some i => match i.val with
    | 1 => ![448961412436,133273060320,16563711056,402054322]
    | 3 => ![414257557146,123097703045,18866144947,437450885]
    | 4 => ![414257557146,133273060320,16563711056,437450885]
    | 5 => ![1065815801736,96716585490,16738494681,587973664]
    | 7 => ![1158822197734,96841356652,16825629915,519071219]
    | 9 => ![1046388546821,94976681499,17793027918,605423616]
    | 10 => ![1158419071356,96834123262,16819776709,519275155]
    | 12 => ![1003619624609,94530255408,17359052167,669137020]
    | 13 => ![1179812612625,97218073207,21035877249,508473790]
    | 15 => ![3068054252886,96716585490,16738494681,523380844]
    | 16 => ![3442539031319,137582229342,51510074073,273956488]
    | 17 => ![3068054252886,96716585490,16738494681,523380844]
    | 18 => ![2647547438009,127568117663,44337769994,278716613]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133250755708,16559957442,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 83534094, 83534094, 87884462, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 81118348, 87198028, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 5192496, 5192496, 4780923, 4780923, 4530347, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 4924634, 4565026, 2830838, 2311701]⟩,
⟨67524,123077041828,18862019472,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 80608395, 89755796, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 5461516, 5461516, 4984499, 4984499, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4954970, 4435808, 2833107, 2311701]⟩,
⟨67524,133250755708,16559957442,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46213459, 36044806, 80608395, 87198028, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 5461516, 5461516, 4984499, 4984499, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8795387, 11332644, 4954970, 4565026, 2833107, 2311701]⟩,
⟨52162,96700185018,16734769305,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 45301282, 86121740, 87392194, 138473479, 165797827],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 3948497, 3948497, 3392759, 3392759, 4484840, 7163486, 7163486, 7163486, 3712493, 7163486, 7163486, 7163486, 3712493, 7666946, 8977057, 4626987, 4555217, 2808577, 2308467]⟩,
⟨53724,96824936029,16821886288,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100947072, 100954150, 116184252, 116184252, 89234301, 56758841, 56758841, 56758841, 106860829, 56758841, 56758841, 56758841, 106860829, 53102595, 47595822, 87488414, 87488993, 138750305, 165894625],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 3921898, 3921599, 3376385, 3376385, 4462154, 7126731, 7126731, 7126731, 3693790, 7126731, 7126731, 7126731, 3693790, 7628792, 8533499, 4550356, 4550326, 2802497, 2306854]⟩,
⟨51492,94960562035,17789135197,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 114815244, 114815244, 94219929, 59930028, 59930028, 59930028, 112831273, 59930028, 59930028, 59930028, 112831273, 56069502, 44821994, 85836266, 88563673, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4454937, 4454937, 3417149, 3417149, 4210280, 6739436, 6739436, 6739436, 3486148, 6739436, 6739436, 6739436, 3486148, 7215435, 9076017, 4643969, 4496034, 2809847, 2299634]⟩,
⟨54930,96817703807,16816036741,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 116144976, 116144976, 89204135, 56739654, 56739654, 56739654, 106824705, 56739654, 56739654, 56739654, 106824705, 53084643, 47585877, 87482490, 87482490, 138749105, 165888123],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3923154, 3923154, 3377485, 3377485, 4463678, 7129200, 7129200, 7129200, 3695046, 7129200, 7129200, 7129200, 3695046, 7631355, 8535383, 4550655, 4550655, 2802523, 2306963]⟩,
⟨51440,94514208045,17355222188,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 110648344, 110648344, 91983371, 58507431, 58507431, 58507431, 110152926, 58507431, 58507431, 58507431, 110152926, 54738545, 43766851, 85207801, 88081570, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4848229, 4848229, 3562067, 3562067, 4323271, 6903486, 6903486, 6903486, 3579297, 6903486, 6903486, 6903486, 3579297, 7395221, 9296809, 4681356, 4520389, 2812643, 2301084]⟩,
⟨59598,97201591742,21031417778,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 127814516, 127814516, 110932434, 70560277, 70560277, 70560277, 132845014, 70560277, 70560277, 70560277, 132845014, 66014981, 48113672, 87796856, 92166146, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 3840599, 3840599, 3050672, 3050672, 3552187, 5692055, 5692055, 5692055, 2932207, 5692055, 5692055, 5692055, 2932207, 6096892, 8439182, 4534773, 4314037, 2801124, 2295108]⟩,
⟨49350,96700185018,16734781235,0,0,0,0,[112222775, 112222775, 112222775, 112222775, 112222775, 112222775, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 94698049, 87392194, 87392194, 144432973, 165797827],[3507311, 3507311, 3507311, 3507311, 3507311, 3507311, 3948497, 3948497, 3392759, 3392759, 4484840, 7163486, 7163486, 7163486, 3712493, 7163486, 7163486, 7163486, 3712493, 7666946, 4186125, 4555217, 4555217, 2677676, 2308467]⟩,
⟨29424,137559228767,51500830557,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202380941, 170456466, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 121046288, 126019854, 145547595, 171207314],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1845193, 2230868, 2230868, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3795480, 3240220, 3100932, 2653193, 2221797]⟩,
⟨50208,96700185018,16734773913,0,0,0,0,[112222775, 112222775, 112222775, 112222775, 112222775, 112222775, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 94698049, 87392194, 87392194, 144432973, 165797827],[3507311, 3507311, 3507311, 3507311, 3507311, 3507311, 3948497, 3948497, 3392759, 3392759, 4484840, 7163486, 7163486, 7163486, 3712493, 7163486, 7163486, 7163486, 3712493, 7666946, 4186125, 4555217, 4555217, 2677676, 2308467]⟩,
⟨47855,127546734441,44329601280,0,0,0,0,[200279894, 200279894, 200279894, 200279894, 200279894, 200279894, 181542274, 181542274, 170456466, 202924353, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 202924353, 137479435, 84323821, 109364353, 118052160, 143181370, 169588498],[1870575, 1870575, 1870575, 1870575, 1870575, 1870575, 2096942, 2096942, 2230868, 1838628, 1838628, 2622493, 2622493, 2622493, 1838628, 2622493, 2622493, 2622493, 1838628, 2830411, 4733943, 3606722, 3324073, 2705167, 2245326]⟩,
⟨75098,112761179315,30627905565,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 148834124, 148834124, 164896072, 164896072, 160397858, 99809100, 99809100, 99809100, 170456466, 99809100, 99809100, 99809100, 180017393, 95451460, 57503469, 93389609, 102828693, 139945617, 167374808],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 2591030, 2591030, 2323487, 2323487, 2398414, 3970015, 3970015, 3970015, 2230868, 3970015, 3970015, 3970015, 2115364, 4154269, 7030913, 4252228, 3842337, 2776241, 2282199]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_12_0 lg mn ≤ 110513912292956978 := by decide +kernel
theorem cert : Cert pk1_30_30_12_0 ![5000000000000,1490000000000,0,0] 110513912292956978 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_12_0 110513912292956978 ≤ 113032459106814742 := by decide +kernel
end pk1_30_30_12_0_v
end
end Band78A1.Early80
