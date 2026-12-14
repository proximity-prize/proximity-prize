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

section Prof_pk1_30_30_14_0
def pk1_30_30_14_0 : Profile := ⟨HS223, ML471, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_14_0_seedTab (i : ℕ) : Mass := ML300.getD i (fun _ => 0)
private theorem pk1_30_30_14_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 0) i k = pk1_30_30_14_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_seedLimit_eq : pk1_30_30_14_0.seedLimit = (117952792025724701819 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0.history pk1_30_30_14_0_seedTab pk1_30_30_14_0_seedRun]; decide +kernel
private def pk1_30_30_14_0_pointTab (i : ℕ) : Mass := ML301.getD i (fun _ => 0)
private theorem pk1_30_30_14_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 2) i k = pk1_30_30_14_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 2) pk1_30_30_14_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_pointLimit_eq : pk1_30_30_14_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 2) (fun _ => pk1_30_30_14_0.initialMass) pk1_30_30_14_0_pointTab pk1_30_30_14_0_pointRun]; decide +kernel
theorem pk1_30_30_14_0_valid : pk1_30_30_14_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_14_0 W92 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_14_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_14_0

section Prof_pk1_30_30_16_0
def pk1_30_30_16_0 : Profile := ⟨HS224, ML472, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_30_16_0_seedTab (i : ℕ) : Mass := ML303.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 0) i k = pk1_30_30_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_seedLimit_eq : pk1_30_30_16_0.seedLimit = (19060886735154823247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0.history pk1_30_30_16_0_seedTab pk1_30_30_16_0_seedRun]; decide +kernel
private def pk1_30_30_16_0_pointTab (i : ℕ) : Mass := ML304.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 2) i k = pk1_30_30_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 2) pk1_30_30_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_pointLimit_eq : pk1_30_30_16_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 2) (fun _ => pk1_30_30_16_0.initialMass) pk1_30_30_16_0_pointTab pk1_30_30_16_0_pointRun]; decide +kernel
theorem pk1_30_30_16_0_valid : pk1_30_30_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_16_0 W156 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_16_0

section Prof_pk1_30_30_24_0
def pk1_30_30_24_0 : Profile := ⟨HS225, ML473, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_30_24_0_seedTab (i : ℕ) : Mass := ML474.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 0) i k = pk1_30_30_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_seedLimit_eq : pk1_30_30_24_0.seedLimit = (2655538858689249571 / 2686516875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0.history pk1_30_30_24_0_seedTab pk1_30_30_24_0_seedRun]; decide +kernel
private def pk1_30_30_24_0_pointTab (i : ℕ) : Mass := ML475.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 2) i k = pk1_30_30_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 2) pk1_30_30_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_pointLimit_eq : pk1_30_30_24_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 2) (fun _ => pk1_30_30_24_0.initialMass) pk1_30_30_24_0_pointTab pk1_30_30_24_0_pointRun]; decide +kernel
theorem pk1_30_30_24_0_valid : pk1_30_30_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_24_0 W157 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_24_0

section Prof_pk1_30_30_26_0
def pk1_30_30_26_0 : Profile := ⟨HS226, ML476, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_30_26_0_seedTab (i : ℕ) : Mass := ML310.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 0) i k = pk1_30_30_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_seedLimit_eq : pk1_30_30_26_0.seedLimit = (39793754189057037049 / 43435604835 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0.history pk1_30_30_26_0_seedTab pk1_30_30_26_0_seedRun]; decide +kernel
private def pk1_30_30_26_0_pointTab (i : ℕ) : Mass := ML311.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 2) i k = pk1_30_30_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 2) pk1_30_30_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_pointLimit_eq : pk1_30_30_26_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 2) (fun _ => pk1_30_30_26_0.initialMass) pk1_30_30_26_0_pointTab pk1_30_30_26_0_pointRun]; decide +kernel
theorem pk1_30_30_26_0_valid : pk1_30_30_26_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_26_0 W96 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_26_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_26_0

section Prof_pk1_30_30_28_0
def pk1_30_30_28_0 : Profile := ⟨HS227, ML477, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_30_28_0_seedTab (i : ℕ) : Mass := ML478.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 0) i k = pk1_30_30_28_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_seedLimit_eq : pk1_30_30_28_0.seedLimit = (2626032308222667571 / 2686516875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0.history pk1_30_30_28_0_seedTab pk1_30_30_28_0_seedRun]; decide +kernel
private def pk1_30_30_28_0_pointTab (i : ℕ) : Mass := ML479.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 2) i k = pk1_30_30_28_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 2) pk1_30_30_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_pointLimit_eq : pk1_30_30_28_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 2) (fun _ => pk1_30_30_28_0.initialMass) pk1_30_30_28_0_pointTab pk1_30_30_28_0_pointRun]; decide +kernel
theorem pk1_30_30_28_0_valid : pk1_30_30_28_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_28_0 W158 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_28_0

section Prof_pk1_30_30_2_0
def pk1_30_30_2_0 : Profile := ⟨HS228, ML480, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_2_0_seedTab (i : ℕ) : Mass := ML481.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 0) i k = pk1_30_30_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_seedLimit_eq : pk1_30_30_2_0.seedLimit = (286189430186367932153 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0.history pk1_30_30_2_0_seedTab pk1_30_30_2_0_seedRun]; decide +kernel
private def pk1_30_30_2_0_pointTab (i : ℕ) : Mass := ML482.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 2) i k = pk1_30_30_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 2) pk1_30_30_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_pointLimit_eq : pk1_30_30_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 2) (fun _ => pk1_30_30_2_0.initialMass) pk1_30_30_2_0_pointTab pk1_30_30_2_0_pointRun]; decide +kernel
theorem pk1_30_30_2_0_valid : pk1_30_30_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_2_0 W159 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_2_0

section Prof_pk1_30_30_30_0
def pk1_30_30_30_0 : Profile := ⟨HS229, ML483, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_30_30_0_seedTab (i : ℕ) : Mass := ML313.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 0) i k = pk1_30_30_30_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_seedLimit_eq : pk1_30_30_30_0.seedLimit = (39316692281113339273 / 43435604835 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0.history pk1_30_30_30_0_seedTab pk1_30_30_30_0_seedRun]; decide +kernel
private def pk1_30_30_30_0_pointTab (i : ℕ) : Mass := ML314.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 2) i k = pk1_30_30_30_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 2) pk1_30_30_30_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_pointLimit_eq : pk1_30_30_30_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 2) (fun _ => pk1_30_30_30_0.initialMass) pk1_30_30_30_0_pointTab pk1_30_30_30_0_pointRun]; decide +kernel
theorem pk1_30_30_30_0_valid : pk1_30_30_30_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_30_0 W97 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_30_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_30_0

section Prof_pk1_30_30_4_0
def pk1_30_30_4_0 : Profile := ⟨HS230, ML484, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_4_0_seedTab (i : ℕ) : Mass := ML485.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 0) i k = pk1_30_30_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_seedLimit_eq : pk1_30_30_4_0.seedLimit = (18854340881888749247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0.history pk1_30_30_4_0_seedTab pk1_30_30_4_0_seedRun]; decide +kernel
private def pk1_30_30_4_0_pointTab (i : ℕ) : Mass := ML486.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 2) i k = pk1_30_30_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 2) pk1_30_30_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_pointLimit_eq : pk1_30_30_4_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 2) (fun _ => pk1_30_30_4_0.initialMass) pk1_30_30_4_0_pointTab pk1_30_30_4_0_pointRun]; decide +kernel
theorem pk1_30_30_4_0_valid : pk1_30_30_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_4_0 W160 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_4_0

section Prof_pk1_30_30_8_0
def pk1_30_30_8_0 : Profile := ⟨HS231, ML487, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_8_0_seedTab (i : ℕ) : Mass := ML488.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 0) i k = pk1_30_30_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_seedLimit_eq : pk1_30_30_8_0.seedLimit = (7966784511643248713 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0.history pk1_30_30_8_0_seedTab pk1_30_30_8_0_seedRun]; decide +kernel
private def pk1_30_30_8_0_pointTab (i : ℕ) : Mass := ML489.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 2) i k = pk1_30_30_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 2) pk1_30_30_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_pointLimit_eq : pk1_30_30_8_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 2) (fun _ => pk1_30_30_8_0.initialMass) pk1_30_30_8_0_pointTab pk1_30_30_8_0_pointRun]; decide +kernel
theorem pk1_30_30_8_0_valid : pk1_30_30_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_8_0 W161 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_8_0

section Prof_pk2_0_0_0_0
def pk2_0_0_0_0 : Profile := ⟨HS232, ML490, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_0_0_0_0_seedTab (i : ℕ) : Mass := ML491.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 0) i k = pk2_0_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_seedLimit_eq : pk2_0_0_0_0.seedLimit = (1250756511007618333168 / 942322659075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0.history pk2_0_0_0_0_seedTab pk2_0_0_0_0_seedRun]; decide +kernel
private def pk2_0_0_0_0_pointTab (i : ℕ) : Mass := ML492.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 2) i k = pk2_0_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 2) pk2_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_pointLimit_eq : pk2_0_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 2) (fun _ => pk2_0_0_0_0.initialMass) pk2_0_0_0_0_pointTab pk2_0_0_0_0_pointRun]; decide +kernel
theorem pk2_0_0_0_0_valid : pk2_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_0_0_0_0 W162 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_0_0_0_0

section Prof_pk2_12_0_0_0
def pk2_12_0_0_0 : Profile := ⟨HS233, ML493, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_12_0_0_0_seedTab (i : ℕ) : Mass := ML494.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 0) i k = pk2_12_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_seedLimit_eq : pk2_12_0_0_0.seedLimit = (2762848238795582867 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0.history pk2_12_0_0_0_seedTab pk2_12_0_0_0_seedRun]; decide +kernel
private def pk2_12_0_0_0_pointTab (i : ℕ) : Mass := ML495.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 2) i k = pk2_12_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 2) pk2_12_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_pointLimit_eq : pk2_12_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 2) (fun _ => pk2_12_0_0_0.initialMass) pk2_12_0_0_0_pointTab pk2_12_0_0_0_pointRun]; decide +kernel
theorem pk2_12_0_0_0_valid : pk2_12_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_0_0_0 W163 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_0_0_0

section Prof_pk2_12_12_0_0
def pk2_12_12_0_0 : Profile := ⟨HS234, ML496, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_12_12_0_0_seedTab (i : ℕ) : Mass := ML497.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 0) i k = pk2_12_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_seedLimit_eq : pk2_12_12_0_0.seedLimit = (12310128787675671112 / 11283370875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0.history pk2_12_12_0_0_seedTab pk2_12_12_0_0_seedRun]; decide +kernel
private def pk2_12_12_0_0_pointTab (i : ℕ) : Mass := ML498.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 2) i k = pk2_12_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 2) pk2_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_pointLimit_eq : pk2_12_12_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 2) (fun _ => pk2_12_12_0_0.initialMass) pk2_12_12_0_0_pointTab pk2_12_12_0_0_pointRun]; decide +kernel
theorem pk2_12_12_0_0_valid : pk2_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_0_0 W164 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_0_0

section Prof_pk2_12_12_12_0
def pk2_12_12_12_0 : Profile := ⟨HS235, ML499, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_12_12_12_0_seedTab (i : ℕ) : Mass := ML500.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 0) i k = pk2_12_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_seedLimit_eq : pk2_12_12_12_0.seedLimit = (45340164485427656 / 46054575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0.history pk2_12_12_12_0_seedTab pk2_12_12_12_0_seedRun]; decide +kernel
private def pk2_12_12_12_0_pointTab (i : ℕ) : Mass := ML501.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 2) i k = pk2_12_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 2) pk2_12_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_pointLimit_eq : pk2_12_12_12_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 2) (fun _ => pk2_12_12_12_0.initialMass) pk2_12_12_12_0_pointTab pk2_12_12_12_0_pointRun]; decide +kernel
theorem pk2_12_12_12_0_valid : pk2_12_12_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_12_0 W165 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_12_0

section Prof_pk2_12_4_4_0
def pk2_12_4_4_0 : Profile := ⟨HS236, ML502, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_12_4_4_0_seedTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 0) i k = pk2_12_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_seedLimit_eq : pk2_12_4_4_0.seedLimit = (479341831836777244 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0.history pk2_12_4_4_0_seedTab pk2_12_4_4_0_seedRun]; decide +kernel
private def pk2_12_4_4_0_pointTab (i : ℕ) : Mass := ML504.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 2) i k = pk2_12_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 2) pk2_12_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_pointLimit_eq : pk2_12_4_4_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 2) (fun _ => pk2_12_4_4_0.initialMass) pk2_12_4_4_0_pointTab pk2_12_4_4_0_pointRun]; decide +kernel
theorem pk2_12_4_4_0_valid : pk2_12_4_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_4_4_0 W166 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_4_4_0

section Prof_pk2_12_8_8_0
def pk2_12_8_8_0 : Profile := ⟨HS237, ML505, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_12_8_8_0_seedTab (i : ℕ) : Mass := ML506.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 0) i k = pk2_12_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_seedLimit_eq : pk2_12_8_8_0.seedLimit = (23925026557374853303 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0.history pk2_12_8_8_0_seedTab pk2_12_8_8_0_seedRun]; decide +kernel
private def pk2_12_8_8_0_pointTab (i : ℕ) : Mass := ML507.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 2) i k = pk2_12_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 2) pk2_12_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_pointLimit_eq : pk2_12_8_8_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 2) (fun _ => pk2_12_8_8_0.initialMass) pk2_12_8_8_0_pointTab pk2_12_8_8_0_pointRun]; decide +kernel
theorem pk2_12_8_8_0_valid : pk2_12_8_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_8_8_0 W167 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_8_8_0

section Prof_pk2_13_0_0_0
def pk2_13_0_0_0 : Profile := ⟨HS238, ML508, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_0_0_0_seedTab (i : ℕ) : Mass := ML494.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 0) i k = pk2_13_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_seedLimit_eq : pk2_13_0_0_0.seedLimit = (2737744937244118367 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0.history pk2_13_0_0_0_seedTab pk2_13_0_0_0_seedRun]; decide +kernel
private def pk2_13_0_0_0_pointTab (i : ℕ) : Mass := ML495.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 2) i k = pk2_13_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 2) pk2_13_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_pointLimit_eq : pk2_13_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 2) (fun _ => pk2_13_0_0_0.initialMass) pk2_13_0_0_0_pointTab pk2_13_0_0_0_pointRun]; decide +kernel
theorem pk2_13_0_0_0_valid : pk2_13_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_0_0_0 W168 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_0_0_0

section Prof_pk2_13_12_8_0
def pk2_13_12_8_0 : Profile := ⟨HS239, ML509, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_13_12_8_0_seedTab (i : ℕ) : Mass := ML510.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 0) i k = pk2_13_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_seedLimit_eq : pk2_13_12_8_0.seedLimit = (1703762883412787266 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0.history pk2_13_12_8_0_seedTab pk2_13_12_8_0_seedRun]; decide +kernel
private def pk2_13_12_8_0_pointTab (i : ℕ) : Mass := ML511.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 2) i k = pk2_13_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 2) pk2_13_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_pointLimit_eq : pk2_13_12_8_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 2) (fun _ => pk2_13_12_8_0.initialMass) pk2_13_12_8_0_pointTab pk2_13_12_8_0_pointRun]; decide +kernel
theorem pk2_13_12_8_0_valid : pk2_13_12_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_12_8_0 W169 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_12_8_0

section Prof_pk2_13_13_0_0
def pk2_13_13_0_0 : Profile := ⟨HS240, ML512, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_13_0_0_seedTab (i : ℕ) : Mass := ML497.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 0) i k = pk2_13_13_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_seedLimit_eq : pk2_13_13_0_0.seedLimit = (12090550960303425112 / 11283370875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0.history pk2_13_13_0_0_seedTab pk2_13_13_0_0_seedRun]; decide +kernel
private def pk2_13_13_0_0_pointTab (i : ℕ) : Mass := ML498.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 2) i k = pk2_13_13_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 2) pk2_13_13_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_pointLimit_eq : pk2_13_13_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 2) (fun _ => pk2_13_13_0_0.initialMass) pk2_13_13_0_0_pointTab pk2_13_13_0_0_pointRun]; decide +kernel
theorem pk2_13_13_0_0_valid : pk2_13_13_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_0_0 W164 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_0_0

section Prof_pk2_13_13_12_0
def pk2_13_13_12_0 : Profile := ⟨HS241, ML513, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_13_13_12_0_seedTab (i : ℕ) : Mass := ML500.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 0) i k = pk2_13_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_seedLimit_eq : pk2_13_13_12_0.seedLimit = (44443928455336856 / 46054575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0.history pk2_13_13_12_0_seedTab pk2_13_13_12_0_seedRun]; decide +kernel
private def pk2_13_13_12_0_pointTab (i : ℕ) : Mass := ML501.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 2) i k = pk2_13_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 2) pk2_13_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_pointLimit_eq : pk2_13_13_12_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 2) (fun _ => pk2_13_13_12_0.initialMass) pk2_13_13_12_0_pointTab pk2_13_13_12_0_pointRun]; decide +kernel
theorem pk2_13_13_12_0_valid : pk2_13_13_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_12_0 W170 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_12_0

section Prof_pk2_13_13_5_0
def pk2_13_13_5_0 : Profile := ⟨HS242, ML514, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_13_5_0_seedTab (i : ℕ) : Mass := ML515.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 0) i k = pk2_13_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_seedLimit_eq : pk2_13_13_5_0.seedLimit = (2216775165637901894 / 2256674175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0.history pk2_13_13_5_0_seedTab pk2_13_13_5_0_seedRun]; decide +kernel
private def pk2_13_13_5_0_pointTab (i : ℕ) : Mass := ML516.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 2) i k = pk2_13_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 2) pk2_13_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_pointLimit_eq : pk2_13_13_5_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 2) (fun _ => pk2_13_13_5_0.initialMass) pk2_13_13_5_0_pointTab pk2_13_13_5_0_pointRun]; decide +kernel
theorem pk2_13_13_5_0_valid : pk2_13_13_5_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_5_0 W171 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_5_0

section Prof_pk2_13_13_9_0
def pk2_13_13_9_0 : Profile := ⟨HS243, ML517, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_13_13_9_0_seedTab (i : ℕ) : Mass := ML510.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 0) i k = pk2_13_13_9_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_seedLimit_eq : pk2_13_13_9_0.seedLimit = (1680199433156094766 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0.history pk2_13_13_9_0_seedTab pk2_13_13_9_0_seedRun]; decide +kernel
private def pk2_13_13_9_0_pointTab (i : ℕ) : Mass := ML511.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 2) i k = pk2_13_13_9_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 2) pk2_13_13_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_pointLimit_eq : pk2_13_13_9_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 2) (fun _ => pk2_13_13_9_0.initialMass) pk2_13_13_9_0_pointTab pk2_13_13_9_0_pointRun]; decide +kernel
theorem pk2_13_13_9_0_valid : pk2_13_13_9_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_9_0 W169 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_9_0

section Prof_pk2_13_1_0_0
def pk2_13_1_0_0 : Profile := ⟨HS244, ML518, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_1_0_0_seedTab (i : ℕ) : Mass := ML494.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 0) i k = pk2_13_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_seedLimit_eq : pk2_13_1_0_0.seedLimit = (2717538528385436867 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0.history pk2_13_1_0_0_seedTab pk2_13_1_0_0_seedRun]; decide +kernel
private def pk2_13_1_0_0_pointTab (i : ℕ) : Mass := ML495.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 2) i k = pk2_13_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 2) pk2_13_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_pointLimit_eq : pk2_13_1_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 2) (fun _ => pk2_13_1_0_0.initialMass) pk2_13_1_0_0_pointTab pk2_13_1_0_0_pointRun]; decide +kernel
theorem pk2_13_1_0_0_valid : pk2_13_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_1_0_0 W168 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_1_0_0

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

section Prof_pk2_13_4_4_0
def pk2_13_4_4_0 : Profile := ⟨HS245, ML519, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_4_4_0_seedTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_13_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 0) i k = pk2_13_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_seedLimit_eq : pk2_13_4_4_0.seedLimit = (474321171526484344 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0.history pk2_13_4_4_0_seedTab pk2_13_4_4_0_seedRun]; decide +kernel
private def pk2_13_4_4_0_pointTab (i : ℕ) : Mass := ML504.getD i (fun _ => 0)
private theorem pk2_13_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 2) i k = pk2_13_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 2) pk2_13_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_pointLimit_eq : pk2_13_4_4_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 2) (fun _ => pk2_13_4_4_0.initialMass) pk2_13_4_4_0_pointTab pk2_13_4_4_0_pointRun]; decide +kernel
theorem pk2_13_4_4_0_valid : pk2_13_4_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_4_4_0 W166 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_4_4_0

section Prof_pk2_13_5_0_0
def pk2_13_5_0_0 : Profile := ⟨HS246, ML520, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_5_0_0_seedTab (i : ℕ) : Mass := ML521.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 0) i k = pk2_13_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_seedLimit_eq : pk2_13_5_0_0.seedLimit = (2545296377380388162 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0.history pk2_13_5_0_0_seedTab pk2_13_5_0_0_seedRun]; decide +kernel
private def pk2_13_5_0_0_pointTab (i : ℕ) : Mass := ML522.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 2) i k = pk2_13_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 2) pk2_13_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_pointLimit_eq : pk2_13_5_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 2) (fun _ => pk2_13_5_0_0.initialMass) pk2_13_5_0_0_pointTab pk2_13_5_0_0_pointRun]; decide +kernel
theorem pk2_13_5_0_0_valid : pk2_13_5_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_0_0 W172 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_0_0

section Prof_pk2_13_5_4_0
def pk2_13_5_4_0 : Profile := ⟨HS247, ML523, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_5_4_0_seedTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 0) i k = pk2_13_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_seedLimit_eq : pk2_13_5_4_0.seedLimit = (470279889754748044 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0.history pk2_13_5_4_0_seedTab pk2_13_5_4_0_seedRun]; decide +kernel
private def pk2_13_5_4_0_pointTab (i : ℕ) : Mass := ML504.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 2) i k = pk2_13_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 2) pk2_13_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_pointLimit_eq : pk2_13_5_4_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 2) (fun _ => pk2_13_5_4_0.initialMass) pk2_13_5_4_0_pointTab pk2_13_5_4_0_pointRun]; decide +kernel
theorem pk2_13_5_4_0_valid : pk2_13_5_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_4_0 W173 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_4_0

section Prof_pk2_13_8_0_0
def pk2_13_8_0_0 : Profile := ⟨HS248, ML524, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_8_0_0_seedTab (i : ℕ) : Mass := ML525.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 0) i k = pk2_13_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_seedLimit_eq : pk2_13_8_0_0.seedLimit = (169301421755359529371 / 146683821375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0.history pk2_13_8_0_0_seedTab pk2_13_8_0_0_seedRun]; decide +kernel
private def pk2_13_8_0_0_pointTab (i : ℕ) : Mass := ML526.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 2) i k = pk2_13_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 2) pk2_13_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_pointLimit_eq : pk2_13_8_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 2) (fun _ => pk2_13_8_0_0.initialMass) pk2_13_8_0_0_pointTab pk2_13_8_0_0_pointRun]; decide +kernel
theorem pk2_13_8_0_0_valid : pk2_13_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_0_0 W174 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_0_0

section Prof_pk2_13_8_8_0
def pk2_13_8_8_0 : Profile := ⟨HS249, ML527, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_13_8_8_0_seedTab (i : ℕ) : Mass := ML506.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 0) i k = pk2_13_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_seedLimit_eq : pk2_13_8_8_0.seedLimit = (23699096843411672803 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0.history pk2_13_8_8_0_seedTab pk2_13_8_8_0_seedRun]; decide +kernel
private def pk2_13_8_8_0_pointTab (i : ℕ) : Mass := ML507.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 2) i k = pk2_13_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 2) pk2_13_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_pointLimit_eq : pk2_13_8_8_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 2) (fun _ => pk2_13_8_8_0.initialMass) pk2_13_8_8_0_pointTab pk2_13_8_8_0_pointRun]; decide +kernel
theorem pk2_13_8_8_0_valid : pk2_13_8_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_8_0 W175 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_8_0

section Prof_pk2_13_9_0_0
def pk2_13_9_0_0 : Profile := ⟨HS250, ML528, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_9_0_0_seedTab (i : ℕ) : Mass := ML525.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 0) i k = pk2_13_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_seedLimit_eq : pk2_13_9_0_0.seedLimit = (168028417997262594871 / 146683821375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0.history pk2_13_9_0_0_seedTab pk2_13_9_0_0_seedRun]; decide +kernel
private def pk2_13_9_0_0_pointTab (i : ℕ) : Mass := ML526.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 2) i k = pk2_13_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 2) pk2_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_pointLimit_eq : pk2_13_9_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 2) (fun _ => pk2_13_9_0_0.initialMass) pk2_13_9_0_0_pointTab pk2_13_9_0_0_pointRun]; decide +kernel
theorem pk2_13_9_0_0_valid : pk2_13_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_0_0 W174 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_0_0

section Prof_pk2_13_9_8_0
def pk2_13_9_8_0 : Profile := ⟨HS251, ML529, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_13_9_8_0_seedTab (i : ℕ) : Mass := ML506.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 0) i k = pk2_13_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_seedLimit_eq : pk2_13_9_8_0.seedLimit = (23517239163683539303 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0.history pk2_13_9_8_0_seedTab pk2_13_9_8_0_seedRun]; decide +kernel
private def pk2_13_9_8_0_pointTab (i : ℕ) : Mass := ML507.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 2) i k = pk2_13_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 2) pk2_13_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_pointLimit_eq : pk2_13_9_8_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 2) (fun _ => pk2_13_9_8_0.initialMass) pk2_13_9_8_0_pointTab pk2_13_9_8_0_pointRun]; decide +kernel
theorem pk2_13_9_8_0_valid : pk2_13_9_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_8_0 W175 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_8_0

section Prof_pk2_16_16_16_0
def pk2_16_16_16_0 : Profile := ⟨HS252, ML530, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_16_16_16_0_seedTab (i : ℕ) : Mass := ML531.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 0) i k = pk2_16_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_seedLimit_eq : pk2_16_16_16_0.seedLimit = (1250756511007618333168 / 942322659075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0.history pk2_16_16_16_0_seedTab pk2_16_16_16_0_seedRun]; decide +kernel
private def pk2_16_16_16_0_pointTab (i : ℕ) : Mass := ML532.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 2) i k = pk2_16_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 2) pk2_16_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_pointLimit_eq : pk2_16_16_16_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 2) (fun _ => pk2_16_16_16_0.initialMass) pk2_16_16_16_0_pointTab pk2_16_16_16_0_pointRun]; decide +kernel
theorem pk2_16_16_16_0_valid : pk2_16_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_16_16_16_0 W176 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_16_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_16_16_16_0

section Prof_pk2_20_0_0_0
def pk2_20_0_0_0 : Profile := ⟨HS253, ML533, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_20_0_0_0_seedTab (i : ℕ) : Mass := ML534.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 0) i k = pk2_20_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_seedLimit_eq : pk2_20_0_0_0.seedLimit = (945510730716393184961 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0.history pk2_20_0_0_0_seedTab pk2_20_0_0_0_seedRun]; decide +kernel
private def pk2_20_0_0_0_pointTab (i : ℕ) : Mass := ML535.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 2) i k = pk2_20_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 2) pk2_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_pointLimit_eq : pk2_20_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 2) (fun _ => pk2_20_0_0_0.initialMass) pk2_20_0_0_0_pointTab pk2_20_0_0_0_pointRun]; decide +kernel
theorem pk2_20_0_0_0_valid : pk2_20_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_0_0_0 W177 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_0_0_0

section Prof_pk2_20_16_16_0
def pk2_20_16_16_0 : Profile := ⟨HS254, ML536, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_20_16_16_0_seedTab (i : ℕ) : Mass := ML537.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 0) i k = pk2_20_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_seedLimit_eq : pk2_20_16_16_0.seedLimit = (945510730716393184961 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0.history pk2_20_16_16_0_seedTab pk2_20_16_16_0_seedRun]; decide +kernel
private def pk2_20_16_16_0_pointTab (i : ℕ) : Mass := ML538.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 2) i k = pk2_20_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 2) pk2_20_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_pointLimit_eq : pk2_20_16_16_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 2) (fun _ => pk2_20_16_16_0.initialMass) pk2_20_16_16_0_pointTab pk2_20_16_16_0_pointRun]; decide +kernel
theorem pk2_20_16_16_0_valid : pk2_20_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_16_16_0 W178 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_16_16_0

section Prof_pk2_20_20_0_0
def pk2_20_20_0_0 : Profile := ⟨HS255, ML539, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_20_20_0_0_seedTab (i : ℕ) : Mass := ML540.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 0) i k = pk2_20_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_seedLimit_eq : pk2_20_20_0_0.seedLimit = (68319545725516305092 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0.history pk2_20_20_0_0_seedTab pk2_20_20_0_0_seedRun]; decide +kernel
private def pk2_20_20_0_0_pointTab (i : ℕ) : Mass := ML541.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 2) i k = pk2_20_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 2) pk2_20_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_pointLimit_eq : pk2_20_20_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 2) (fun _ => pk2_20_20_0_0.initialMass) pk2_20_20_0_0_pointTab pk2_20_20_0_0_pointRun]; decide +kernel
theorem pk2_20_20_0_0_valid : pk2_20_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_0_0 W179 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_0_0

section Prof_pk2_20_20_16_0
def pk2_20_20_16_0 : Profile := ⟨HS256, ML542, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_20_20_16_0_seedTab (i : ℕ) : Mass := ML543.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 0) i k = pk2_20_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_seedLimit_eq : pk2_20_20_16_0.seedLimit = (68319545725516305092 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0.history pk2_20_20_16_0_seedTab pk2_20_20_16_0_seedRun]; decide +kernel
private def pk2_20_20_16_0_pointTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 2) i k = pk2_20_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 2) pk2_20_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_pointLimit_eq : pk2_20_20_16_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 2) (fun _ => pk2_20_20_16_0.initialMass) pk2_20_20_16_0_pointTab pk2_20_20_16_0_pointRun]; decide +kernel
theorem pk2_20_20_16_0_valid : pk2_20_20_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_16_0 W180 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_16_0

section Prof_pk2_20_20_4_0
def pk2_20_20_4_0 : Profile := ⟨HS257, ML545, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_20_20_4_0_seedTab (i : ℕ) : Mass := ML546.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 0) i k = pk2_20_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_seedLimit_eq : pk2_20_20_4_0.seedLimit = (28347153237375245786 / 26757708075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0.history pk2_20_20_4_0_seedTab pk2_20_20_4_0_seedRun]; decide +kernel
private def pk2_20_20_4_0_pointTab (i : ℕ) : Mass := ML547.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 2) i k = pk2_20_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 2) pk2_20_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_pointLimit_eq : pk2_20_20_4_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 2) (fun _ => pk2_20_20_4_0.initialMass) pk2_20_20_4_0_pointTab pk2_20_20_4_0_pointRun]; decide +kernel
theorem pk2_20_20_4_0_valid : pk2_20_20_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_4_0 W181 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_4_0

section Prof_pk2_20_4_0_0
def pk2_20_4_0_0 : Profile := ⟨HS258, ML548, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_20_4_0_0_seedTab (i : ℕ) : Mass := ML549.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 0) i k = pk2_20_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_seedLimit_eq : pk2_20_4_0_0.seedLimit = (68319545725516305092 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0.history pk2_20_4_0_0_seedTab pk2_20_4_0_0_seedRun]; decide +kernel
private def pk2_20_4_0_0_pointTab (i : ℕ) : Mass := ML550.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 2) i k = pk2_20_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 2) pk2_20_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_pointLimit_eq : pk2_20_4_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 2) (fun _ => pk2_20_4_0_0.initialMass) pk2_20_4_0_0_pointTab pk2_20_4_0_0_pointRun]; decide +kernel
theorem pk2_20_4_0_0_valid : pk2_20_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_0_0 W182 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_0_0

section Prof_pk2_20_4_4_0
def pk2_20_4_4_0 : Profile := ⟨HS259, ML551, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_20_4_4_0_seedTab (i : ℕ) : Mass := ML552.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 0) i k = pk2_20_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_seedLimit_eq : pk2_20_4_4_0.seedLimit = (28347153237375245786 / 26757708075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0.history pk2_20_4_4_0_seedTab pk2_20_4_4_0_seedRun]; decide +kernel
private def pk2_20_4_4_0_pointTab (i : ℕ) : Mass := ML553.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 2) i k = pk2_20_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 2) pk2_20_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_pointLimit_eq : pk2_20_4_4_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 2) (fun _ => pk2_20_4_4_0.initialMass) pk2_20_4_4_0_pointTab pk2_20_4_4_0_pointRun]; decide +kernel
theorem pk2_20_4_4_0_valid : pk2_20_4_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_4_0 W183 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_4_0

section Prof_pk2_21_0_0_0
def pk2_21_0_0_0 : Profile := ⟨HS260, ML554, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_21_0_0_0_seedTab (i : ℕ) : Mass := ML534.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 0) i k = pk2_21_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_seedLimit_eq : pk2_21_0_0_0.seedLimit = (937151331299755506461 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0.history pk2_21_0_0_0_seedTab pk2_21_0_0_0_seedRun]; decide +kernel
private def pk2_21_0_0_0_pointTab (i : ℕ) : Mass := ML535.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 2) i k = pk2_21_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 2) pk2_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_pointLimit_eq : pk2_21_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 2) (fun _ => pk2_21_0_0_0.initialMass) pk2_21_0_0_0_pointTab pk2_21_0_0_0_pointRun]; decide +kernel
theorem pk2_21_0_0_0_valid : pk2_21_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_0_0_0 W184 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_0_0_0

section Prof_pk2_21_16_0_0
def pk2_21_16_0_0 : Profile := ⟨HS261, ML555, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_21_16_0_0_seedTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 0) i k = pk2_21_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_seedLimit_eq : pk2_21_16_0_0.seedLimit = (937151331299755506461 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0.history pk2_21_16_0_0_seedTab pk2_21_16_0_0_seedRun]; decide +kernel
private def pk2_21_16_0_0_pointTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 2) i k = pk2_21_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 2) pk2_21_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_pointLimit_eq : pk2_21_16_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 2) (fun _ => pk2_21_16_0_0.initialMass) pk2_21_16_0_0_pointTab pk2_21_16_0_0_pointRun]; decide +kernel
theorem pk2_21_16_0_0_valid : pk2_21_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_16_0_0 W185 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_16_0_0

section Prof_pk2_21_17_0_0
def pk2_21_17_0_0 : Profile := ⟨HS262, ML558, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_21_17_0_0_seedTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 0) i k = pk2_21_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_seedLimit_eq : pk2_21_17_0_0.seedLimit = (930422597149814566961 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0.history pk2_21_17_0_0_seedTab pk2_21_17_0_0_seedRun]; decide +kernel
private def pk2_21_17_0_0_pointTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 2) i k = pk2_21_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 2) pk2_21_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_pointLimit_eq : pk2_21_17_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 2) (fun _ => pk2_21_17_0_0.initialMass) pk2_21_17_0_0_pointTab pk2_21_17_0_0_pointRun]; decide +kernel
theorem pk2_21_17_0_0_valid : pk2_21_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_0_0 W185 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_0_0

section Prof_pk2_21_17_16_0
def pk2_21_17_16_0 : Profile := ⟨HS263, ML559, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_21_17_16_0_seedTab (i : ℕ) : Mass := ML537.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 0) i k = pk2_21_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_seedLimit_eq : pk2_21_17_16_0.seedLimit = (930422597149814566961 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0.history pk2_21_17_16_0_seedTab pk2_21_17_16_0_seedRun]; decide +kernel
private def pk2_21_17_16_0_pointTab (i : ℕ) : Mass := ML538.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 2) i k = pk2_21_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 2) pk2_21_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_pointLimit_eq : pk2_21_17_16_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 2) (fun _ => pk2_21_17_16_0.initialMass) pk2_21_17_16_0_pointTab pk2_21_17_16_0_pointRun]; decide +kernel
theorem pk2_21_17_16_0_valid : pk2_21_17_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_16_0 W186 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_16_0

section Prof_pk2_21_1_0_0
def pk2_21_1_0_0 : Profile := ⟨HS264, ML560, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_21_1_0_0_seedTab (i : ℕ) : Mass := ML534.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 0) i k = pk2_21_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_seedLimit_eq : pk2_21_1_0_0.seedLimit = (930422597149814566961 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0.history pk2_21_1_0_0_seedTab pk2_21_1_0_0_seedRun]; decide +kernel
private def pk2_21_1_0_0_pointTab (i : ℕ) : Mass := ML535.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 2) i k = pk2_21_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 2) pk2_21_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_pointLimit_eq : pk2_21_1_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 2) (fun _ => pk2_21_1_0_0.initialMass) pk2_21_1_0_0_pointTab pk2_21_1_0_0_pointRun]; decide +kernel
theorem pk2_21_1_0_0_valid : pk2_21_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_1_0_0 W184 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_1_0_0

section Prof_pk2_21_20_0_0
def pk2_21_20_0_0 : Profile := ⟨HS265, ML561, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_21_20_0_0_seedTab (i : ℕ) : Mass := ML540.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 0) i k = pk2_21_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_seedLimit_eq : pk2_21_20_0_0.seedLimit = (67676515001159560592 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0.history pk2_21_20_0_0_seedTab pk2_21_20_0_0_seedRun]; decide +kernel
private def pk2_21_20_0_0_pointTab (i : ℕ) : Mass := ML541.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 2) i k = pk2_21_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 2) pk2_21_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_pointLimit_eq : pk2_21_20_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 2) (fun _ => pk2_21_20_0_0.initialMass) pk2_21_20_0_0_pointTab pk2_21_20_0_0_pointRun]; decide +kernel
theorem pk2_21_20_0_0_valid : pk2_21_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_0_0 W179 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_0_0

section Prof_pk2_21_20_16_0
def pk2_21_20_16_0 : Profile := ⟨HS266, ML562, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_21_20_16_0_seedTab (i : ℕ) : Mass := ML543.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 0) i k = pk2_21_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_seedLimit_eq : pk2_21_20_16_0.seedLimit = (67676515001159560592 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0.history pk2_21_20_16_0_seedTab pk2_21_20_16_0_seedRun]; decide +kernel
private def pk2_21_20_16_0_pointTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 2) i k = pk2_21_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 2) pk2_21_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_pointLimit_eq : pk2_21_20_16_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 2) (fun _ => pk2_21_20_16_0.initialMass) pk2_21_20_16_0_pointTab pk2_21_20_16_0_pointRun]; decide +kernel
theorem pk2_21_20_16_0_valid : pk2_21_20_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_16_0 W180 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_16_0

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

namespace pk1_30_30_14_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,277215612],
![0,0,0,0],
![334787140532,86581163447,1711869854,2186271],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1284599219],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12736964408,0,303154739],
![0,0,0,0],
![638222129870,405173259228,60599591481,1683145357],
![4114293409027,0,0,0],
![40564453580881,0,0,0],
![0,1069915861038,71363812431,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692886958,98849687226,26936222905,452833891]
  | some i => match i.val with
    | 1 => ![448875089306,138515412163,15368512198,401976795]
    | 3 => ![414177907548,127950703875,17759047105,437366799]
    | 4 => ![414177907548,138515412165,15368512134,437366799]
    | 5 => ![762962038830,97052265964,15505827202,632740767]
    | 7 => ![830032874020,97913644752,15960240855,567875308]
    | 9 => ![749697960660,96558293919,15595970066,632440875]
    | 10 => ![822464886676,94442151999,16699989380,573821608]
    | 12 => ![725478177840,98363985271,15393899470,655180361]
    | 13 => ![850029383080,94442062758,21614599636,554514808]
    | 15 => ![2285443546020,94442070709,16092679134,561185608]
    | 16 => ![2555131957080,137372195231,50277369535,332336399]
    | 17 => ![2092165634760,94442070709,16092679134,561185608]
    | 18 => ![1637043661400,124517695930,33761097505,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138514632160,15367433779,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 88043157, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 82447712, 86311005, 137460021, 165603660],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7277198, 7277198, 3690348, 3690348, 4521465, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 4844624, 4614844, 2830296, 2311258]⟩,
⟨67524,127949923872,17757968686,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81937760, 88967155, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3850805, 3850805, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4874954, 4474793, 2832564, 2311258]⟩,
⟨67524,138514632162,15367433715,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81937760, 86311005, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3850805, 3850805, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4874954, 4614844, 2832564, 2311258]⟩,
⟨52162,97051485961,15504805248,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 115554959, 115554959, 88750966, 56451409, 56451409, 56451409, 106282021, 56451409, 56451409, 56451409, 106282021, 52814966, 42835987, 85982725, 86463577, 138176053, 165756232],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 4920847, 4920847, 3393359, 3393359, 4485713, 7164920, 7164920, 7164920, 3713209, 7164920, 7164920, 7164920, 3713209, 7668390, 9503716, 4634369, 4605769, 2814571, 2308718]⟩,
⟨53724,97912864749,15959214723,0,0,0,0,[103547012, 103547012, 103547012, 103547012, 103547012, 103547012, 88301367, 88301367, 118604715, 118604715, 91093304, 57812938, 57812938, 57812938, 109087044, 57941290, 57941290, 57812938, 109087044, 54208873, 44490996, 86968481, 86968481, 138375722, 166261136],[3811235, 3811235, 3811235, 3811235, 3811235, 3811235, 4508422, 4508422, 3307965, 3307965, 4367401, 6989752, 6989752, 6989752, 3615674, 6973239, 6973239, 6989752, 3615674, 7469415, 9142609, 4575747, 4575747, 2810186, 2300309]⟩,
⟨51492,96557513916,15594951082,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 116159944, 116159944, 89215620, 56746959, 56746959, 56746959, 106838459, 56746959, 56746959, 56746959, 106838459, 53091478, 42508690, 85787780, 86563736, 138136566, 165856391],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5011068, 5011068, 3376419, 3376419, 4462243, 7126896, 7126896, 7126896, 3693861, 7126896, 7126896, 7126896, 3693861, 7628919, 9577091, 4645964, 4599812, 2815438, 2307050]⟩,
⟨54930,94441371996,16698965962,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 123569470, 123569470, 94906441, 60366695, 60366695, 60366695, 113653392, 60366695, 60366695, 60366695, 113653392, 56478040, 44304252, 86857253, 87790424, 138353192, 166285375],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 4966179, 4966179, 3168950, 3168950, 4176514, 6687801, 6687801, 6687801, 3456895, 6687801, 6687801, 6687801, 3456895, 7161493, 9181159, 4582354, 4534230, 2810681, 2299905]⟩,
⟨51440,98363205268,15392873138,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 114803765, 114803765, 88174019, 56084433, 56084433, 56084433, 105591109, 56084433, 56084433, 56084433, 105591109, 52471629, 41911053, 85431815, 86339213, 138064464, 165631868],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5189309, 5189309, 3416895, 3416895, 4514855, 7212133, 7212133, 7212133, 3737233, 7212133, 7212133, 7212133, 3737233, 7719452, 9716269, 4667136, 4613166, 2817022, 2310789]⟩,
⟨59598,94441282755,21613537648,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 80404006, 80404006, 147806437, 147806437, 120239484, 69884180, 69884180, 69884180, 126044297, 69884180, 69884180, 69884180, 126044297, 66833054, 44984417, 87262373, 93251102, 138435251, 166341515],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 4966179, 4966179, 2607649, 2607649, 3262191, 5744789, 5744789, 5744789, 3099654, 5744789, 5744789, 5744789, 3099654, 6021467, 9040751, 4560902, 4258410, 2808879, 2298970]⟩,
⟨49350,94441290706,16091669110,0,0,0,0,[108004501, 108004501, 108004501, 108004501, 108004501, 108004501, 80404006, 80404006, 119493561, 119493561, 91775975, 58375513, 58375513, 58375513, 109904563, 58375513, 58375513, 58375513, 109904563, 54615125, 80404006, 87115635, 87115635, 142708462, 166408290],[3653316, 3653316, 3653316, 3653316, 3653316, 3653316, 4966179, 4966179, 3283077, 3283077, 4332919, 6917374, 6917374, 6917374, 3587248, 6917374, 6917374, 6917374, 3587248, 7411424, 4966179, 4568314, 4568314, 2715035, 2297858]⟩,
⟨29424,137371415228,50276445305,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 201998848, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476139, 87058704, 112322669, 125098624, 143511321, 169814229],[1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 1849455, 2230441, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 2413305, 4571190, 3503166, 3126134, 2697403, 2241137]⟩,
⟨50208,94441290706,16091661788,0,0,0,0,[108004501, 108004501, 108004501, 108004501, 108004501, 108004501, 80404006, 80404006, 119493561, 119493561, 91775975, 58375513, 58375513, 58375513, 109904563, 58375513, 58375513, 58375513, 109904563, 54615125, 75634771, 87115635, 87115635, 142133076, 166408290],[3653316, 3653316, 3653316, 3653316, 3653316, 3653316, 4966179, 4966179, 3283077, 3283077, 4332919, 6917374, 6917374, 6917374, 3587248, 6917374, 6917374, 6917374, 3587248, 7411424, 5296101, 4568314, 4568314, 2727671, 2297858]⟩,
⟨47855,124516915927,33760089700,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 174153580, 174153580, 238073549, 202924353, 182850296, 116304753, 116304753, 116304753, 202924353, 116304753, 116304753, 116304753, 209769233, 108812727, 64404404, 98829310, 106747211, 140778183, 167944395],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2185785, 2185785, 1548809, 1838276, 2080741, 3372364, 3372364, 3372364, 1838276, 3372364, 3372364, 3372364, 1781906, 3625212, 6255670, 4010675, 3697034, 2757426, 2272276]⟩,
⟨66114,98848907223,26935108401,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 109329028, 109329028, 169970061, 169970061, 144944682, 80363336, 80363336, 80363336, 144944682, 80363336, 80363336, 80363336, 144944682, 76854693, 49368359, 89873537, 99164017, 138964153, 166703355],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 3607260, 3607260, 2238541, 2238541, 2665925, 4968992, 4968992, 4968992, 2665925, 4968992, 4968992, 4968992, 2665925, 5211710, 8220348, 4429012, 3996526, 2797264, 2292944]⟩]
private theorem success : checkAll pk1_30_30_14_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_14_0 lg mn ≤ 101744727652367003 := by decide +kernel
theorem cert : Cert pk1_30_30_14_0 ![5000000000000,1490000000000,0,0] 101744727652367003 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_14_0 101744727652367003 ≤ 104162118495022893 := by decide +kernel
end pk1_30_30_14_0_v

namespace pk1_30_30_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10397497310,0,257050828],
![0,0,0,0],
![571796004532,98910949381,3317109456,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1083057106],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7925699883,0,268587460],
![0,0,0,0],
![291506255276,334493375637,58441318594,1974986838],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1144950719858,66585194240,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116698762,108285571893,31508234252,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,134906660812,16185084452,401977079]
    | 3 => ![414177907160,124610012049,18514963343,437366593]
    | 4 => ![414177907160,134906660812,16185084452,437366593]
    | 5 => ![1065610851830,96815930046,16816543010,566026211]
    | 7 => ![1158599395584,96822735319,16822395152,518971415]
    | 9 => ![1046187356944,96702957033,17789606598,577948744]
    | 10 => ![1158196341290,96815930046,16816543010,519175374]
    | 12 => ![1003426657944,97147411228,17355714530,604195839]
    | 13 => ![1179585761460,97199415631,21031832852,508376025]
    | 15 => ![2974431058204,96815930046,16816543010,519175374]
    | 16 => ![3176200839944,128646507667,48672135152,273903814]
    | 17 => ![2974431058204,96815930046,16816543010,519175374]
    | 18 => ![2769748584944,128646463826,43034152652,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134905880809,16184006033,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 100526708, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 80968007, 86603843, 132401847, 160586905],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6739034, 6739034, 3090079, 3090079, 3938918, 6847031, 6847031, 6847031, 3682319, 6847031, 6847031, 6847031, 3682319, 6847031, 10401654, 4932633, 4597427, 2941379, 2394806]⟩,
⟨67524,124609232046,18513884924,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 89192597, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 3184751, 3184751, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4969262, 4463406, 2943647, 2394806]⟩,
⟨67524,134905880809,16184006033,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 100526708, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 86603843, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 3184751, 3184751, 3938918, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4969262, 4597427, 2943647, 2394806]⟩,
⟨52162,96815150043,16815521056,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 47596927, 86939010, 87305463, 133415305, 161288526],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4520995, 4520995, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 8531657, 4577492, 4558726, 2919122, 2383122]⟩,
⟨53724,96821955316,16821369020,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 135164388, 135164388, 103811814, 66031088, 66031088, 66031088, 124317851, 66031088, 66031088, 66031088, 124317851, 61777552, 49891467, 87311961, 87311966, 133692131, 161295028],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4141437, 4141437, 2880710, 2880710, 3800040, 6094263, 6094263, 6094263, 3147995, 6094263, 6094263, 6094263, 3147995, 6525362, 8129785, 4558397, 4558397, 2913043, 2383013]⟩,
⟨51492,96702177030,17788587614,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 141655742, 141655742, 108797442, 69202274, 69202274, 69202274, 130288295, 69202274, 69202274, 69202274, 130288295, 64744459, 47117639, 86598328, 88386645, 133357481, 161311354],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4606728, 4606728, 2738154, 2738154, 3625744, 5806408, 5806408, 5806408, 2987794, 5806408, 5806408, 5806408, 2987794, 6220757, 8622440, 4597755, 4504115, 2920392, 2382741]⟩,
⟨54930,96815150043,16815519592,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49881522, 87305459, 87305463, 133690931, 161288526],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4142845, 4142845, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 8131507, 4558726, 4558726, 2913069, 2383122]⟩,
⟨51440,97146631225,17354688198,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 138743715, 138743715, 106560885, 67779677, 67779677, 67779677, 127609948, 67779677, 67779677, 67779677, 127609948, 63413502, 46062496, 85848324, 87904543, 133230183, 161224265],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4816884, 4816884, 2802105, 2802105, 3703513, 5935540, 5935540, 5935540, 3055816, 5935540, 5935540, 5935540, 3055816, 6357403, 8822299, 4642363, 4528466, 2923188, 2384192]⟩,
⟨59598,97198635628,21030770864,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 163415649, 163415649, 125509947, 79651707, 79651707, 79651707, 144718373, 79651707, 79651707, 79651707, 144718373, 74689938, 50409317, 88206148, 91989119, 133754607, 161583041],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4068127, 4068127, 2347697, 2347697, 3114616, 5018220, 5018220, 5018220, 2670895, 5018220, 5018220, 5018220, 2670895, 5362209, 8044410, 4513232, 4322153, 2911671, 2378217]⟩,
⟨49350,96815150043,16815532986,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98479716, 98479716, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 94698049, 87305459, 87305463, 139097840, 161288526],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4025454, 4025454, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 4185324, 4558726, 4558726, 2794328, 2383122]⟩,
⟨29424,128645727664,48671210922,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 99676825, 118409649, 122700566, 139698506, 165649467],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 1838276, 1838276, 1445062, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3974847, 3313427, 3193280, 2781137, 2310496]⟩,
⟨50208,96815150043,16815525664,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98479716, 98479716, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 94698049, 87305459, 87305463, 139097840, 161288526],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4025454, 4025454, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 4185324, 4558726, 4558726, 2794328, 2383122]⟩,
⟨47855,128645683823,43033144847,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 194573062, 194573062, 202924353, 250671240, 202924353, 151971278, 151971278, 151971278, 202924353, 151971278, 151971278, 151971278, 170456466, 142181717, 89647404, 116436136, 116436141, 138488502, 164821662],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1939147, 1939147, 1838276, 1445062, 1838276, 2538289, 2538289, 2538289, 1838276, 2538289, 2538289, 2538289, 2230441, 2726603, 4440434, 3368686, 3368685, 2807710, 2324282]⟩,
⟨75098,108284791890,31507072582,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 202924353, 202924353, 176162012, 96958007, 96958007, 96958007, 176162012, 96958007, 96958007, 96958007, 176162012, 96958007, 59799114, 95612421, 103629565, 134887443, 162358053],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3019303, 3019303, 1838276, 1838276, 2161526, 4089785, 4089785, 4089785, 2161526, 4089785, 4089785, 4089785, 2161526, 4089785, 6753240, 4146669, 3807745, 2886792, 2365310]⟩]
private theorem success : checkAll pk1_30_30_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_16_0 lg mn ≤ 110195268241708094 := by decide +kernel
theorem cert : Cert pk1_30_30_16_0 ![5000000000000,1490000000000,0,0] 110195268241708094 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_16_0 110195268241708094 ≤ 112713185576232226 := by decide +kernel
end pk1_30_30_16_0_v

namespace pk1_30_30_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10302890916,0,257050828],
![0,0,0,0],
![207445107226,70358259496,2315014714,3593796],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1180706622],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11539615345,0,282880372],
![0,0,0,0],
![562823843312,359908305195,53578699795,2205543448],
![2801707203696,0,0,0],
![40177948557872,0,0,0],
![0,1144474564722,72467171740,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116706278,108285571893,31508234001,378063754]
  | some i => match i.val with
    | 1 => ![448875091898,134982957010,16167820151,401976795]
    | 3 => ![414177910876,124680640932,18498982093,437367245]
    | 4 => ![414177910876,134982957010,16167820151,437367245]
    | 5 => ![1065610853426,96815662031,16816542851,566026211]
    | 7 => ![1158599395584,96822735319,16822395105,518971415]
    | 9 => ![1046187356944,96797561438,17789606593,577948744]
    | 10 => ![1158196345130,96815662031,16816542851,519175740]
    | 12 => ![1003426657944,97242017622,17355714793,604195839]
    | 13 => ![1179585771490,97199379795,21031832706,508376025]
    | 15 => ![3067464355894,96815662031,16816542851,519175740]
    | 16 => ![3115632061944,143292208266,49674224805,332336399]
    | 17 => ![2754179926010,96815662031,16816542851,519175740]
    | 18 => ![2741280294034,128646463826,43764859393,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134982177007,16166741732,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 90881423, 90881423, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 75370193, 80068312, 132401847, 160586905],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6739034, 6739034, 4378103, 4378103, 5197250, 7355178, 7355178, 7355178, 5197250, 7355178, 7355178, 7355178, 5197250, 7698048, 11063389, 5314403, 4989401, 2941379, 2394806]⟩,
⟨67524,124679860929,18497903674,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 74761620, 82658492, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 4548885, 4548885, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 5356503, 4832087, 2943647, 2394806]⟩,
⟨67524,134982177007,16166741732,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 74761620, 80068312, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 4548885, 4548885, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 5356503, 4989401, 2943647, 2394806]⟩,
⟨52162,96814882028,16815520897,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 124055345, 124055345, 98616211, 62726361, 62726361, 62726361, 105193848, 62726361, 62726361, 62726361, 105193848, 58685703, 45301282, 80789110, 80789115, 133415305, 161307708],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4520995, 4520995, 3155346, 3155346, 4019684, 6427950, 6427950, 6427950, 3751047, 6427950, 6427950, 6427950, 3751047, 6881611, 8975339, 4943274, 4943273, 2919122, 2382802]⟩,
⟨53724,96821955316,16821368973,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 128438920, 128438920, 98646377, 62745548, 62745548, 62745548, 112877581, 62745548, 62745548, 62745548, 112877581, 58703654, 47595822, 80795613, 80795617, 133692131, 161314210],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4141437, 4141437, 3032604, 3032604, 4018409, 6425980, 6425980, 6425980, 3483871, 6425980, 6425980, 6425980, 3483871, 6879541, 8531866, 4942887, 4942887, 2913043, 2382694]⟩,
⟨51492,96796781435,17788587609,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 122162573, 122162573, 103588855, 65916734, 65916734, 65916734, 103588855, 65916734, 65916734, 65916734, 103588855, 61670562, 44821994, 81000514, 81870297, 133357481, 161311354],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4606728, 4606728, 3208344, 3208344, 3809466, 6104644, 6104644, 6104644, 3809466, 6104644, 6104644, 6104644, 3809466, 6537471, 9074280, 4930700, 4878967, 2920392, 2382741]⟩,
⟨54930,96814882028,16815519433,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 112844277, 62726361, 62726361, 62726361, 112844277, 58685703, 47585877, 80789110, 80789115, 133690931, 161307708],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4142845, 4142845, 3033704, 3033704, 4019684, 6427950, 6427950, 6427950, 3485029, 6427950, 6427950, 6427950, 3485029, 6881611, 8533750, 4943274, 4943273, 2913069, 2382802]⟩,
⟨51440,97241237619,17354688461,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 117995673, 117995673, 100055494, 64494137, 64494137, 64494137, 100055494, 64494137, 64494137, 64494137, 100055494, 60339605, 43766851, 80250510, 81388195, 133230183, 161224265],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4816884, 4816884, 3325018, 3325018, 3958839, 6246457, 6246457, 6246457, 3958839, 6246457, 6246457, 6246457, 3958839, 6690924, 9295030, 4976797, 4907641, 2923188, 2384192]⟩,
⟨59598,97198599792,21030770718,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 135161845, 135161845, 114611705, 76546984, 76546984, 76546984, 114611705, 76546984, 76546984, 76546984, 114611705, 71616041, 48113672, 83340265, 85472770, 133754607, 161583041],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4068127, 4068127, 2880766, 2880766, 3423573, 5232996, 5232996, 5232996, 3423573, 5232996, 5232996, 5232996, 3423573, 5606918, 8437567, 4791537, 4664700, 2911671, 2378217]⟩,
⟨49350,96814882028,16815532827,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 97331427, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 94698049, 80789110, 80789115, 139374799, 161307708],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4185324, 4073998, 3033704, 3033704, 4019684, 6427950, 6427950, 6427950, 3322210, 6427950, 6427950, 6427950, 3322210, 6881611, 4185324, 4943274, 4943273, 2788246, 2382802]⟩,
⟨29424,143291428263,49673300575,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476139, 95886611, 117297646, 117297650, 139518193, 165526109],[1838276, 2230441, 2230441, 1838276, 1838276, 2230441, 2230441, 1838276, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2413305, 4135078, 3344563, 3344563, 2785097, 2312550]⟩,
⟨50208,96814882028,16815525505,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 97331427, 97331427, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 86967597, 80789110, 80789115, 138442155, 161307708],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4073998, 4073998, 3033704, 3033704, 4019684, 6427950, 6427950, 6427950, 3322210, 6427950, 6427950, 6427950, 3322210, 6881611, 4575791, 4943274, 4943273, 2808727, 2382802]⟩,
⟨47855,128645683823,43763851588,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 194361804, 202924353, 170456466, 202924353, 151081497, 151081497, 151081497, 202924353, 151081497, 151081497, 151081497, 243656027, 141349251, 86649288, 110731684, 110731689, 138403753, 164763681],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1941699, 1838276, 2230441, 1838276, 2553107, 2553107, 2553107, 1838276, 2553107, 2553107, 2553107, 1502835, 2744885, 4594724, 3558487, 3558487, 2809571, 2325247]⟩,
⟨75098,108284791890,31507072331,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 170456466, 172243401, 146055344, 104256327, 104256327, 104256327, 146055344, 104256327, 104256327, 104256327, 146055344, 99704522, 57503469, 90014607, 97113216, 134887443, 162358053],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3019303, 3019303, 2230441, 2208857, 2641534, 3783646, 3783646, 3783646, 2641534, 3783646, 3783646, 3783646, 2641534, 3973676, 7029567, 4421886, 4083223, 2886792, 2365310]⟩]
private theorem success : checkAll pk1_30_30_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_24_0 lg mn ≤ 109108943363978958 := by decide +kernel
theorem cert : Cert pk1_30_30_24_0 ![5000000000000,1490000000000,0,0] 109108943363978958 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_24_0 109108943363978958 ≤ 111626860698503090 := by decide +kernel
end pk1_30_30_24_0_v

namespace pk1_30_30_26_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84366147618,14111917313,0,403794452],
![0,0,0,0],
![325819279472,69223003920,2686692790,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1044653002],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11869103196,0,292855818],
![0,0,0,0],
![562823843312,358982423285,53549022587,2184598064],
![2761115491602,0,0,0],
![40218540269966,0,0,0],
![0,1144357706687,73081147239,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692899054,94505856000,27794788725,452833891]
  | some i => match i.val with
    | 1 => ![448875089306,139207790959,15211843784,401976795]
    | 3 => ![414177905662,128591652490,17614015725,437366642]
    | 4 => ![414177905662,139207790959,15211843784,437366642]
    | 5 => ![762962038830,97619050954,15356179618,640817034]
    | 7 => ![822275682990,98300679438,15875760225,573970570]
    | 9 => ![749697960660,97406154034,15395045084,653225470]
    | 10 => ![822464905556,95079372307,16556171440,573821593]
    | 12 => ![725478177840,98830577506,15296462625,679673770]
    | 13 => ![850029383080,94771033044,21545101812,554514620]
    | 15 => ![2447557742940,94768816052,16150002884,542351770]
    | 16 => ![2951603259016,140618437445,49302546825,273903814]
    | 17 => ![2009459962362,94768816052,16150002884,542351770]
    | 18 => ![1660673558812,123772528472,34567776525,276923001]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,139207010956,15210765365,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 52962604, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 74658232, 79386117, 132401847, 160586905],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 8086696, 8086696, 3371225, 3371225, 5197250, 7647315, 7355178, 7355178, 5197250, 7355178, 7355178, 7355178, 5197250, 7698048, 11063389, 5364733, 5036593, 2941379, 2394806]⟩,
⟨67524,128590872487,17612937306,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 74049659, 82055197, 132298554, 160586905],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 8592843, 8592843, 3513796, 3513796, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 5413181, 4867970, 2943647, 2394806]⟩,
⟨67524,139207010956,15210765365,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 74049659, 79386117, 132298554, 160586905],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 8592843, 8592843, 3513796, 3513796, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 5413181, 5036593, 2943647, 2394806]⟩,
⟨52162,97618270951,15355157664,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 121093048, 121093048, 93004433, 59156902, 59156902, 59156902, 96938308, 59156902, 59156902, 59156902, 96938308, 55346179, 42835987, 78876885, 79546490, 133117879, 160747278],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5734331, 5734331, 3238291, 3238291, 4270869, 6827284, 6827284, 6827284, 4090617, 6827284, 6827284, 6827284, 4090617, 7307113, 9503716, 5071820, 5025499, 2925654, 2392135]⟩,
⟨53724,98299899435,15874734093,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74916687, 74916687, 124580166, 124580166, 95682684, 60860445, 60860445, 60860445, 101839450, 60860445, 60860445, 60860445, 101839450, 56939984, 44299582, 79917219, 80123802, 133294455, 161268235],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5345776, 5345776, 3140651, 3140651, 4143699, 6630874, 6630874, 6630874, 3883422, 6630874, 6630874, 6630874, 3883422, 7102062, 9182123, 4999853, 4985562, 2921776, 2383460]⟩,
⟨51492,97405374031,15394026100,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 121353889, 121353889, 93204770, 59284329, 59284329, 59284329, 95842287, 59284329, 59284329, 59284329, 95842287, 55465397, 42508690, 78644239, 79589674, 133078392, 160790462],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5832074, 5832074, 3230987, 3230987, 4260750, 6812592, 6812592, 6812592, 4136952, 6812592, 6812592, 6812592, 4136952, 7291775, 9577091, 5087914, 5022512, 2926521, 2391416]⟩,
⟨54930,95078592304,16555148022,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 129146685, 129146685, 99189958, 63091301, 63091301, 63091301, 101855090, 63091301, 63091301, 63091301, 101855090, 59027135, 44304252, 79920539, 80879814, 133295018, 161268620],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5344694, 5344694, 3012865, 3012865, 3995429, 6390483, 6390483, 6390483, 3882761, 6390483, 6390483, 6390483, 3882761, 6842245, 9181159, 4999623, 4937879, 2921764, 2383453]⟩,
⟨51440,98829797503,15295436293,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 120692260, 120692260, 92696612, 58961107, 58961107, 58961107, 93840977, 58961107, 58961107, 58961107, 93840977, 55162997, 41911053, 78219434, 79480138, 133006290, 160680925],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 6013737, 6013737, 3249513, 3249513, 4286417, 6849858, 6849858, 6849858, 4228615, 6849858, 6849858, 6849858, 4228615, 7333217, 9716269, 5117301, 5030089, 2928104, 2393240]⟩,
⟨59598,94770253041,21544039824,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 157212411, 157212411, 104132762, 74331407, 74331407, 74331407, 104132762, 74331407, 74331407, 74331407, 104132762, 71086117, 44984417, 80404006, 86423070, 133377077, 161324760],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5187131, 5187131, 2451004, 2451004, 3787942, 5390751, 5390751, 5390751, 3787942, 5390751, 5390751, 5390751, 3787942, 5649104, 9040751, 4966179, 4608179, 2919962, 2382518]⟩,
⟨49350,94768036049,16148992860,0,0,0,0,[108389224, 108389224, 108389224, 108389224, 108389224, 108389224, 99691298, 99691298, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 84404256, 80428511, 80428516, 138132900, 161629304],[3639938, 3639938, 3639938, 3639938, 3639938, 3639938, 3974235, 3974235, 3089115, 3089115, 4083938, 6527205, 6527205, 6527205, 3373174, 6527205, 6527205, 6527205, 3373174, 6993833, 4728253, 4964721, 4964721, 2815519, 2377446]⟩,
⟨29424,140617657442,49301622595,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 96841842, 117264671, 117264676, 139633437, 165604951],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 4094695, 3345486, 3345486, 2782566, 2311237]⟩,
⟨50208,94768036049,16148985538,0,0,0,0,[108389224, 108389224, 108389224, 108389224, 108389224, 108389224, 99691298, 99691298, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 73593969, 80428511, 80428516, 136828688, 161629304],[3639938, 3639938, 3639938, 3639938, 3639938, 3639938, 3974235, 3974235, 3089115, 3089115, 4083938, 6527205, 6527205, 6527205, 3373174, 6527205, 6527205, 6527205, 3373174, 6993833, 5449458, 4964721, 4964721, 2844161, 2377446]⟩,
⟨47855,123771748469,34566768720,0,0,0,0,[201246727, 201246727, 201246727, 201246727, 201246727, 201246727, 144194321, 144194321, 202924353, 202924353, 171117084, 122145744, 122145744, 122145744, 171117084, 122145744, 122145744, 122145744, 171117084, 114277457, 64987484, 94622343, 100892709, 135790355, 162975766],[1858539, 1858539, 1858539, 1858539, 1858539, 1858539, 2682404, 2682404, 1838276, 1838276, 2222462, 3208815, 3208815, 3208815, 2222462, 3208815, 3208815, 3208815, 2222462, 3435195, 6195806, 4189148, 3923445, 2866964, 2355023]⟩,
⟨66114,94505075997,27793674221,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 91890515, 91890515, 179376035, 179376035, 118813278, 84810563, 84810563, 84810563, 118813278, 84810563, 84810563, 84810563, 118813278, 81107755, 49368359, 83520146, 93367167, 133905979, 161686600],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4327133, 4327133, 2122706, 2122706, 3302125, 4704087, 4704087, 4704087, 3302125, 4704087, 4704087, 4704087, 3302125, 4924321, 8220348, 4780838, 4252547, 2908346, 2376492]⟩]
private theorem success : checkAll pk1_30_30_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_26_0 lg mn ≤ 100385313999659177 := by decide +kernel
theorem cert : Cert pk1_30_30_26_0 ![5000000000000,1490000000000,0,0] 100385313999659177 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_26_0 100385313999659177 ≤ 102802704842315067 := by decide +kernel
end pk1_30_30_26_0_v

namespace pk1_30_30_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116255154],
![0,0,0,0],
![132046820668,86397582370,489069195,230358460],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1314553122],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13136344147,0,314500984],
![0,0,0,0],
![638222129870,354911571832,55577571833,1944550825],
![2810458578900,0,0,0],
![40169197182668,0,0,0],
![0,1144853347921,71901539314,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116695004,112758489850,30628124974,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,133247435813,16560526474,401976795]
    | 3 => ![414177907548,123074034961,18862517674,437366776]
    | 4 => ![414177907548,133247435813,16560526474,437366776]
    | 5 => ![1065610851830,96698078615,16735276386,566026211]
    | 7 => ![1158599390158,96822736894,16822394974,518971415]
    | 9 => ![1046187356944,94958420264,17789606974,605307210]
    | 10 => ![1158196341290,96815504895,16816542786,519174949]
    | 12 => ![1003426657944,94512168900,17355714529,669008364]
    | 13 => ![1179585761460,97199381018,21031832674,508376025]
    | 15 => ![3897244183377,96698078615,16735276386,523280061]
    | 16 => ![3233506922944,137555776308,51500170386,332336399]
    | 17 => ![3067464355894,96698078615,16735276386,523280061]
    | 18 => ![2647038392164,127543590049,44329244744,278663023]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133246655810,16559448055,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 83534094, 83534094, 87884462, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75523688, 80696793, 132401847, 160586905],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 5191502, 5191502, 4780008, 4780008, 4529480, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 5303785, 4948764, 2941379, 2394806]⟩,
⟨67524,123073254958,18861439255,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46213459, 36044806, 74915115, 83254561, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 5460471, 5460471, 4983545, 4983545, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8793704, 11330475, 5345884, 4796634, 2943647, 2394806]⟩,
⟨67524,133246655810,16559448055,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46213459, 36044806, 74915115, 80696793, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 5460471, 5460471, 4983545, 4983545, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8793704, 11330475, 5345884, 4948764, 2943647, 2394806]⟩,
⟨52162,96697298612,16734254432,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 45301282, 80890955, 80890959, 133415305, 160781072],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 3947741, 3947741, 3392110, 3392110, 4483982, 7162115, 7162115, 7162115, 3711782, 7162115, 7162115, 7162115, 3711782, 7665479, 8975339, 4937216, 4937216, 2919122, 2391573]⟩,
⟨53724,96821956891,16821368842,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 116184252, 116184252, 89234301, 56758841, 56758841, 56758841, 106860829, 56758841, 56758841, 56758841, 106860829, 53102595, 47595822, 80987753, 80987758, 133692131, 160877870],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 3920848, 3920848, 3375738, 3375738, 4461300, 7125367, 7125367, 7125367, 3693083, 7125367, 7125367, 7125367, 3693083, 7627332, 8531866, 4931459, 4931458, 2913043, 2389961]⟩,
⟨51492,94957640261,17788587990,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 114815244, 114815244, 94219929, 59930028, 59930028, 59930028, 112831273, 59930028, 59930028, 59930028, 112831273, 56069502, 44821994, 81154010, 82062438, 133357481, 161311354],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4454084, 4454084, 3416495, 3416495, 4209474, 6738146, 6738146, 6738146, 3485481, 6738146, 6738146, 6738146, 3485481, 7214054, 9074280, 4921570, 4867539, 2920392, 2382741]⟩,
⟨54930,96814724892,16815519368,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 116144976, 116144976, 89204135, 56739654, 56739654, 56739654, 106824705, 56739654, 56739654, 56739654, 106824705, 53084643, 47585877, 80981251, 80981255, 133690931, 160871368],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3922403, 3922403, 3376838, 3376838, 4462823, 7127835, 7127835, 7127835, 3694339, 7127835, 7127835, 7127835, 3694339, 7629894, 8533750, 4931845, 4931845, 2913069, 2390069]⟩,
⟨51440,94511388897,17354688197,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 110648344, 110648344, 91983371, 58507431, 58507431, 58507431, 110152926, 58507431, 58507431, 58507431, 110152926, 54738545, 43766851, 80404006, 81580335, 133230183, 161224265],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4847301, 4847301, 3561385, 3561385, 4322443, 6902165, 6902165, 6902165, 3578612, 6902165, 6902165, 6902165, 3578612, 7393806, 9295030, 4966179, 4896213, 2923188, 2384192]⟩,
⟨59598,97198601015,21030770686,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 127814516, 127814516, 110932434, 70560277, 70560277, 70560277, 132845014, 70560277, 70560277, 70560277, 132845014, 66014981, 48113672, 83493760, 85664911, 133754607, 161583041],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 3839864, 3839864, 3050088, 3050088, 3551507, 5690966, 5690966, 5690966, 2931646, 5690966, 5690966, 5690966, 2931646, 6095725, 8437567, 4782407, 4653272, 2911671, 2378217]⟩,
⟨49350,96697298612,16734266362,0,0,0,0,[112222775, 112222775, 112222775, 112222775, 112222775, 112222775, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 115173298, 80890955, 80890959, 141845043, 160781072],[3506640, 3506640, 3506640, 3506640, 3506640, 3506640, 3947741, 3947741, 3392110, 3392110, 4483982, 7162115, 7162115, 7162115, 3711782, 7162115, 7162115, 7162115, 3711782, 7665479, 3404045, 4937216, 4937216, 2733997, 2391573]⟩,
⟨29424,137554996305,51499246156,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202380941, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 98795236, 119518615, 119518619, 139869105, 165766180],[2230441, 1838276, 2230441, 1838276, 2230441, 1838276, 1844840, 2230441, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 2230441, 2413305, 4012116, 3282375, 3282375, 2777390, 2308552]⟩,
⟨50208,96697298612,16734259040,0,0,0,0,[112222775, 112222775, 112222775, 112222775, 112222775, 112222775, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 94698049, 80890955, 80890959, 139374799, 160781072],[3506640, 3506640, 3506640, 3506640, 3506640, 3506640, 3947741, 3947741, 3392110, 3392110, 4483982, 7162115, 7162115, 7162115, 3711782, 7162115, 7162115, 7162115, 3711782, 7665479, 4185324, 4937216, 4937216, 2788246, 2391573]⟩,
⟨47855,127542810046,44328236939,0,0,0,0,[200279894, 200279894, 200279894, 200279894, 200279894, 200279894, 181542274, 181542274, 170456466, 202924353, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 170456466, 137479435, 84323821, 109232219, 111550924, 138123196, 164571743],[1870217, 1870217, 1870217, 1870217, 1870217, 1870217, 2096540, 2096540, 2230441, 1838276, 1838276, 2621991, 2621991, 2621991, 1838276, 2621991, 2621991, 2621991, 2230441, 2829870, 4733037, 3610626, 3530001, 2815732, 2328444]⟩,
⟨75098,112757709847,30626963304,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 148834124, 148834124, 164896072, 164896072, 160397858, 99809100, 99809100, 99809100, 170456466, 99809100, 99809100, 99809100, 180017393, 95451460, 57503469, 90168102, 96327458, 134887443, 162358053],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 2590534, 2590534, 2323042, 2323042, 2397955, 3969255, 3969255, 3969255, 2230441, 3969255, 3969255, 3969255, 2114959, 4153474, 7029567, 4414133, 4116441, 2886792, 2365310]⟩]
private theorem success : checkAll pk1_30_30_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_28_0 lg mn ≤ 108706448330538982 := by decide +kernel
theorem cert : Cert pk1_30_30_28_0 ![5000000000000,1490000000000,0,0] 108706448330538982 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_28_0 108706448330538982 ≤ 111224365665063114 := by decide +kernel
end pk1_30_30_28_0_v

namespace pk1_30_30_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84366147618,12563272717,0,403794452],
![0,0,0,0],
![690170176778,97294818088,4389660638,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,899019267],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7925699883,0,272580450],
![0,0,0,0],
![291506255276,384441046650,60622728882,1860810751],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1070084792229,69041565339,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692886958,99678570227,26772392920,452833891]
  | some i => match i.val with
    | 1 => ![448875089306,140188952217,14989831420,401976795]
    | 3 => ![414177904920,129499932692,17408494159,437366642]
    | 4 => ![414177904920,140188952217,14989831420,437366642]
    | 5 => ![762962038830,98423020673,15259733320,620578836]
    | 7 => ![822275682990,99758444497,15557564175,573970408]
    | 9 => ![749697960660,98954928853,15162680541,632440875]
    | 10 => ![822464886676,96628016903,16206696768,573822186]
    | 12 => ![725478177840,99964391573,15059692120,655180361]
    | 13 => ![850029383080,96262859853,21229781822,555405486]
    | 15 => ![2537879580569,96265872184,15743991820,556469286]
    | 16 => ![3146103502736,130220609711,47599583785,332336399]
    | 17 => ![2088389742048,96265872184,15743991820,556469286]
    | 18 => ![1749075038160,124517695930,30615885220,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,140188172214,14988753001,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 130063648, 130063648, 99894224, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 84937980, 88891280, 137460021, 165603660],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 8086696, 8086696, 2992728, 2992728, 3965656, 6847031, 6847031, 6847031, 3682319, 6847031, 6847031, 6847031, 3682319, 6847031, 10401654, 4696508, 4478626, 2830296, 2311258]⟩,
⟨67524,129499152689,17407415740,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 146296286, 146296286, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 91578683, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 8592843, 8592843, 2636243, 2636243, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4726839, 4342884, 2832564, 2311258]⟩,
⟨67524,140188172214,14988753001,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 130063648, 130063648, 99894224, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 88891280, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 8592843, 8592843, 2992728, 2992728, 3965656, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4726839, 4478626, 2832564, 2311258]⟩,
⟨52162,98422240670,15258711366,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 131875070, 131875070, 101285470, 64424168, 64424168, 64424168, 121292477, 64424168, 64424168, 64424168, 121292477, 60211285, 45131632, 88472993, 89191171, 138176053, 165903551],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5734331, 5734331, 2952947, 2952947, 3906841, 6253640, 6253640, 6253640, 3232707, 6253640, 6253640, 6253640, 3232707, 6705719, 9010361, 4499753, 4463478, 2814571, 2306264]⟩,
⟨53724,99757664494,15556538043,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74916687, 74916687, 133873936, 133873936, 102820683, 65400664, 65400664, 65400664, 123130941, 65400664, 65400664, 65400664, 123130941, 61187737, 46595227, 89344739, 89522094, 138352629, 166234474],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5345776, 5345776, 2909050, 2909050, 3841940, 6153386, 6153386, 6153386, 3181229, 6153386, 6153386, 6153386, 3181229, 6593138, 8721392, 4455721, 4446763, 2810693, 2300753]⟩,
⟨51492,98954148850,15161661557,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 131223708, 131223708, 100785198, 64105962, 64105962, 64105962, 120693386, 64105962, 64105962, 64105962, 120693386, 59976437, 44804335, 88278048, 89083334, 138136566, 165795715],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5832074, 5832074, 2967252, 2967252, 3927990, 6286310, 6286310, 6286310, 3249481, 6286310, 6286310, 6286310, 3249481, 6732796, 9077926, 4509600, 4468925, 2815438, 2308060]⟩,
⟨54930,96627236900,16205673350,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 138230531, 138230531, 106166727, 67528967, 67528967, 67528967, 127137932, 67528967, 67528967, 67528967, 127137932, 63178942, 46599897, 89347521, 90243352, 138353192, 166285375],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5344694, 5344694, 2813375, 2813375, 3717218, 5958298, 5958298, 5958298, 3069032, 5958298, 5958298, 5958298, 3069032, 6381485, 8720507, 4455581, 4410332, 2810681, 2299905]⟩,
⟨51440,99963611570,15058665788,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 130532511, 130532511, 100254330, 63768295, 63768295, 63768295, 120057655, 63768295, 63768295, 63768295, 120057655, 59660522, 44206698, 87922083, 88968903, 138064464, 165681283],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 6013737, 6013737, 2982431, 2982431, 3950433, 6320977, 6320977, 6320977, 3267282, 6320977, 6320977, 6320977, 3267282, 6769219, 9201298, 4527580, 4474705, 2817022, 2309966]⟩,
⟨59598,96262079850,21228719834,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 171942512, 171942512, 132058918, 73884190, 73884190, 73884190, 134239430, 73884190, 73884190, 73884190, 134239430, 73884190, 47280062, 89752641, 95824558, 138435251, 166341515],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5187131, 5187131, 2212492, 2212492, 2948910, 5426354, 5426354, 5426354, 2901023, 5426354, 5426354, 5426354, 2901023, 5426354, 8591675, 4435118, 4137701, 2808879, 2298970]⟩,
⟨49350,96265092181,15742981796,0,0,0,0,[105664317, 105664317, 105664317, 105664317, 105664317, 105664317, 97185056, 97185056, 135125127, 135125127, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 88928641, 89729236, 89729236, 143459961, 166441616],[3734688, 3734688, 3734688, 3734688, 3734688, 3734688, 4080186, 4080186, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 4476739, 4436300, 4436300, 2698531, 2297303]⟩,
⟨29424,130219829708,47598659555,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 103936881, 123498588, 125124338, 145270636, 171017837],[1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3794753, 3170935, 3125414, 2658767, 2223660]⟩,
⟨50208,96265092181,15742974474,0,0,0,0,[105664317, 105664317, 105664317, 105664317, 105664317, 105664317, 97185056, 97185056, 135125127, 135125127, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 77837247, 89729236, 89729236, 142121835, 166441616],[3734688, 3734688, 3734688, 3734688, 3734688, 3734688, 4080186, 4080186, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 5143740, 4436300, 4436300, 2727918, 2297303]⟩,
⟨47855,124516915927,30614877415,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 151499021, 151499021, 202924353, 202924353, 180440894, 114772208, 114772208, 114772208, 208528452, 114772208, 114772208, 114772208, 202924353, 107378906, 69464481, 102966130, 106253562, 141111699, 168172565],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2546154, 2546154, 1838276, 1838276, 2109844, 3417992, 3417992, 3417992, 1792124, 3417992, 3417992, 3417992, 1838276, 3675069, 5782607, 3835792, 3714199, 2750102, 2268477]⟩,
⟨66114,99677790224,26771278416,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 91890515, 91890515, 202924353, 202924353, 148919946, 81964216, 81964216, 81964216, 148919946, 81964216, 81964216, 81964216, 148919946, 81964216, 51664004, 92363805, 101983015, 138964153, 166703355],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4327133, 4327133, 1838276, 1838276, 2589105, 4873381, 4873381, 4873381, 2589105, 4873381, 4873381, 4873381, 2589105, 4873381, 7846709, 4303227, 3877353, 2797264, 2292944]⟩]
private theorem success : checkAll pk1_30_30_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_2_0 lg mn ≤ 103319411995990815 := by decide +kernel
theorem cert : Cert pk1_30_30_2_0 ![5000000000000,1490000000000,0,0] 103319411995990815 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_2_0 103319411995990815 ≤ 105736802838646705 := by decide +kernel
end pk1_30_30_2_0_v

namespace pk1_30_30_30_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,277215612],
![0,0,0,0],
![334787140532,87205674088,1611534672,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1286785490],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13186908061,0,304882647],
![0,0,0,0],
![638222129870,354122689863,54761177916,2026859269],
![2788679870322,0,0,0],
![40190975891246,0,0,0],
![0,1144634585241,72918169973,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692886958,98849687226,26936222814,452833891]
  | some i => match i.val with
    | 1 => ![448875089306,139092974923,15237823914,401976795]
    | 3 => ![414177907548,128485365037,17638066314,437366777]
    | 4 => ![414177907548,139092974923,15237823914,437366777]
    | 5 => ![762962038830,97525163047,15288794582,680030219]
    | 7 => ![824522920890,97648391124,16018139726,572204988]
    | 9 => ![749697960660,96152291802,15539353614,653283288]
    | 10 => ![822464914374,94442240892,16699989446,573822288]
    | 12 => ![725478177840,98363985271,15393899460,679731588]
    | 13 => ![850029383080,94442062758,21614599622,554514620]
    | 15 => ![2537246720670,94442066732,16018139726,572204988]
    | 16 => ![3000827713920,137816860676,50377704717,332336399]
    | 17 => ![2092165634760,94442066732,16018139726,572204988]
    | 18 => ![1634745583080,124517695930,33820087108,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,139092194920,15236745495,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 86852314, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75141699, 79567203, 132401847, 160586905],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7277198, 7277198, 3690348, 3690348, 4582648, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 5330210, 5024066, 2941379, 2394806]⟩,
⟨67524,128484585034,17636987895,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 74533126, 82234139, 132298554, 160586905],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3850805, 3850805, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 5374693, 4857327, 2943647, 2394806]⟩,
⟨67524,139092194920,15236745495,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 86852314, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46369225, 36044806, 74533126, 79567203, 132298554, 160586905],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3850805, 3850805, 4582648, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8764200, 11330475, 5374693, 5024066, 2943647, 2394806]⟩,
⟨52162,97524383044,15287772628,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 113424973, 113424973, 87115049, 55410859, 55410859, 55410859, 104322960, 55410859, 55410859, 55410859, 104322960, 51841445, 42835987, 79360351, 79623837, 133117879, 160643539],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 4920847, 4920847, 3464837, 3464837, 4568344, 7298791, 7298791, 7298791, 3781329, 7298791, 7298791, 7298791, 3781329, 7818750, 9503716, 5038376, 5020148, 2925654, 2393863]⟩,
⟨53724,97647611121,16017113594,0,0,0,0,[102859637, 102859637, 102859637, 102859637, 102859637, 102859637, 87715197, 87715197, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 44355033, 80434216, 80434220, 133301145, 161272812],[3840294, 3840294, 3840294, 3840294, 3840294, 3840294, 4538030, 4538030, 3315939, 3315939, 4378450, 6991140, 6991140, 6991140, 3624783, 6991140, 6991140, 6991140, 3624783, 7487996, 9170676, 4964382, 4964382, 2921629, 2383383]⟩,
⟨51492,96151511799,15538334630,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 115106577, 115106577, 88406590, 56232363, 56232363, 56232363, 105869620, 56232363, 56232363, 56232363, 105869620, 52610031, 42508690, 79127706, 79902236, 133078392, 160921938],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5011068, 5011068, 3406365, 3406365, 4503107, 7193101, 7193101, 7193101, 3727549, 7193101, 7193101, 7193101, 3727549, 7697644, 9577091, 5054469, 5000890, 2926521, 2389227]⟩,
⟨54930,94441460889,16698966028,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 122896079, 122896079, 94389249, 60037727, 60037727, 60037727, 113034040, 60037727, 60037727, 60037727, 113034040, 56170264, 44304252, 80404006, 81191831, 133295018, 161268620],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 4966179, 4966179, 3187805, 3187805, 4200922, 6725729, 6725729, 6725729, 3478431, 6725729, 6725729, 6725729, 3478431, 7201090, 9181159, 4966179, 4919321, 2921764, 2383453]⟩,
⟨51440,98363205268,15392873128,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 114130375, 114130375, 87656827, 55755465, 55755465, 55755465, 104971756, 55755465, 55755465, 55755465, 104971756, 52163853, 41911053, 78702900, 79740620, 133006290, 160760322],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5189309, 5189309, 3440309, 3440309, 4540978, 7254456, 7254456, 7254456, 3758769, 7254456, 7254456, 7254456, 3758769, 7767948, 9716269, 5083856, 5012070, 2928104, 2391918]⟩,
⟨59598,94441282755,21613537634,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 80404006, 80404006, 147806437, 147806437, 119722292, 69884180, 69884180, 69884180, 126044297, 69884180, 69884180, 69884180, 126044297, 66833054, 44984417, 80887472, 86652509, 133377077, 161324760],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 4966179, 4966179, 2607649, 2607649, 3276672, 5744789, 5744789, 5744789, 3099654, 5744789, 5744789, 5744789, 3099654, 6021467, 9040751, 4937423, 4594532, 2919962, 2382518]⟩,
⟨49350,94441286729,16017129702,0,0,0,0,[107504237, 107504237, 107504237, 107504237, 107504237, 107504237, 80404006, 80404006, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 86617380, 80434216, 80434220, 138399903, 161453922],[3670711, 3670711, 3670711, 3670711, 3670711, 3670711, 4966179, 4966179, 3315939, 3315939, 4378450, 6991140, 6991140, 6991140, 3624783, 6991140, 6991140, 6991140, 3624783, 7487996, 4596621, 4964382, 4964382, 2809655, 2380367]⟩,
⟨29424,137816080673,50376780487,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 98056477, 118611510, 118611515, 139779978, 165705204],[1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 4043347, 3307774, 3307774, 2779347, 2309567]⟩,
⟨50208,94441286729,16017122380,0,0,0,0,[107504237, 107504237, 107504237, 107504237, 107504237, 107504237, 80404006, 80404006, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 75634771, 80434216, 80434220, 137074902, 161453922],[3670711, 3670711, 3670711, 3670711, 3670711, 3670711, 4966179, 4966179, 3315939, 3315939, 4378450, 6991140, 6991140, 6991140, 3624783, 6991140, 6991140, 6991140, 3624783, 7487996, 5296101, 4964382, 4964382, 2838754, 2380367]⟩,
⟨47855,124516915927,33819079303,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 173909085, 173909085, 170456466, 202924353, 182637176, 116169195, 116169195, 116169195, 202924353, 116169195, 116169195, 116169195, 170456466, 108685901, 64347694, 94651042, 100214162, 135713168, 162922960],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2188738, 2188738, 2230441, 1838276, 2083316, 3376160, 3376160, 3376160, 1838276, 3376160, 3376160, 3376160, 2230441, 3629622, 6261492, 4187698, 3952131, 2868659, 2355902]⟩,
⟨66114,98848907223,26935108310,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 109329028, 109329028, 169970061, 169970061, 144944682, 80363336, 80363336, 80363336, 144944682, 80363336, 80363336, 80363336, 144944682, 76854693, 49368359, 84003612, 92565424, 133905979, 161686600],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 3607260, 3607260, 2238541, 2238541, 2665925, 4968992, 4968992, 4968992, 2665925, 4968992, 4968992, 4968992, 2665925, 5211710, 8220348, 4752082, 4293044, 2908346, 2376492]⟩]
private theorem success : checkAll pk1_30_30_30_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_30_0 lg mn ≤ 99946949805966129 := by decide +kernel
theorem cert : Cert pk1_30_30_30_0 ![5000000000000,1490000000000,0,0] 99946949805966129 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_30_0 99946949805966129 ≤ 102364340648622019 := by decide +kernel
end pk1_30_30_30_0_v

namespace pk1_30_30_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116211243],
![0,0,0,0],
![474010377256,110544641229,3138133573,109592078],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1215643925],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8182290029,0,196079207],
![0,0,0,0],
![389291882552,385343671283,62217303727,1764426466],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1070485634597,67185896727,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116698504,112339022542,30710660810,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,133504088382,16502452240,401976795]
    | 3 => ![414177905660,123311623272,18808757140,437366706]
    | 4 => ![414177905660,133504088382,16502452240,437366706]
    | 5 => ![1065610851830,96631328712,16689354035,581077787]
    | 7 => ![1158599390704,96822736894,16822395040,518971488]
    | 9 => ![1046187356944,94958420264,17789606621,605351121]
    | 10 => ![1158196341290,96815504895,16816542873,519218987]
    | 12 => ![1003426657944,94512080007,17355714501,669052275]
    | 13 => ![1179585784384,97199381018,21031832740,508376025]
    | 15 => ![2974431058204,96631328712,16689354035,525643233]
    | 16 => ![3380670549490,128646474791,50330948440,332336399]
    | 17 => ![2974431058204,96631328712,16689354035,525643233]
    | 18 => ![2757021487552,128646464304,41680185529,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133503308379,16501373821,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 116857380, 116857380, 101240082, 54538404, 54538404, 54538404, 121238123, 54538404, 54538404, 54538404, 121238123, 54538404, 39196622, 84937980, 90953134, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 5191502, 5191502, 3356891, 3356891, 3908760, 7422375, 7422375, 7422375, 3234229, 7422375, 7422375, 7422375, 3234229, 7422375, 10401654, 4696508, 4374481, 2830296, 2311258]⟩,
⟨67524,123310843269,18807678721,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 113476249, 113476249, 113128252, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 84428028, 93515695, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 5460471, 5460471, 3463054, 3463054, 3475155, 7647630, 7647630, 7647630, 3160192, 7647630, 7647630, 7647630, 3160192, 7647630, 10640934, 4726839, 4245045, 2832564, 2311258]⟩,
⟨67524,133503308379,16501373821,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 113476249, 113476249, 101240082, 52960399, 52960399, 52960399, 121238123, 52960399, 52960399, 52960399, 121238123, 52960399, 38340451, 84428028, 90953134, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 5460471, 5460471, 3463054, 3463054, 3908760, 7647630, 7647630, 7647630, 3234229, 7647630, 7647630, 7647630, 3234229, 7647630, 10640934, 4726839, 4374481, 2832564, 2311258]⟩,
⟨52162,96630548709,16688332081,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 99979300, 99979300, 133070316, 133070316, 102203494, 65008083, 65008083, 65008083, 122391839, 65008083, 65008083, 65008083, 122391839, 60820445, 47596927, 89941372, 91160802, 138473479, 165811329],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 3962060, 3962060, 2926698, 2926698, 3868032, 6193691, 6193691, 6193691, 3201924, 6193691, 6193691, 6193691, 3201924, 6635485, 8531657, 4425585, 4363991, 2808040, 2307800]⟩,
⟨53724,96821956891,16821368908,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 133963207, 133963207, 102889272, 65444282, 65444282, 65444282, 123213078, 65444282, 65444282, 65444282, 123213078, 61228546, 49891467, 91308047, 91308626, 138750305, 165959152],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 3920848, 3920848, 2907090, 2907090, 3839041, 6148908, 6148908, 6148908, 3178929, 6148908, 6148908, 6148908, 3178929, 6588433, 8129785, 4356554, 4356525, 2801960, 2305338]⟩,
⟨51492,94957640261,17788587637,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 140454562, 140454562, 107874900, 68615468, 68615468, 68615468, 129183522, 68615468, 68615468, 68615468, 129183522, 64195453, 47117639, 89655899, 92383305, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4454084, 4454084, 2764533, 2764533, 3657822, 5859674, 5859674, 5859674, 3012056, 5859674, 5859674, 5859674, 3012056, 6277122, 8622440, 4440005, 4302242, 2809309, 2299194]⟩,
⟨54930,96814724892,16815519455,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 133923931, 133923931, 102859106, 65425095, 65425095, 65425095, 123176954, 65425095, 65425095, 65425095, 123176954, 61210595, 49881522, 91302123, 91302123, 138749105, 165952650],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3922403, 3922403, 2907952, 2907952, 3840316, 6150878, 6150878, 6150878, 3179941, 6150878, 6150878, 6150878, 3179941, 6590503, 8131507, 4356853, 4356853, 2801986, 2305446]⟩,
⟨51440,94511300004,17354688169,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 137542534, 137542534, 105638342, 67192871, 67192871, 67192871, 126505176, 67192871, 67192871, 67192871, 126505176, 62864496, 46062496, 89027434, 91901203, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4847301, 4847301, 2828484, 2828484, 3735591, 5988806, 5988806, 5988806, 3086750, 5988806, 5988806, 5988806, 3086750, 6413768, 8822299, 4471748, 4326594, 2812105, 2300644]⟩,
⟨59598,97198601015,21030770752,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 161137802, 161137802, 124587405, 75204480, 75204480, 75204480, 146945235, 75204480, 75204480, 75204480, 149197263, 74140932, 50409317, 91616489, 95985779, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 3839864, 3839864, 2385632, 2385632, 3140448, 5325867, 5325867, 5325867, 2621991, 5325867, 5325867, 5325867, 2584487, 5405915, 8044410, 4340975, 4130885, 2800588, 2294669]⟩,
⟨49350,96630548709,16688344011,0,0,0,0,[111861202, 111861202, 111861202, 111861202, 111861202, 111861202, 99979300, 99979300, 133070316, 133070316, 102203494, 65008083, 65008083, 65008083, 122391839, 65008083, 65008083, 65008083, 122391839, 60820445, 94698049, 91160802, 91160802, 144156014, 165811329],[3519212, 3519212, 3519212, 3519212, 3519212, 3519212, 3962060, 3962060, 2926698, 2926698, 3868032, 6193691, 6193691, 6193691, 3201924, 6193691, 6193691, 6193691, 3201924, 6635485, 4185324, 4363991, 4363991, 2683245, 2307800]⟩,
⟨29424,128645694788,50330024210,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 183837715, 170456466, 202924353, 170456466, 202924353, 175308391, 175308391, 175308391, 202924353, 175308391, 175308391, 175308391, 202924353, 164015519, 104722222, 123966353, 128540352, 145365384, 171082657],[1838276, 1838276, 2230441, 1838276, 2230441, 2230441, 2068815, 2230441, 1838276, 2230441, 1838276, 2171837, 2171837, 2171837, 1838276, 2171837, 2171837, 2171837, 1838276, 2337707, 3767446, 3157837, 3029764, 2656686, 2222877]⟩,
⟨50208,96630548709,16688336689,0,0,0,0,[111861202, 111861202, 111861202, 111861202, 111861202, 111861202, 99979300, 99979300, 133070316, 133070316, 102203494, 65008083, 65008083, 65008083, 122391839, 65008083, 65008083, 65008083, 122391839, 60820445, 94698049, 91160802, 91160802, 144156014, 165811329],[3519212, 3519212, 3519212, 3519212, 3519212, 3519212, 3962060, 3962060, 2926698, 2926698, 3868032, 6193691, 6193691, 6193691, 3201924, 6193691, 6193691, 6193691, 3201924, 6635485, 4185324, 4363991, 4363991, 2683245, 2307800]⟩,
⟨47855,128645684301,41679177724,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 183837715, 183837715, 202924353, 202924353, 202924353, 146945235, 146945235, 146945235, 170456466, 146945235, 146945235, 146945235, 202924353, 137479438, 89333359, 114800435, 118928393, 143508788, 169812496],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2068815, 2068815, 1838276, 1838276, 1838276, 2621991, 2621991, 2621991, 2230441, 2621991, 2621991, 2621991, 1838276, 2829870, 4456296, 3417010, 3298902, 2697459, 2241165]⟩,
⟨75098,112338242539,30709499140,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 147875242, 147875242, 198219358, 198219358, 174478272, 92510780, 92510780, 92510780, 202924353, 92510780, 92510780, 92510780, 208943116, 92510780, 59799114, 97209242, 106740032, 139945617, 167374808],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 2606503, 2606503, 1895105, 1895105, 2181863, 4295804, 4295804, 4295804, 1838276, 4295804, 4295804, 4295804, 1788709, 4295804, 6753240, 4079164, 3697283, 2775710, 2281762]⟩]
private theorem success : checkAll pk1_30_30_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_4_0 lg mn ≤ 111560944583942596 := by decide +kernel
theorem cert : Cert pk1_30_30_4_0 ![5000000000000,1490000000000,0,0] 111560944583942596 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_4_0 111560944583942596 ≤ 114078861918466728 := by decide +kernel
end pk1_30_30_4_0_v

namespace pk1_30_30_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11876029563,0,257050828],
![0,0,0,0],
![207445107226,68785120849,2315014714,3593796],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1180706622],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11539615345,0,282880372],
![0,0,0,0],
![562823843312,412285821191,59602753087,1851402875],
![4023843430535,0,0,0],
![40654903559373,0,0,0],
![0,1068927578242,70671128544,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116684098,108285571893,31508234001,378063754]
  | some i => match i.val with
    | 1 => ![448875090303,133714284889,16454889739,401977018]
    | 3 => ![414177907160,123506206296,18764727529,437366631]
    | 4 => ![414177907160,133714284889,16454889739,437366631]
    | 5 => ![1065610876567,96815581820,16816542855,587860613]
    | 7 => ![1158599395584,96822735319,16822394839,518971415]
    | 9 => ![1046187356944,95224805760,17789606839,603141713]
    | 10 => ![1158196345130,96815581820,16816542855,519175313]
    | 12 => ![1003426657944,95668904864,17355714570,636783713]
    | 13 => ![1179585769207,97199379795,21031832706,508376025]
    | 15 => ![3067464355894,96815581820,16816542855,519175313]
    | 16 => ![3642237269614,143292208266,49674224675,332336399]
    | 17 => ![3067464355894,96815581820,16816542855,519175313]
    | 18 => ![2731541419944,128646463826,44014829239,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133713504886,16453811320,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 90881423, 90881423, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 81118348, 87080654, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6739034, 6739034, 4378103, 4378103, 5197250, 7355178, 7355178, 7355178, 5197250, 7355178, 7355178, 7355178, 5197250, 7698048, 11063389, 4923691, 4570081, 2830296, 2311258]⟩,
⟨67524,123505426293,18763649110,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 80608395, 89647140, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 4548885, 4548885, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 4954022, 4440447, 2832564, 2311258]⟩,
⟨67524,133713504886,16453811320,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 80608395, 87080654, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 4548885, 4548885, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 4954022, 4570081, 2832564, 2311258]⟩,
⟨52162,96814801817,16815520901,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 124055345, 124055345, 98616211, 62726361, 62726361, 62726361, 105193848, 62726361, 62726361, 62726361, 105193848, 58685703, 45301282, 86121740, 87482490, 138473479, 166005497],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4520995, 4520995, 3155346, 3155346, 4019684, 6427950, 6427950, 6427950, 3751047, 6427950, 6427950, 6427950, 3751047, 6881611, 8975339, 4626101, 4549784, 2808040, 2304566]⟩,
⟨53724,96821955316,16821368707,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 128438920, 128438920, 98646377, 62745548, 62745548, 62745548, 112877581, 62745548, 62745548, 62745548, 112877581, 58703654, 47595822, 87488414, 87488993, 138750305, 166011999],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4141437, 4141437, 3032604, 3032604, 4018409, 6425980, 6425980, 6425980, 3483871, 6425980, 6425980, 6425980, 3483871, 6879541, 8531866, 4549485, 4549456, 2801960, 2304458]⟩,
⟨51492,95224025757,17788587855,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 122162573, 122162573, 103588855, 65916734, 65916734, 65916734, 103588855, 65916734, 65916734, 65916734, 103588855, 61670562, 44821994, 85836266, 88563673, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4606728, 4606728, 3208344, 3208344, 3809466, 6104644, 6104644, 6104644, 3809466, 6104644, 6104644, 6104644, 3809466, 6537471, 9074280, 4643080, 4495173, 2809309, 2299194]⟩,
⟨54930,96814801817,16815519437,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 112844277, 62726361, 62726361, 62726361, 112844277, 58685703, 47585877, 87482490, 87482490, 138749105, 166005497],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4142845, 4142845, 3033704, 3033704, 4019684, 6427950, 6427950, 6427950, 3485029, 6427950, 6427950, 6427950, 3485029, 6881611, 8533750, 4549784, 4549784, 2801986, 2304566]⟩,
⟨51440,95668124861,17354688238,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 117995673, 117995673, 100055494, 64494137, 64494137, 64494137, 100055494, 64494137, 64494137, 64494137, 100055494, 60339605, 43766851, 85207801, 88081570, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4816884, 4816884, 3325018, 3325018, 3958839, 6246457, 6246457, 6246457, 3958839, 6246457, 6246457, 6246457, 3958839, 6690924, 9295030, 4680460, 4519524, 2812105, 2300644]⟩,
⟨59598,97198599792,21030770718,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 135161845, 135161845, 114611705, 76546984, 76546984, 76546984, 114611705, 76546984, 76546984, 76546984, 114611705, 71616041, 48113672, 87796856, 92166146, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4068127, 4068127, 2880766, 2880766, 3423573, 5232996, 5232996, 5232996, 3423573, 5232996, 5232996, 5232996, 3423573, 5606918, 8437567, 4533905, 4313211, 2800588, 2294669]⟩,
⟨49350,96814801817,16815532831,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 94698049, 87482490, 87482490, 144432973, 166005497],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800297, 3800297, 3033704, 3033704, 4019684, 6427950, 6427950, 6427950, 3322210, 6427950, 6427950, 6427950, 3322210, 6881611, 4185324, 4549784, 4549784, 2677163, 2304566]⟩,
⟨29424,143291428263,49673300445,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 108880867, 123991026, 123991026, 146144065, 171615379],[2230441, 1838276, 1838276, 2230441, 2230441, 1838276, 2230441, 2230441, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3622843, 3157147, 3157147, 2639586, 2216443]⟩,
⟨50208,96814801817,16815525509,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 94698049, 87482490, 87482490, 144432973, 166005497],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800297, 3800297, 3033704, 3033704, 4019684, 6427950, 6427950, 6427950, 3322210, 6427950, 6427950, 6427950, 3322210, 6881611, 4185324, 4549784, 4549784, 2677163, 2304566]⟩,
⟨47855,128645683823,44013821434,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 197874644, 197874644, 202924353, 202924353, 202924353, 151901070, 151901070, 151901070, 202924353, 151901070, 151901070, 151901070, 170456466, 142116029, 86408978, 110606315, 117702809, 143432934, 169760602],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1899269, 1899269, 1838276, 1838276, 1838276, 2539458, 2539458, 2539458, 1838276, 2539458, 2539458, 2539458, 2230441, 2728045, 4609017, 3562847, 3333218, 2699125, 2242030]⟩,
⟨75098,108284791890,31507072331,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 172243401, 172243401, 146055344, 104256327, 104256327, 104256327, 146055344, 104256327, 104256327, 104256327, 146055344, 99704522, 57503469, 93389609, 103806592, 139945617, 167374808],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3019303, 3019303, 2208857, 2208857, 2641534, 3783646, 3783646, 3783646, 2641534, 3783646, 3783646, 3783646, 2641534, 3973676, 7029567, 4251414, 3800261, 2775710, 2281762]⟩]
private theorem success : checkAll pk1_30_30_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_8_0 lg mn ≤ 110895625686088831 := by decide +kernel
theorem cert : Cert pk1_30_30_8_0 ![5000000000000,1490000000000,0,0] 110895625686088831 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_8_0 110895625686088831 ≤ 113413543020612963 := by decide +kernel
end pk1_30_30_8_0_v

namespace pk2_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1260775250148,0,0,274544896],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![876139707818,124182151234,6712590639,53613024],
![0,0,0,0],
![0,0,0,0],
![0,0,0,857103734],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10506813653,0,230460316],
![0,0,0,0],
![0,452434168987,76565690129,1388144130],
![8489993979304,0,0,0],
![38558561787600,0,0,0],
![0,914395726760,58197298670,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3007890493508,140407672950,27052996377,370674414]
  | some i => match i.val with
    | 1 => ![448875083390,132357739411,16761868599,401976932]
    | 3 => ![414177904920,132357739411,16761868599,437366520]
    | 4 => ![414177904920,132357739411,16761868599,437366520]
    | 5 => ![2515094967228,133062084560,22620791129,471966102]
    | 7 => ![2784077963508,136754109870,25040025262,404198046]
    | 9 => ![2702424248298,135421220684,28483599262,416428398]
    | 10 => ![2779977622508,136687175202,25003147762,404812602]
    | 12 => ![2595580346868,133948764260,27432760747,434875662]
    | 13 => ![2746833649508,136146113154,24705050662,413159202]
    | 15 => ![2961593612508,133079787522,22635285562,471112902]
    | 16 => ![4699552646808,153648158354,44593366762,361332198]
    | 17 => ![3336006374590,134916500790,24027580292,432128502]
    | 18 => ![2806354142508,137117743236,25240377862,400861332]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132356959408,16760790180,140361184,2766584,103142248,3828346,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 143559294, 143559294, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 111155610, 111155610, 147760845, 175818840],[4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 2696350, 2696350, 3240832, 5204056, 5204056, 5204056, 2696350, 5204056, 5204056, 5204056, 2696350, 5575759, 6317137, 3543747, 3543747, 2608408, 2165671]⟩,
⟨67524,132356959408,16760790180,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 141632958, 141632958, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 111155610, 147657552, 175818840],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 2738654, 2738654, 3240832, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5575759, 6405038, 3543747, 3543747, 2610129, 2165671]⟩,
⟨67524,132356959408,16760790180,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 141632958, 141632958, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 111155610, 147657552, 175818840],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 2738654, 2738654, 3240832, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5575759, 6405038, 3543747, 3543747, 2610129, 2165671]⟩,
⟨52162,133061304557,22619769175,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 181070145, 181070145, 151202904, 96174912, 96174912, 96174912, 181070145, 96174912, 96174912, 96174912, 181070145, 89979596, 83680464, 117647793, 117647793, 150158644, 177529923],[2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2102243, 2102243, 2551085, 4122890, 4122890, 4122890, 2102243, 4122890, 4122890, 4122890, 2102243, 4423654, 4771302, 3334759, 3334759, 2568476, 2145004]⟩,
⟨53724,136753329867,25038999130,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 170456466, 196003689, 163673183, 104106827, 104106827, 104106827, 196003689, 104106827, 104106827, 104106827, 170456466, 97400559, 90317759, 120353562, 120353562, 150959403, 178077750],[2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2230441, 1921868, 2343408, 3788844, 3788844, 3788844, 1921868, 3788844, 3788844, 3788844, 2230441, 4071076, 4406574, 3258997, 3258997, 2555140, 2138387]⟩,
⟨51492,135420440681,28482580278,0,0,0,0,[150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 198676650, 170456466, 181423565, 107963670, 107963670, 107963670, 198676650, 107963670, 107963670, 107963670, 170456466, 107963670, 88302912, 121499625, 122143677, 150716321, 177911449],[2570541, 2570541, 2570541, 2570541, 2570541, 2570541, 2570541, 2570541, 1889582, 2230441, 2097974, 3654735, 3654735, 3654735, 1889582, 3654735, 3654735, 3654735, 2230441, 3654735, 4508344, 3226906, 3208873, 2559189, 2140396]⟩,
⟨54930,136686395199,25002124344,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 170456466, 195776049, 163483092, 103985917, 103985917, 103985917, 195776049, 103985917, 103985917, 103985917, 170456466, 97287437, 90216583, 120312587, 120312587, 150947196, 178069399],[2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2230441, 1924617, 2346574, 3793048, 3793048, 3793048, 1924617, 3793048, 3793048, 3793048, 2230441, 4075858, 4411684, 3260144, 3260144, 2555344, 2138488]⟩,
⟨51440,133947984257,27431734415,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 192744835, 192744835, 176006872, 104740239, 104740239, 104740239, 192744835, 104740239, 104740239, 104740239, 192744835, 104740239, 85666484, 119337623, 119337623, 150398248, 177693844],[2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 1961230, 1961230, 2163400, 3766819, 3766819, 3766819, 1961230, 3766819, 3766819, 3766819, 1961230, 3766819, 4653179, 3287443, 3287443, 2564486, 2143024]⟩,
⟨59598,136145333151,24703988674,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 146945235, 146945235, 161946510, 103008550, 103008550, 103008550, 193935945, 103008550, 103008550, 103008550, 170456466, 96373030, 89398739, 119981368, 119981368, 150848527, 178001896],[2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2621991, 2621991, 2372164, 3833998, 3833998, 3833998, 1946843, 3833998, 3833998, 3833998, 2230441, 4114514, 4452994, 3269418, 3269418, 2556987, 2139303]⟩,
⟨49350,133079007519,22634275538,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 181159617, 181159617, 151277618, 96222435, 96222435, 96222435, 181159617, 96222435, 96222435, 96222435, 181159617, 90024057, 94698049, 117681629, 117681629, 151487865, 178439289],[2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2101162, 2101162, 2549841, 4120881, 4120881, 4120881, 2101162, 4120881, 4120881, 4120881, 2101162, 4421409, 4185324, 3333811, 3333811, 2546339, 2134020]⟩,
⟨29424,153647378351,44592442532,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 250671240, 170456466, 202924353, 168216143, 168216143, 168216143, 250671240, 168216143, 168216143, 146945235, 170456466, 157380134, 137583089, 141605620, 142079497, 156661748, 181978920],[1838276, 1838276, 2230441, 2230441, 1838276, 1838276, 1838276, 1838276, 1445062, 2230441, 1838276, 2267751, 2267751, 2267751, 1445062, 2267751, 2267751, 2621991, 2230441, 2448211, 2827593, 2739255, 2728848, 2460175, 2091266]⟩,
⟨50208,134915720787,24026562946,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 170456466, 170456466, 158454395, 100787336, 100787336, 100787336, 189754029, 100787336, 100787336, 100787336, 189754029, 94294900, 103936881, 119228623, 119228623, 152602487, 175818840],[2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2230441, 2230441, 2430321, 3927900, 3927900, 3927900, 1997354, 3927900, 3927900, 3927900, 1997354, 4205687, 3794753, 3290495, 3290495, 2527777, 2165671]⟩,
⟨47855,137116963233,25239370057,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 197240434, 197240434, 164705929, 104763721, 104763721, 104763721, 170456466, 104763721, 104763721, 104763721, 170456466, 98015138, 90867437, 120576176, 120576176, 151025719, 178123119],[2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 1906929, 1906929, 2326209, 3766003, 3766003, 3766003, 2230441, 3766003, 3766003, 3766003, 2230441, 4045094, 4378809, 3252763, 3252763, 2554036, 2137839]⟩,
⟨67749,140406892947,27051868806,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 202924353, 170456466, 174049323, 110706733, 110706733, 110706733, 202924353, 110706733, 110706733, 110706733, 202924353, 103575317, 95840450, 122590196, 122590196, 151625690, 178533580],[2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 1838276, 2230441, 2187044, 3559355, 3559355, 3559355, 1838276, 3559355, 3559355, 3559355, 1838276, 3810038, 4137029, 3196370, 3196370, 2544044, 2132881]⟩]
private theorem success : checkAll pk2_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_0_0_0_0 lg mn ≤ 130074862106006727 := by decide +kernel
theorem cert : Cert pk2_0_0_0_0 ![5000000000000,1490000000000,0,0] 130074862106006727 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_0_0_0_0 130074862106006727 ≤ 132550524178256539 := by decide +kernel
end pk2_0_0_0_0_v

namespace pk2_12_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531543713518,111907652437,1023792899,174340332],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1046929442],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8981691317,195754122,235572566],
![0,0,0,0],
![0,479335699754,75610871087,1304830006],
![8414589277490,0,0,0],
![39450398775180,0,0,0],
![0,910805413415,62492920230,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223504749022,127553187128,24831654422,407668086]
  | some i => match i.val with
    | 1 => ![448875073000,122846143122,18914109562,401976846]
    | 3 => ![414177910492,122846143122,18914109562,437366520]
    | 4 => ![414177910492,122846143122,18914109562,437366520]
    | 5 => ![1829428115042,119847224912,20430687722,524335360]
    | 7 => ![2008419219042,122981401440,22429622373,454971114]
    | 9 => ![1813238928702,119675100760,25926741122,516459460]
    | 10 => ![2006541144042,122945750136,22408647859,455559160]
    | 12 => ![1703874014042,120107489762,25924650769,550915960]
    | 13 => ![2010515848512,123021217344,22453038122,454456926]
    | 15 => ![3306189580062,119729106820,20328747752,527880460]
    | 16 => ![3680602368890,147203097932,43794530621,361332198]
    | 17 => ![3209849248422,121406921582,21503509322,487032160]
    | 18 => ![3141821524042,125320071630,23822787722,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122845363119,18913031143,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 102526396, 106382697, 147760845, 175818840],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 3213618, 3213618, 3843972, 6156526, 6156526, 6156526, 3213618, 6156526, 6156526, 6156526, 3213618, 6527205, 9319026, 3854381, 3709708, 2608408, 2165671]⟩,
⟨67524,122845363119,18913031143,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106382697, 147657552, 175818840],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 3869149, 3709708, 2610129, 2165671]⟩,
⟨67524,122845363119,18913031143,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106382697, 147657552, 175818840],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 3869149, 3709708, 2610129, 2165671]⟩,
⟨52162,119846444909,20429665768,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 132434973, 132434973, 110590029, 70342470, 70342470, 70342470, 132434973, 70342470, 70342470, 70342470, 133643332, 66411680, 58258197, 108067784, 108067784, 149522073, 177094423],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2940651, 2940651, 3563413, 5708305, 5708305, 5708305, 2940651, 5708305, 5708305, 5708305, 2914114, 6059716, 6932468, 3651115, 3651115, 2579077, 2150264]⟩,
⟨53724,122980621437,22428596241,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 144774077, 144774077, 120893817, 76896355, 76896355, 76896355, 144774077, 76896355, 76896355, 76896355, 145982436, 72543382, 62674894, 110284425, 110288822, 150054927, 177458967],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2669672, 2669672, 3243869, 5208828, 5208828, 5208828, 2669672, 5208828, 5208828, 5208828, 2643135, 5533093, 6433234, 3574039, 3573886, 2570203, 2145861]⟩,
⟨51492,119674320757,25925722138,0,0,0,0,[124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 161642250, 161642250, 138920201, 88362318, 88362318, 88362318, 161642250, 88362318, 88362318, 88362318, 161642250, 83270739, 57858719, 108319457, 114174510, 149473878, 177061451],[3128917, 3128917, 3128917, 3128917, 3128917, 3128917, 3128917, 3128917, 2377231, 2377231, 2798229, 4505344, 4505344, 4505344, 2377231, 4505344, 4505344, 4505344, 2377231, 4795672, 6983862, 3642364, 3438775, 2579880, 2150662]⟩,
⟨54930,122944970133,22407624441,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 144644605, 144644605, 120785701, 76827586, 76827586, 76827586, 144644605, 76827586, 76827586, 76827586, 145852964, 72479043, 62628550, 110265517, 110265517, 150049336, 177455142],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2672515, 2672515, 3246897, 5213585, 5213585, 5213585, 2672515, 5213585, 5213585, 5213585, 2645979, 5538215, 6437992, 3574697, 3574697, 2570296, 2145907]⟩,
⟨51440,120106709759,25923624437,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 138909427, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 83264328, 55160083, 107218431, 114172187, 149148299, 176838712],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2502788, 2502788, 2798466, 4737967, 4737967, 4737967, 2502788, 4737967, 4737967, 4737967, 2502788, 4796053, 7333633, 3680649, 3438856, 2585302, 2153353]⟩,
⟨59598,123020437341,22451976134,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 144918619, 144918619, 121014517, 76973128, 76973128, 76973128, 144918619, 76973128, 76973128, 76973128, 146126978, 72615209, 62726632, 110305534, 110314840, 150061169, 177463237],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2666498, 2666498, 3240490, 5203517, 5203517, 5203517, 2666498, 5203517, 5203517, 5203517, 2639961, 5527375, 6427922, 3573305, 3572982, 2570099, 2145809]⟩,
⟨49350,119728326817,20327737728,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 131805715, 131805715, 110064566, 70008242, 70008242, 70008242, 131805715, 70008242, 70008242, 70008242, 133014074, 66098981, 94698049, 107954517, 107954517, 153918374, 177390660],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2954470, 2954470, 3581684, 5734912, 5734912, 5734912, 2954470, 5734912, 5734912, 5734912, 2927933, 6088101, 4185324, 3655054, 3655054, 2505862, 2146686]⟩,
⟨29424,147202317929,43793606391,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 250671240, 170456466, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 202924353, 138079910, 103936881, 127119050, 134027609, 155032996, 180864635],[1838276, 2230441, 2230441, 1838276, 1838276, 1838276, 2230441, 1838276, 1445062, 2230441, 1838276, 2621991, 2621991, 2621991, 1838276, 2621991, 2621991, 2621991, 1838276, 2816683, 3794753, 3069561, 2905675, 2487300, 2104725]⟩,
⟨50208,121406141579,21502491976,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 139057329, 139057329, 116120038, 73859919, 73859919, 73859919, 139057329, 73859919, 73859919, 73859919, 140265688, 69702544, 92320801, 109259808, 109259808, 153631570, 176354748],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2795218, 2795218, 3377536, 5428286, 5428286, 5428286, 2795218, 5428286, 5428286, 5428286, 2768681, 5760998, 4305400, 3609667, 3609667, 2510639, 2159198]⟩,
⟨47855,125319291627,23821779917,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 153373862, 153373862, 128075081, 81464110, 81464110, 81464110, 153373862, 81464110, 81464110, 81464110, 154582221, 76816895, 90642184, 111836784, 111836784, 153429052, 179767322],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2514931, 2514931, 3042792, 4903126, 4903126, 4903126, 2514931, 4903126, 4903126, 4903126, 2494807, 5214325, 4390187, 3520061, 3520061, 2514011, 2117979]⟩,
⟨67749,127552407125,24830526851,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 159601435, 159601435, 133275425, 84771870, 84771870, 84771870, 159601435, 84771870, 84771870, 84771870, 160809794, 79911578, 67982244, 112449790, 112957747, 150695234, 177897023],[2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2411218, 2411218, 2922194, 4706388, 4706388, 4706388, 2411218, 4706388, 4706388, 4706388, 2391094, 5000243, 5917153, 3498746, 3481084, 2559540, 2140570]⟩]
private theorem success : checkAll pk2_12_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_0_0_0 lg mn ≤ 119184614322216124 := by decide +kernel
theorem cert : Cert pk2_12_0_0_0 ![5000000000000,1490000000000,0,0] 119184614322216124 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_0_0_0 119184614322216124 ≤ 121660276394465936 := by decide +kernel
end pk2_12_0_0_0_v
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

namespace pk2_12_12_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![341958241598,97341269514,0,223725534],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1141980760],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8323041576,0,275874176],
![0,0,0,0],
![291506255276,509681274664,71454567392,1342621319],
![7979316136118,0,0,0],
![40066547334360,0,0,0],
![0,907649509281,67266666769,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741231963008,118010609730,24692160238,435669624]
  | some i => match i.val with
    | 1 => ![448875089306,120185094434,19516213834,401976920]
    | 3 => ![414177904920,120185112394,19516213834,437366520]
    | 4 => ![414177904920,120185112394,19516213834,437366520]
    | 5 => ![1414063684848,111023876122,19516213834,557477470]
    | 7 => ![1541862389670,112729650366,20639716943,495970117]
    | 9 => ![1387899990858,109523866098,22462049338,554944417]
    | 10 => ![1541110221408,112713796908,20629647063,496258117]
    | 12 => ![1327238383878,108655898495,22005231396,582450696]
    | 13 => ![1561969560588,113153564028,20908874456,488433510]
    | 15 => ![2890984379674,110373635345,19686389038,537857160]
    | 16 => ![4034048715878,142783884042,53813803528,424763298]
    | 17 => ![2845351001598,111364305984,19772800139,528985717]
    | 18 => ![2707606831938,118945588740,23769990606,425535228]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120184314431,19515135415,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 100598977, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 96323350, 101078534, 147760845, 175818840],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 3682319, 3682319, 3935863, 6847031, 6847031, 6847031, 3682319, 6847031, 6847031, 6847031, 3682319, 6847031, 10401654, 4116615, 3915590, 2608408, 2165671]⟩,
⟨67524,120184332391,19515135415,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100598977, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 101078534, 147657552, 175818840],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3935863, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4131382, 3915590, 2610129, 2165671]⟩,
⟨67524,120184332391,19515135415,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100598977, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 101078534, 147657552, 175818840],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3935863, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4131382, 3915590, 2610129, 2165671]⟩,
⟨52162,111023096119,19515191880,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 120470379, 120470379, 100598977, 63987513, 63987513, 63987513, 120470379, 63987513, 63987513, 63987513, 120470379, 59865618, 50523811, 100944771, 101078534, 149127419, 175818840],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3255726, 3255726, 3935863, 6298471, 6298471, 6298471, 3255726, 6298471, 6298471, 6298471, 3255726, 6745572, 8026369, 3921244, 3915590, 2585650, 2165671]⟩,
⟨53724,112728870363,20638690811,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671130, 67671130, 67671130, 127405584, 67671130, 67671130, 67671130, 127405584, 63311946, 53677314, 102231379, 102326871, 149507874, 175818840],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3709446, 5945393, 5945393, 5945393, 3061538, 5945393, 5945393, 5945393, 3061538, 6367830, 7545293, 3866853, 3862816, 2579314, 2165671]⟩,
⟨51492,109523086095,22461030354,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 138654547, 138654547, 115783694, 73645989, 73645989, 73645989, 138654547, 73645989, 73645989, 73645989, 138654547, 68901922, 49878209, 100681369, 104351685, 149049530, 176771140],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2804063, 2804063, 3386954, 5445316, 5445316, 5445316, 2804063, 5445316, 5445316, 5445316, 2804063, 5833672, 8132080, 3932380, 3780330, 2586947, 2154169]⟩,
⟨54930,112713016905,20628623645,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638114, 67638114, 67638114, 127343424, 67638114, 67638114, 67638114, 127343424, 63281057, 53658752, 102223806, 102315682, 149505635, 175818840],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3711251, 5948390, 5948390, 5948390, 3063279, 5948390, 5948390, 5948390, 3063279, 6371001, 7547942, 3867173, 3863289, 2579351, 2165671]⟩,
⟨51440,108655118492,22004205064,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 135834686, 135834686, 113428964, 72148226, 72148226, 72148226, 135834686, 72148226, 72148226, 72148226, 135834686, 67500641, 48381351, 100070660, 103844109, 148868940, 176647593],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2865990, 2865990, 3464699, 5564551, 5564551, 5564551, 2865990, 5564551, 5564551, 5564551, 2865990, 5960869, 8391225, 3958197, 3798675, 2589954, 2155661]⟩,
⟨59598,113152784025,20907812468,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553613, 68553613, 68553613, 129067050, 68553613, 68553613, 68553613, 129067050, 64137583, 54173467, 102433806, 102625935, 149567733, 177125660],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3661204, 5865289, 5865289, 5865289, 3015017, 5865289, 5865289, 5865289, 3015017, 6283063, 7474469, 3858296, 3850173, 2578317, 2149887]⟩,
⟨49350,110372855342,19685379014,0,0,0,0,[118171268, 118171268, 118171268, 118171268, 118171268, 118171268, 118171268, 118171268, 121520842, 121520842, 101476167, 64545463, 64545463, 64545463, 121520842, 64545463, 64545463, 64545463, 121520842, 60387627, 86967597, 101267618, 101267618, 153524194, 176007923],[3320101, 3320101, 3320101, 3320101, 3320101, 3320101, 3320101, 3320101, 3226312, 3226312, 3898780, 6241187, 6241187, 6241187, 3226312, 6241187, 6241187, 6241187, 3226312, 6685387, 4575791, 3907596, 3907596, 2512427, 2163387]⟩,
⟨29424,142783104039,53812879298,0,0,0,0,[202924353, 202924353, 146945235, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 250671240, 202924353, 176438627, 176438627, 176438627, 146945235, 176438627, 176438627, 176438627, 250671240, 146945235, 115173298, 127321345, 139186967, 156927082, 182160445],[1838276, 1838276, 2621991, 2230441, 2230441, 1838276, 1838276, 1838276, 1838276, 1445062, 1838276, 2158185, 2158185, 2158185, 2621991, 2158185, 2158185, 2158185, 1445062, 2621991, 3404045, 3063897, 2792371, 2455756, 2089074]⟩,
⟨50208,111363525981,19771782793,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828779, 64828779, 64828779, 122054244, 64828779, 64828779, 64828779, 122054244, 60652692, 85841569, 101363630, 101363630, 153388344, 176103936],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3879950, 6212100, 6212100, 6212100, 3211377, 6212100, 6212100, 6212100, 3211377, 6654827, 4642765, 3903537, 3903537, 2514689, 2162228]⟩,
⟨47855,118944808737,23768982801,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 122525661, 77934322, 77934322, 77934322, 146728261, 77934322, 77934322, 77934322, 146728261, 72914013, 82442661, 105804953, 105804953, 152978281, 179458934],[2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 3198177, 5137024, 5137024, 5137024, 2626756, 5137024, 5137024, 5137024, 2626756, 5503588, 4844924, 3729797, 3729797, 2521518, 2121704]⟩,
⟨67749,118009829727,24691032667,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 152420664, 152420664, 127279111, 80957828, 80957828, 80957828, 152420664, 80957828, 80957828, 80957828, 152420664, 75742753, 58596861, 104238523, 106829586, 150101395, 177490757],[2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2530805, 2530805, 3065079, 4933239, 4933239, 4933239, 2530805, 4933239, 4933239, 4933239, 2530805, 5288631, 6891854, 3784265, 3694169, 2569429, 2145477]⟩]
private theorem success : checkAll pk2_12_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_0_0 lg mn ≤ 112909271986603714 := by decide +kernel
theorem cert : Cert pk2_12_12_0_0 ![5000000000000,1490000000000,0,0] 112909271986603714 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_0_0 112909271986603714 ≤ 115384934058853526 := by decide +kernel
end pk2_12_12_0_0_v

namespace pk2_12_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180506381612,83656377743,0,259090201],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339256017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12923789264,0,303154738],
![0,0,0,0],
![638222129870,1445541279829,138498834060,1370097036],
![7391752204988,0,0,0],
![39915094161120,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253134322700,106648461434,26906909463,473265714]
  | some i => match i.val with
    | 1 => ![448875089306,128949087869,17533136924,401976795]
    | 3 => ![414177907548,119094970058,19762882170,437366799]
    | 4 => ![414177907548,128949087871,17533136840,437366799]
    | 5 => ![1000409411010,98336292359,17533136924,600726564]
    | 7 => ![1080879674700,100361252442,18627934828,552504510]
    | 9 => ![982779510570,97573249946,18639872070,611291394]
    | 10 => ![1081006510860,100364851066,18630121018,552428370]
    | 12 => ![948615116340,96815421224,18042786344,635436036]
    | 13 => ![1112524087000,101463003874,20130705178,537029946]
    | 15 => ![3019004794950,98336292359,17533136924,595205950]
    | 16 => ![2709412716000,140296980935,51989239389,361332198]
    | 17 => ![2679136443794,99041368858,17827552040,580335074]
    | 18 => ![2385616258050,111932185584,25847734470,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,128948307866,17532058505,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 90376945, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 89471470, 173368745, 145283841, 173368310],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 4362297, 4362297, 4403584, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 4449320, 2195265, 2658477, 2195270]⟩,
⟨67524,119094190055,19761803751,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89122158, 175846240, 145180548, 173368310],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4466964, 2165340, 2660746, 2195270]⟩,
⟨67524,128948307868,17532058421,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89122158, 173368745, 145180548, 173368310],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4466964, 2195265, 2660746, 2195270]⟩,
⟨52162,98335512356,17532114970,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108229181, 108229181, 90376945, 57485638, 57485638, 57485638, 108229181, 57485638, 57485638, 57485638, 108229181, 53782573, 44888167, 92730192, 173368745, 146247459, 173368310],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3645503, 3645503, 4403584, 7031861, 7031861, 7031861, 3645503, 7031861, 7031861, 7031861, 3645503, 7530267, 9060620, 4284721, 2195265, 2637315, 2195270]⟩,
⟨53724,100360472439,18626908696,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 93540322, 174585187, 146487018, 174262111],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 4129429, 6606120, 6606120, 6606120, 3410517, 6606120, 6606120, 6606120, 3410517, 7076220, 8668624, 4243801, 2180572, 2632054, 2184474]⟩,
⟨51492,97572469943,18638853086,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 92552704, 174598451, 146194975, 174062314],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3407954, 3407954, 4126828, 6601608, 6601608, 6601608, 3407954, 6601608, 6601608, 6601608, 3407954, 7071509, 9150424, 4293686, 2180412, 2638468, 2186888]⟩,
⟨54930,100364071063,18629097600,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 93541600, 174587616, 146487395, 174262369],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 4128952, 6605294, 6605294, 6605294, 3410047, 6605294, 6605294, 6605294, 3410047, 7075357, 8668031, 4243737, 2180543, 2632046, 2184471]⟩,
⟨51440,96814641221,18041760012,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 92208756, 173935022, 146093268, 173934587],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3536112, 3536112, 4270891, 6827317, 6827317, 6827317, 3536112, 6827317, 6827317, 6827317, 3536112, 7307147, 9330168, 4311059, 2188425, 2640701, 2188430]⟩,
⟨59598,101462223871,20129643190,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 93858901, 176254932, 146581223, 174326560],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3149516, 3149516, 3801957, 6096881, 6096881, 6096881, 3149516, 6096881, 6096881, 6096881, 3149516, 6528246, 8520722, 4227710, 2160404, 2629985, 2183696]⟩,
⟨49350,98335512356,17532126900,0,0,0,0,[107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 108229181, 108229181, 90376945, 57485638, 57485638, 57485638, 108229181, 57485638, 57485638, 57485638, 108229181, 53782573, 94698049, 113052303, 173368745, 152256793, 173368310],[3674106, 3674106, 3674106, 3674106, 3674106, 3674106, 3674106, 3674106, 3645503, 3645503, 4403584, 7031861, 7031861, 7031861, 3645503, 7031861, 7031861, 7031861, 3645503, 7530267, 4185324, 3477796, 2195265, 2533534, 2195270]⟩,
⟨29424,140296200932,51988315159,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 87058704, 109935500, 202924353, 151335141, 177578879],[2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 4571190, 3586172, 1838276, 2548883, 2144413]⟩,
⟨50208,99040588855,17826534694,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 86311625, 109630696, 173695873, 151245009, 173695438],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 4326930, 6908679, 6908679, 6908679, 3582310, 6908679, 6908679, 6908679, 3582310, 7401351, 4614807, 3596770, 2191314, 2550384, 2191319]⟩,
⟨47855,111931405581,25846726665,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159553856, 159553856, 133235694, 84746613, 84746613, 84746613, 159553856, 84746613, 84746613, 84746613, 159553856, 79287473, 79068859, 106675694, 182607187, 150371203, 176919415],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2412010, 2412010, 2923066, 4707890, 4707890, 4707890, 2412010, 4707890, 4707890, 4707890, 2412010, 5043417, 5058540, 3699520, 2083678, 2564936, 2152378]⟩,
⟨67749,106647681431,26905781892,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 152514967, 152514967, 138695360, 84560616, 84560616, 84560616, 152514967, 84560616, 84560616, 84560616, 152514967, 80868721, 51124285, 95274488, 183784048, 146999818, 174612935],[2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2529234, 2529234, 2803167, 4718953, 4718953, 4718953, 2529234, 4718953, 4718953, 4718953, 2529234, 4938538, 7931753, 4160955, 2069463, 2621082, 2180237]⟩]
private theorem success : checkAll pk2_12_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_12_0 lg mn ≤ 106491757424121462 := by decide +kernel
theorem cert : Cert pk2_12_12_12_0 ![5000000000000,1490000000000,0,0] 106491757424121462 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_12_0 106491757424121462 ≤ 108967419496371274 := by decide +kernel
end pk2_12_12_12_0_v

namespace pk2_12_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![869899335224,133717478341,3030949629,131690866],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2672863650],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9681202072,0,0],
![0,0,0,0],
![126087144490,480155156207,73558846086,0],
![8511240036336,0,0,0],
![39450398775180,0,0,0],
![0,911845008008,64161947809,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253134322700,106648461434,26906909715,473265890]
  | some i => match i.val with
    | 1 => ![448875089306,129158710505,17485704376,401976795]
    | 3 => ![414177904920,119289021838,19718973315,437366520]
    | 4 => ![414177904920,129158710505,17485704376,437366520]
    | 5 => ![1000409411010,98477755417,17485704376,600726564]
    | 7 => ![1080879674700,100361252442,18627934815,552504590]
    | 9 => ![982779510570,97573249946,18639871872,611291394]
    | 10 => ![1081006480536,100364851066,18630121153,552428990]
    | 12 => ![948615112200,96815629517,18042786376,635436036]
    | 13 => ![1112524087000,101463003874,20130705315,537029946]
    | 15 => ![2841746767500,98477755417,17485704418,592221590]
    | 16 => ![3671526765450,137816860676,48958299342,361332198]
    | 17 => ![1660905884910,99041368858,17827551717,580335290]
    | 18 => ![2385616258050,111932185584,25847734297,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129157930502,17484625957,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 126645953, 126645953, 105755899, 58283834, 58283834, 58283834, 126645953, 58283834, 58283834, 58283834, 126645953, 58283834, 41274909, 102526396, 104528222, 147760845, 175818840],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3082808, 3082808, 3731503, 6929169, 6929169, 6929169, 3082808, 6929169, 6929169, 6929169, 3082808, 6929169, 9870641, 3854381, 3774191, 2608408, 2165671]⟩,
⟨67524,119288241835,19717894896,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 140431562, 140431562, 117267593, 56976283, 56976283, 56976283, 140431562, 56976283, 56976283, 56976283, 140431562, 56976283, 40418738, 102177084, 107009632, 147657552, 175818840],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2765038, 2765038, 3345405, 7097392, 7097392, 7097392, 2765038, 7097392, 7097392, 7097392, 2765038, 7097392, 10081600, 3869149, 3687909, 2610129, 2165671]⟩,
⟨67524,129157930502,17484625957,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 126645953, 126645953, 105755899, 56976283, 56976283, 56976283, 126645953, 56976283, 56976283, 56976283, 126645953, 56976283, 40418738, 102177084, 104528222, 147657552, 175818840],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3082808, 3082808, 3731503, 7097392, 7097392, 7097392, 3082808, 7097392, 7097392, 7097392, 3082808, 7097392, 10081600, 3869149, 3774191, 2610129, 2165671]⟩,
⟨52162,98476975414,17484682422,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 49262099, 104528222, 104528222, 148724463, 175818840],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3082808, 3082808, 3731503, 5982020, 5982020, 5982020, 3082808, 5982020, 5982020, 5982020, 3082808, 6406587, 8238745, 3774191, 3774191, 2592360, 2165671]⟩,
⟨53724,100360472439,18626908683,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 133696758, 133696758, 111643684, 71012647, 71012647, 71012647, 133696758, 71012647, 71012647, 71012647, 133696758, 66438213, 51247744, 105797367, 105797367, 148964022, 176712641],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 2912941, 2912941, 3526776, 5654953, 5654953, 5654953, 2912941, 5654953, 5654953, 5654953, 2912941, 6057308, 7912299, 3730061, 3730061, 2588371, 2154875]⟩,
⟨51492,97572469943,18638852888,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 133770444, 133770444, 111705216, 69817561, 69817561, 69817561, 133770444, 69817561, 69817561, 69817561, 133770444, 66474830, 48827072, 105607630, 105810630, 148671979, 176512844],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 2911323, 2911323, 3524636, 5750557, 5750557, 5750557, 2911323, 5750557, 5750557, 5750557, 2911323, 6053984, 8314059, 3736659, 3729600, 2593235, 2157289]⟩,
⟨54930,100364071063,18629097735,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 133710254, 133710254, 111654954, 71019816, 71019816, 71019816, 133710254, 71019816, 71019816, 71019816, 133710254, 66444920, 51250874, 105799796, 105799796, 148964399, 175818840],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 2912645, 2912645, 3526384, 5654382, 5654382, 5654382, 2912645, 5654382, 5654382, 5654382, 2912645, 6056699, 7911806, 3729977, 3729977, 2588365, 2165671]⟩,
⟨51440,96814849514,18041760044,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 130084730, 130084730, 108627455, 68530087, 68530087, 68530087, 130084730, 68530087, 68530087, 68530087, 130084730, 64643279, 47984048, 105147202, 105147202, 148570272, 176437820],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 2992265, 2992265, 3631655, 5867424, 5867424, 5867424, 2992265, 5867424, 5867424, 5867424, 2992265, 6231145, 8460008, 3752668, 3752668, 2594928, 2158195]⟩,
⟨59598,101462223871,20129643327,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 142973118, 142973118, 119389923, 74706939, 74706939, 74706939, 142973118, 74706939, 74706939, 74706939, 142973118, 71047938, 52028586, 106913827, 107467112, 149058227, 176777090],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2709223, 2709223, 3285979, 5360856, 5360856, 5360856, 2709223, 5360856, 5360856, 5360856, 2709223, 5652144, 7789262, 3691240, 3672002, 2586802, 2154097]⟩,
⟨49350,98476975414,17484694394,0,0,0,0,[107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 94698049, 104528222, 104528222, 154206102, 175818840],[3655684, 3655684, 3655684, 3655684, 3655684, 3655684, 3655684, 3655684, 3082808, 3082808, 3731503, 5982020, 5982020, 5982020, 3082808, 5982020, 5982020, 5982020, 3082808, 6406587, 4185324, 3774191, 3774191, 2501071, 2165671]⟩,
⟨29424,137816080673,48957375112,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 146945235, 170456466, 202924353, 159476141, 115173298, 132676463, 139497772, 156676347, 181988908],[1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2621991, 2230441, 1838276, 2413305, 3404045, 2935348, 2785545, 2459932, 2091146]⟩,
⟨50208,99040588855,17826534371,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 128756122, 128756122, 107517998, 68388441, 68388441, 68388441, 128756122, 68388441, 68388441, 68388441, 128756122, 63983050, 65560191, 104908052, 104908052, 150690753, 176198670],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3023723, 3023723, 3670232, 5880282, 5880282, 5880282, 3023723, 5880282, 5880282, 5880282, 3023723, 6298929, 6137008, 3760984, 3760984, 2559614, 2161083]⟩,
⟨47855,111931405581,25846726492,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 178263422, 178263422, 148859146, 94684121, 94684121, 94684121, 178263422, 94684121, 94684121, 94684121, 170456466, 88584837, 83442791, 113819366, 113819366, 152848207, 179369945],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2136144, 2136144, 2590117, 4186028, 4186028, 4186028, 2136144, 4186028, 4186028, 4186028, 2230441, 4494104, 4785439, 3451124, 3451124, 2523685, 2122779]⟩,
⟨67749,106647681431,26905782144,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 184801540, 170456466, 154318812, 80005789, 80005789, 80005789, 170456466, 80005789, 80005789, 80005789, 129133695, 80005789, 55498217, 108329414, 114996228, 149476822, 177063465],[2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2057173, 2230441, 2499194, 4993726, 4993726, 4993726, 2230441, 4993726, 4993726, 4993726, 3013150, 4993726, 7287552, 3642018, 3410202, 2579831, 2150638]⟩]
private theorem success : checkAll pk2_12_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_4_4_0 lg mn ≤ 109590756257981894 := by decide +kernel
theorem cert : Cert pk2_12_4_4_0 ![5000000000000,1490000000000,0,0] 109590756257981894 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_4_4_0 109590756257981894 ≤ 112066418330231706 := by decide +kernel
end pk2_12_4_4_0_v

namespace pk2_12_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55154149061,0,203133479],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047532337],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11726895097,0,266266713],
![0,0,0,0],
![257634986440,1450848241554,137091214372,1536738168],
![7814937864358,0,0,0],
![39491908501750,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223504731862,127553187128,24831654280,407668086]
  | some i => match i.val with
    | 1 => ![448875089306,122728453483,18940756604,401977235]
    | 3 => ![414177904920,122728453483,18940756604,437366520]
    | 4 => ![414177904920,122728453483,18940756604,437366520]
    | 5 => ![1829428115042,119847234307,20430687479,581654191]
    | 7 => ![2008419219042,122981401440,22429622558,454971114]
    | 9 => ![1856219039042,120194128794,25298568120,513011909]
    | 10 => ![2006541144042,122945750136,22408648058,455431842]
    | 12 => ![1703874014042,119989800123,25924651058,571366109]
    | 13 => ![2010515848512,123021217344,22453038224,454456926]
    | 15 => ![3739425135732,119996606691,20328748058,590907351]
    | 16 => ![3954511095968,169860798985,52354180442,297801468]
    | 17 => ![3209849248422,121406823404,21503509228,486464626]
    | 18 => ![3141821524042,125320071630,23822787534,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122727673480,18939678185,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 93731871, 170456466, 145283841, 173368310],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 6492177, 6492177, 6492177, 4673122, 6492177, 6492177, 6492177, 4673122, 6952766, 11063389, 4234126, 2230441, 2658477, 2195270]⟩,
⟨67524,122727673480,18939678185,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4251770, 2195265, 2660746, 2195270]⟩,
⟨67524,122727673480,18939678185,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4251770, 2195265, 2660746, 2195270]⟩,
⟨52162,119846454304,20429665525,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 99687917, 175024224, 147045069, 174643893],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3746912, 6007602, 6007602, 6007602, 3097667, 6007602, 6007602, 6007602, 3097667, 6433658, 7872652, 3974378, 2175269, 2620329, 2179863]⟩,
⟨53724,122980621437,22428596426,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 101489901, 177245263, 147577923, 175008437],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 3391635, 5453779, 5453779, 5453779, 2808459, 5453779, 5453779, 5453779, 2808459, 5842700, 7233796, 3898199, 2148442, 2611455, 2175460]⟩,
⟨51492,120193348791,25297549136,0,0,0,0,[127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 82946068, 82946068, 82946068, 127962154, 82946068, 82946068, 82946068, 127962154, 77602914, 52160439, 99957634, 180432980, 147124825, 174698457],[3045954, 3045954, 3045954, 3045954, 3045954, 3045954, 3045954, 3045954, 3045954, 3045954, 3045954, 4814983, 4814983, 4814983, 3045954, 4814983, 4814983, 4814983, 3045954, 5159950, 7768486, 3962976, 2109939, 2619000, 2179204]⟩,
⟨54930,122944970133,22407624640,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 101470993, 177221958, 147572332, 175004612],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 3394662, 5459253, 5459253, 5459253, 2811303, 5459253, 5459253, 5459253, 2811303, 5848540, 7239758, 3898998, 2148724, 2611548, 2175506]⟩,
⟨51440,119989020120,25923624726,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 98423906, 181128628, 146671295, 174388182],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 4692891, 4692891, 4692891, 3340019, 4692891, 4692891, 4692891, 3340019, 5027096, 8387781, 4027814, 2101537, 2628007, 2182952]⟩,
⟨59598,123020437341,22451976236,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 101511009, 177271280, 147584165, 175012707],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 3388255, 5447667, 5447667, 5447667, 2805285, 5447667, 5447667, 5447667, 2805285, 5836180, 7227139, 3897307, 2148128, 2611351, 2175408]⟩,
⟨49350,119995826688,20327738034,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 98629521, 118916720, 174910958, 152731107, 174910522],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3765183, 6037940, 6037940, 6037940, 3115287, 6037940, 6037940, 6037940, 3115287, 6465762, 4019121, 3299229, 2176637, 2525635, 2176642]⟩,
⟨29424,169860018982,52353256212,0,0,0,0,[250671240, 202924353, 250671240, 202924353, 250671240, 202924353, 250671240, 202924353, 250671240, 170456466, 202924353, 171652994, 171652994, 171652994, 170456466, 171652994, 171652994, 171652994, 250671240, 160595590, 103936881, 121082088, 202924353, 153371415, 178971964],[1445062, 1838276, 1445062, 1838276, 1445062, 1838276, 1445062, 1838276, 1445062, 2230441, 1838276, 2215989, 2215989, 2215989, 2230441, 2215989, 2215989, 2215989, 1445062, 2394662, 3794753, 3238598, 1838276, 2514971, 2127586]⟩,
⟨50208,121406043401,21502491882,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 85561961, 113585240, 176216248, 151154566, 176215813],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 3554625, 5695505, 5695505, 5695505, 2934005, 5695505, 5695505, 5695505, 2934005, 6100568, 4659395, 3459265, 2160871, 2551890, 2160876]⟩,
⟨47855,125319291627,23821779729,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 147054153, 147054153, 122797798, 78107443, 78107443, 78107443, 147054153, 78107443, 78107443, 78107443, 147054153, 73075980, 83883344, 112900375, 178793224, 150952048, 177316792],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2620177, 2620177, 3190557, 5125048, 5125048, 5125048, 2620177, 5125048, 5125048, 5125048, 2620177, 5490694, 4759236, 3483078, 2129745, 2555263, 2147578]⟩,
⟨67749,127552407125,24830526709,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 127998142, 81415203, 81415203, 81415203, 146945235, 81415203, 81415203, 81415203, 153281726, 76170663, 61223404, 103655265, 179914187, 148218230, 175446493],[2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 3044946, 4906035, 4906035, 4906035, 2621991, 4906035, 4906035, 4906035, 2516465, 5259029, 6589026, 3806659, 2116205, 2600791, 2170169]⟩]
private theorem success : checkAll pk2_12_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_8_8_0 lg mn ≤ 115904892478738530 := by decide +kernel
theorem cert : Cert pk2_12_8_8_0 ![5000000000000,1490000000000,0,0] 115904892478738530 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_8_8_0 115904892478738530 ≤ 118380554550988342 := by decide +kernel
end pk2_12_8_8_0_v

namespace pk2_13_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531543713518,111907652437,1023792899,179933382],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1053058412],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8981691317,195754122,235572567],
![0,0,0,0],
![0,479280913806,75944343187,1293234656],
![8414589277490,0,0,0],
![39450398775180,0,0,0],
![0,910860199363,62159448130,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067104700800,124095708210,23085011322,440578224]
  | some i => match i.val with
    | 1 => ![448875073000,122846143122,18914109822,401976846]
    | 3 => ![414177910492,122846143122,18914109822,437366520]
    | 4 => ![414177910492,122846143122,18914109822,437366520]
    | 5 => ![1829428115042,119847224912,20430687521,512613989]
    | 7 => ![2008419219042,122981401440,22429622373,454971114]
    | 9 => ![1842344522472,120014467830,25501351122,507162689]
    | 10 => ![2006541144042,122945750136,22408647859,455432489]
    | 12 => ![1703874014042,120107489762,25924650822,550789289]
    | 13 => ![2010515848512,123021217344,22453038522,454456926]
    | 15 => ![3065395855662,119729080698,20328747822,516158189]
    | 16 => ![3880717113042,147203097932,49689963522,361332198]
    | 17 => ![2593744288752,121406823404,21503509237,475309889]
    | 18 => ![2570874940042,122734101564,22284165222,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122845363119,18913031403,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 102526396, 106753222, 147760845, 175818840],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 3213618, 3213618, 3843972, 6156526, 6156526, 6156526, 3213618, 6156526, 6156526, 6156526, 3213618, 6527205, 9319026, 3854381, 3696825, 2608408, 2165671]⟩,
⟨67524,122845363119,18913031403,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106753222, 147657552, 175818840],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 3869149, 3696825, 2610129, 2165671]⟩,
⟨67524,122845363119,18913031403,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106753222, 147657552, 175818840],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 3869149, 3696825, 2610129, 2165671]⟩,
⟨52162,119846444909,20429665567,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 132434973, 132434973, 110590029, 70342470, 70342470, 70342470, 132434973, 70342470, 70342470, 70342470, 133643332, 66411680, 58258197, 108438308, 108438308, 149522073, 177094423],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2940651, 2940651, 3563413, 5708305, 5708305, 5708305, 2940651, 5708305, 5708305, 5708305, 2914114, 6059716, 6932468, 3638232, 3638232, 2579077, 2150264]⟩,
⟨53724,122980621437,22428596241,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 144774077, 144774077, 120893817, 76896355, 76896355, 76896355, 144774077, 76896355, 76896355, 76896355, 145982436, 72543382, 62674894, 110284425, 110659347, 150054927, 177458967],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2669672, 2669672, 3243869, 5208828, 5208828, 5208828, 2669672, 5208828, 5208828, 5208828, 2643135, 5533093, 6433234, 3574039, 3561003, 2570203, 2145861]⟩,
⟨51492,120013687827,25500332138,0,0,0,0,[127005679, 127005679, 127005679, 127005679, 127005679, 127005679, 127005679, 127005679, 163648704, 163648704, 136727470, 86967597, 86967597, 86967597, 163648704, 86967597, 86967597, 86967597, 163648704, 81965862, 58576915, 108612477, 114072379, 149560525, 177120729],[3072735, 3072735, 3072735, 3072735, 3072735, 3072735, 3072735, 3072735, 2343816, 2343816, 2846384, 4575791, 4575791, 4575791, 2343816, 4575791, 4575791, 4575791, 2343816, 4873283, 6894154, 3632175, 3442326, 2578437, 2149946]⟩,
⟨54930,122944970133,22407624441,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 144644605, 144644605, 120785701, 76827586, 76827586, 76827586, 144644605, 76827586, 76827586, 76827586, 145852964, 72479043, 62628550, 110265517, 110636042, 150049336, 177455142],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2672515, 2672515, 3246897, 5213585, 5213585, 5213585, 2672515, 5213585, 5213585, 5213585, 2645979, 5538215, 6437992, 3574697, 3561813, 2570296, 2145907]⟩,
⟨51440,120106709759,25923624490,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 138909427, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 83264328, 55160083, 107218431, 114542712, 149148299, 176838712],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2502788, 2502788, 2798466, 4737967, 4737967, 4737967, 2502788, 4737967, 4737967, 4737967, 2502788, 4796053, 7333633, 3680649, 3425972, 2585302, 2153353]⟩,
⟨59598,123020437341,22451976534,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 144918619, 144918619, 121014517, 76973128, 76973128, 76973128, 144918619, 76973128, 76973128, 76973128, 146126978, 72615209, 62726632, 110305534, 110685365, 150061169, 177463237],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2666498, 2666498, 3240490, 5203517, 5203517, 5203517, 2666498, 5203517, 5203517, 5203517, 2639961, 5527375, 6427922, 3573305, 3560098, 2570099, 2145809]⟩,
⟨49350,119728300695,20327737798,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 131805715, 131805715, 110064566, 70008242, 70008242, 70008242, 131805715, 70008242, 70008242, 70008242, 133014074, 66098981, 88756340, 108325042, 108325042, 153201534, 177390660],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2954470, 2954470, 3581684, 5734912, 5734912, 5734912, 2954470, 5734912, 5734912, 5734912, 2927933, 6088101, 4485441, 3642170, 3642170, 2517800, 2146686]⟩,
⟨29424,147202317929,49689039292,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 166274523, 166274523, 166274523, 146945235, 166274523, 166274523, 166274523, 202924353, 156164060, 108874814, 129133695, 140948615, 155628735, 181272201],[1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 2230441, 2230441, 1838276, 2230441, 2300086, 2300086, 2300086, 2621991, 2300086, 2300086, 2300086, 1838276, 2468463, 3623054, 3013150, 2753683, 2477378, 2099803]⟩,
⟨50208,121406043401,21502491891,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 139057329, 139057329, 116120038, 73859919, 73859919, 73859919, 139057329, 73859919, 73859919, 73859919, 140265688, 69702544, 77118094, 109630332, 109630332, 151797433, 178651075],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2795218, 2795218, 3377536, 5428286, 5428286, 5428286, 2795218, 5428286, 5428286, 5428286, 2768681, 5760998, 5193489, 3596783, 3596783, 2541184, 2131462]⟩,
⟨47855,122733321561,22283157417,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 143876192, 143876192, 120144036, 76419446, 76419446, 76419446, 143876192, 76419446, 76419446, 76419446, 145084551, 72097193, 76553780, 110497728, 110497728, 151729351, 178604498],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2689391, 2689391, 3264863, 5241819, 5241819, 5241819, 2689391, 5241819, 5241819, 5241819, 2662854, 5568614, 5232526, 3566622, 3566622, 2542318, 2132025]⟩,
⟨60285,124094928207,23083922937,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 148819687, 148819687, 124272110, 79045171, 79045171, 79045171, 148819687, 79045171, 79045171, 79045171, 150028046, 74553777, 64122992, 110875240, 111387557, 150229633, 177578489],[2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2590775, 2590775, 3149276, 5060179, 5060179, 5060179, 2590775, 5060179, 5060179, 5060179, 2570651, 5373049, 6284562, 3553496, 3535682, 2567294, 2144417]⟩]
private theorem success : checkAll pk2_13_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_0_0_0 lg mn ≤ 115960700506406221 := by decide +kernel
theorem cert : Cert pk2_13_0_0_0 ![5000000000000,1490000000000,0,0] 115960700506406221 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_0_0_0 115960700506406221 ≤ 118352844130826051 := by decide +kernel
end pk2_13_0_0_0_v

namespace pk2_13_12_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![15498108291,65493767887,0,232467254],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1146053236],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11208086742,0,276339959],
![0,0,0,0],
![524933079313,1452874305817,136382466481,1590037707],
![7391752204988,0,0,0],
![39915094161120,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1610751221384,114471738774,21561877579,474027660]
  | some i => match i.val with
    | 1 => ![448875089306,119596030720,19649504419,401976920]
    | 3 => ![414177906717,119596042893,19649504419,437366716]
    | 4 => ![414177906717,119596042893,19649504419,437366716]
    | 5 => ![1414063684848,110881578749,19649504444,549407950]
    | 7 => ![1541862389670,112729650366,20639717014,495970450]
    | 9 => ![1387899990858,109523866098,22462048936,561381550]
    | 10 => ![1541110221408,112713796908,20629646958,496258450]
    | 12 => ![1327238383878,108655972234,21524622749,589143850]
    | 13 => ![1561969560588,113153564028,20908874456,488433510]
    | 15 => ![2542492002438,110881578749,19649504444,528829525]
    | 16 => ![2984017726308,142783885515,46084123409,297801468]
    | 17 => ![2158731554532,111364305984,19772799919,520243989]
    | 18 => ![2131949788818,112507892136,20498912072,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119595250717,19648426000,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80194672, 80194672, 80194672, 57244067, 57244067, 57244067, 80194672, 57244067, 57244067, 57244067, 80194672, 54744806, 36900977, 89471470, 173368745, 145283841, 173368310],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 4980660, 4980660, 4980660, 7062940, 7062940, 7062940, 4980660, 7062940, 7062940, 7062940, 4980660, 7392912, 11063389, 4449320, 2195265, 2658477, 2195270]⟩,
⟨67524,119595262890,19648426000,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77327612, 77327612, 77327612, 55197520, 55197520, 55197520, 77327612, 55197520, 55197520, 55197520, 77327612, 52787610, 36044806, 89122158, 173368745, 145180548, 173368310],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5178995, 5178995, 5178995, 7328289, 7328289, 7328289, 5178995, 7328289, 7328289, 7328289, 5178995, 7672295, 11330475, 4466964, 2195265, 2660746, 2195270]⟩,
⟨67524,119595262890,19648426000,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77327612, 77327612, 77327612, 55197520, 55197520, 55197520, 77327612, 55197520, 55197520, 55197520, 77327612, 52787610, 36044806, 89122158, 173368745, 145180548, 173368310],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5178995, 5178995, 5178995, 7328289, 7328289, 7328289, 5178995, 7328289, 7328289, 7328289, 5178995, 7672295, 11330475, 4466964, 2195265, 2660746, 2195270]⟩,
⟨52162,110880798746,19648482490,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118126064, 118126064, 101286042, 64424548, 64424548, 64424548, 118126064, 64424548, 64424548, 64424548, 118126064, 60274498, 48228166, 94092891, 173368745, 146650415, 173368310],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3321367, 3321367, 3906817, 6253601, 6253601, 6253601, 3321367, 6253601, 6253601, 6253601, 3321367, 6698431, 8417745, 4215891, 2195265, 2628466, 2195270]⟩,
⟨53724,112728870363,20638690882,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 95379499, 170456466, 147030870, 174468546],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3709446, 5945392, 5945392, 5945392, 3061538, 5945392, 5945392, 5945392, 3061538, 6367828, 7891197, 4156516, 2230441, 2620565, 2181981]⟩,
⟨51492,109523086095,22461029952,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 115964132, 115964132, 115783694, 73646005, 73646005, 73646005, 115964132, 73646005, 73646005, 73646005, 115964132, 68901935, 47582564, 93829489, 170456466, 146572526, 174320610],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3381902, 3381902, 3386954, 5445315, 5445315, 5445315, 3381902, 5445315, 5445315, 5445315, 3381902, 5833671, 8534377, 4229195, 2230441, 2630176, 2183768]⟩,
⟨54930,112713016905,20628623540,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 95371926, 174457792, 147028631, 173368310],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3711251, 5948389, 5948389, 5948389, 3063279, 5948389, 5948389, 5948389, 3063279, 6371000, 7894122, 4156836, 2182111, 2620602, 2195270]⟩,
⟨51440,108655192231,21523596417,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 110951600, 110951600, 110951600, 70572477, 70572477, 70572477, 110951600, 70572477, 70572477, 70572477, 110951600, 66026394, 46085706, 93218780, 175452210, 146391936, 174197063],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3550840, 3550840, 3550840, 5689994, 5689994, 5689994, 3550840, 5689994, 5689994, 5689994, 3550840, 6094689, 8817902, 4260042, 2170100, 2634142, 2185260]⟩,
⟨59598,113152784025,20907812468,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 95581926, 174768045, 147090729, 174675130],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3661204, 5865287, 5865287, 5865287, 3015017, 5865287, 5865287, 5865287, 3015017, 6283062, 7813018, 4147958, 2178363, 2619568, 2179486]⟩,
⟨49350,110880798746,19648494420,0,0,0,0,[120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 121293161, 121293161, 101286042, 64424548, 64424548, 64424548, 121293161, 64424548, 64424548, 64424548, 121293161, 60274498, 76072721, 105453290, 173368745, 150009732, 173368310],[3264374, 3264374, 3264374, 3264374, 3264374, 3264374, 3264374, 3264374, 3232688, 3232688, 3906817, 6253601, 6253601, 6253601, 3232688, 6253601, 6253601, 6253601, 3232688, 6698431, 5265804, 3742025, 2195265, 2570956, 2195270]⟩,
⟨29424,142783105512,46083199179,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 151095430, 151095430, 151095430, 202924353, 151095430, 151095430, 151095430, 170456466, 141362286, 86967597, 109898329, 202740544, 151324149, 177571359],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 2552875, 2552875, 2552875, 1838276, 2552875, 2552875, 2552875, 2230441, 2744598, 4575791, 3587464, 1840496, 2549066, 2144503]⟩,
⟨50208,111363525981,19771782573,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64698724, 64828795, 64828795, 122054244, 64828795, 64698724, 64698724, 122054244, 60502918, 66603235, 101589800, 173505740, 148867282, 173505305],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3879950, 6225452, 6212098, 6212098, 3211377, 6212098, 6225452, 6225452, 3211377, 6672095, 6042328, 3893976, 2193610, 2589982, 2193615]⟩,
⟨47855,112507112133,20497904267,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 65942381, 101320176, 174312531, 148787553, 174312096],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3734684, 5987297, 5987297, 5987297, 3085875, 5987297, 5987297, 5987297, 3085875, 6412172, 6102316, 3905374, 2183865, 2591310, 2183871]⟩,
⟨60285,114470958771,21560789194,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 111143635, 70694624, 70694624, 70694624, 133097934, 70694624, 70694624, 70694624, 133097934, 66140673, 53081537, 96073034, 175493604, 147235951, 174774482],[2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 3544163, 5680270, 5680270, 5680270, 2926092, 5680270, 5680270, 5680270, 2926092, 6084316, 7630338, 4127197, 2169600, 2617150, 2178286]⟩]
private theorem success : checkAll pk2_13_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_12_8_0 lg mn ≤ 107213580596742866 := by decide +kernel
theorem cert : Cert pk2_13_12_8_0 ![5000000000000,1490000000000,0,0] 107213580596742866 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_12_8_0 107213580596742866 ≤ 109605724221162696 := by decide +kernel
end pk2_13_12_8_0_v

namespace pk2_13_13_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![341958241598,97368284458,0,232467254],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1141980761],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8320277485,0,276556764],
![0,0,0,0],
![291506255276,509657023811,71661203766,1333203196],
![7979316136118,0,0,0],
![40066547334360,0,0,0],
![0,907649509281,67053917575,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1505723324658,111967752732,20155951759,509806831]
  | some i => match i.val with
    | 1 => ![448875089306,120158079490,19522326580,401976920]
    | 3 => ![414177904920,120158097450,19522326580,437366520]
    | 4 => ![414177904920,120158097450,19522326580,437366520]
    | 5 => ![1414063684848,110973509665,19522326608,547348675]
    | 7 => ![1541862389670,112729650366,20639717059,495969912]
    | 9 => ![1387899990858,109523866098,22462049364,554938231]
    | 10 => ![1541110129350,112713796908,20629647063,496251954]
    | 12 => ![1327238383878,108655898495,22005231396,582450696]
    | 13 => ![1561969560588,113153564028,20908874456,488433510]
    | 15 => ![2080099483570,110553425360,19632333559,534665319]
    | 16 => ![2686306743878,152199863100,42005696964,361332198]
    | 17 => ![1735605847377,111364305984,19772800159,520244131]
    | 18 => ![1531553407462,112507892136,20498912094,499913131]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120157299487,19521248161,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 100630486, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 96323350, 101314922, 147760845, 175818840],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 3682319, 3682319, 3934531, 6847031, 6847031, 6847031, 3682319, 6847031, 6847031, 6847031, 3682319, 6847031, 10401654, 4116615, 3905596, 2608408, 2165671]⟩,
⟨67524,120157317447,19521248161,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100630486, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 101314922, 147657552, 175818840],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3934531, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4131382, 3905596, 2610129, 2165671]⟩,
⟨67524,120157317447,19521248161,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100630486, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 101314922, 147657552, 175818840],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3934531, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4131382, 3905596, 2610129, 2165671]⟩,
⟨52162,110972729662,19521304654,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 120508113, 120508113, 100630486, 64007555, 64007555, 64007555, 120508113, 64007555, 64007555, 64007555, 120508113, 59884369, 50523811, 100944771, 101314922, 149127419, 175818840],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3254669, 3254669, 3934531, 6296413, 6296413, 6296413, 3254669, 6296413, 6296413, 6296413, 3254669, 6743411, 8026369, 3921244, 3905596, 2585650, 2165671]⟩,
⟨53724,112728870363,20638690927,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671130, 67671130, 67671130, 127405584, 67671130, 67671130, 67671130, 127405584, 63311946, 53677314, 102231379, 102556467, 149507874, 177060385],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3709446, 5945393, 5945393, 5945393, 3061538, 5945393, 5945393, 5945393, 3061538, 6367830, 7545293, 3866853, 3853110, 2579314, 2150675]⟩,
⟨51492,109523086095,22461030380,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 138654547, 138654547, 115783694, 73645989, 73645989, 73645989, 138654547, 73645989, 73645989, 73645989, 138654547, 68901922, 49878209, 100681369, 104581281, 149049530, 176771140],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2804063, 2804063, 3386954, 5445316, 5445316, 5445316, 2804063, 5445316, 5445316, 5445316, 2804063, 5833672, 8132080, 3932380, 3772346, 2586947, 2154169]⟩,
⟨54930,112713016905,20628623645,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638114, 67638114, 67638114, 127343424, 67638114, 67638114, 67638114, 127343424, 63281057, 53658752, 102223806, 102545278, 147657552, 177049196],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3711251, 5948390, 5948390, 5948390, 3063279, 5948390, 5948390, 5948390, 3063279, 6371001, 7547942, 3867173, 3853583, 2610129, 2150810]⟩,
⟨51440,108655118492,22004205064,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 135834686, 135834686, 113428964, 72148226, 72148226, 72148226, 135834686, 72148226, 72148226, 72148226, 135834686, 67500641, 48381351, 100070660, 104073705, 148868940, 176647593],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2865990, 2865990, 3464699, 5564551, 5564551, 5564551, 2865990, 5564551, 5564551, 5564551, 2865990, 5960869, 8391225, 3958197, 3789996, 2589954, 2155661]⟩,
⟨59598,113152784025,20907812468,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553613, 68553613, 68553613, 129067050, 68553613, 68553613, 68553613, 129067050, 64137583, 54173467, 102433806, 102855531, 149567733, 177125660],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3661204, 5865289, 5865289, 5865289, 3015017, 5865289, 5865289, 5865289, 3015017, 6283063, 7474469, 3858296, 3840467, 2578317, 2149887]⟩,
⟨49350,110552645357,19631323535,0,0,0,0,[118874958, 118874958, 118874958, 118874958, 118874958, 118874958, 118874958, 118874958, 121187166, 121187166, 101197530, 64368232, 64368232, 64368232, 121187166, 64368232, 64368232, 64368232, 121187166, 60221812, 66958593, 101437152, 101437152, 151110199, 175941070],[3300398, 3300398, 3300398, 3300398, 3300398, 3300398, 3300398, 3300398, 3235655, 3235655, 3910559, 6259383, 6259383, 6259383, 3235655, 6259383, 6259383, 6259383, 3235655, 6704505, 6010072, 3900429, 3900429, 2552629, 2164195]⟩,
⟨29424,152199083097,42004772734,0,0,0,0,[221972119, 170456466, 221972119, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 250228460, 146945235, 137723522, 137723522, 137723522, 202924353, 137723522, 137723522, 137723522, 202924353, 128851762, 81917067, 113753016, 126296445, 152914871, 179415553],[1681410, 2230441, 1681410, 1838276, 1838276, 2230441, 1838276, 1838276, 2230441, 1448709, 2621991, 2824509, 2824509, 2824509, 1838276, 2824509, 2824509, 2824509, 1838276, 3021045, 4876185, 3453431, 3092594, 2522574, 2122228]⟩,
⟨50208,111363525981,19771782813,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828779, 64828779, 64828779, 122054244, 64828779, 64828779, 64828779, 122054244, 60652692, 58458034, 101593226, 101593226, 150084646, 176097144],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3879950, 6212100, 6212100, 6212100, 3211377, 6212100, 6212100, 6212100, 3211377, 6654827, 6907860, 3893831, 3893831, 2569708, 2162310]⟩,
⟨47855,112507112133,20497904289,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209474, 67209474, 67209474, 126536418, 67209474, 67209474, 67209474, 126536418, 62880030, 53422935, 102127594, 102400017, 149477184, 176903935],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3734684, 5987299, 5987299, 5987299, 3085875, 5987299, 5987299, 5987299, 3085875, 6412173, 7581604, 3871241, 3859724, 2579825, 2152565]⟩,
⟨54277,111966972729,20154894916,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 103896594, 66085014, 66085014, 66085014, 124419378, 66085014, 66085014, 66085014, 124419378, 61828004, 52785564, 101867551, 102018950, 147657552, 176522868],[3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3796456, 6089368, 6089368, 6089368, 3145153, 6089368, 6089368, 6089368, 3145153, 6520182, 7672587, 3882234, 3875834, 2610129, 2157168]⟩]
private theorem success : checkAll pk2_13_13_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_0_0 lg mn ≤ 107232590662120074 := by decide +kernel
theorem cert : Cert pk2_13_13_0_0 ![5000000000000,1490000000000,0,0] 107232590662120074 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_0_0 107232590662120074 ≤ 109557507754578150 := by decide +kernel
end pk2_13_13_0_0_v

namespace pk2_13_13_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180506381612,83656377743,0,259090201],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339256017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12923789264,0,303154738],
![0,0,0,0],
![638222129870,1445541279829,138498834060,1312848189],
![7506622284606,0,0,0],
![39800224081502,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070207478090,100699171149,18444010470,558899784]
  | some i => match i.val with
    | 1 => ![448875089306,128949087869,17533136924,401976795]
    | 3 => ![414177907548,119094970058,19762882170,437366799]
    | 4 => ![414177907548,128949087871,17533136840,437366799]
    | 5 => ![1000409411010,98336292359,17533136924,600726564]
    | 7 => ![1080879674700,100361252442,18627934828,552505161]
    | 9 => ![982779510570,97573249946,18639872070,611291394]
    | 10 => ![1081006510412,100364851066,18630121018,552446661]
    | 12 => ![948615115892,96815421224,18042786344,635436036]
    | 13 => ![1112524087000,101463003874,20130705178,540374061]
    | 15 => ![1627133883912,98336292359,17533136924,595205950]
    | 16 => ![1894687276772,137162533956,37332449540,361332198]
    | 17 => ![1333279425510,99041368858,17827552040,580335074]
    | 18 => ![1296001477350,100053974866,18441601704,558983538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,128948307866,17532058505,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 90376945, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 90627919, 173368745, 145283841, 173368310],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 4362297, 4362297, 4403584, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 4390907, 2195265, 2658477, 2195270]⟩,
⟨67524,119094190055,19761803751,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 90278607, 175846240, 145180548, 173368310],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4408551, 2165340, 2660746, 2195270]⟩,
⟨67524,128948307868,17532058421,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89122158, 170456466, 145180548, 173368310],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4466964, 2230441, 2660746, 2195270]⟩,
⟨52162,98335512356,17532114970,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108229181, 108229181, 90376945, 57485638, 57485638, 57485638, 108229181, 57485638, 57485638, 57485638, 108229181, 53782573, 44888167, 93886641, 170456466, 146247459, 173368310],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3645503, 3645503, 4403584, 7031861, 7031861, 7031861, 3645503, 7031861, 7031861, 7031861, 3645503, 7530267, 9060620, 4226309, 2230441, 2637315, 2195270]⟩,
⟨53724,100360472439,18626908696,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 94696771, 174585187, 146487018, 174262111],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 4129429, 6606120, 6606120, 6606120, 3410517, 6606120, 6606120, 6606120, 3410517, 7076220, 8668624, 4185389, 2180572, 2632054, 2184474]⟩,
⟨51492,97572469943,18638853086,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 93709153, 174598451, 146194975, 174062314],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3407954, 3407954, 4126828, 6601608, 6601608, 6601608, 3407954, 6601608, 6601608, 6601608, 3407954, 7071509, 9150424, 4235273, 2180412, 2638468, 2186888]⟩,
⟨54930,100364071063,18629097600,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 94698049, 174587616, 146487395, 174262369],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 4128952, 6605294, 6605294, 6605294, 3410047, 6605294, 6605294, 6605294, 3410047, 7075357, 8668031, 4185324, 2180543, 2632046, 2184471]⟩,
⟨51440,96814641221,18041760012,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 93365205, 170456466, 146093268, 173934587],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3536112, 3536112, 4270891, 6827317, 6827317, 6827317, 3536112, 6827317, 6827317, 6827317, 3536112, 7307147, 9330168, 4252646, 2230441, 2640701, 2188430]⟩,
⟨59598,101462223871,20129643190,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 95015350, 176254932, 146581223, 174326560],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3149516, 3149516, 3801957, 6096881, 6096881, 6096881, 3149516, 6096881, 6096881, 6096881, 3149516, 6528246, 8520722, 4171910, 2160404, 2629985, 2183696]⟩,
⟨49350,98335512356,17532126900,0,0,0,0,[107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 108229181, 108229181, 90376945, 57485638, 57485638, 57485638, 108229181, 57485638, 57485638, 57485638, 108229181, 53782573, 60352918, 100196160, 173368745, 148113210, 173368310],[3674106, 3674106, 3674106, 3674106, 3674106, 3674106, 3674106, 3674106, 3645503, 3645503, 4403584, 7031861, 7031861, 7031861, 3645503, 7031861, 7031861, 7031861, 3645503, 7530267, 6689389, 3952892, 2195265, 2602540, 2195270]⟩,
⟨29424,137161753953,37331525310,0,0,0,0,[201562473, 201562473, 201562473, 201562473, 170456466, 201562473, 201562473, 201562473, 202924353, 202924353, 192435257, 122401417, 122401417, 122401417, 202924353, 122401417, 122401417, 122401417, 202924353, 114516661, 66954936, 102889741, 195367981, 148909713, 175919560],[1854726, 1854726, 1854726, 1854726, 2230441, 1854726, 1854726, 1854726, 1838276, 1838276, 1964969, 3201656, 3201656, 3201656, 1838276, 3201656, 3201656, 3201656, 1838276, 3426878, 6010404, 3839021, 1929546, 2589275, 2164455]⟩,
⟨50208,99040588855,17826534694,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 53101906, 97237794, 173695873, 147238409, 173695438],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 4326930, 6908679, 6908679, 6908679, 3582310, 6908679, 6908679, 6908679, 3582310, 7401351, 7627430, 4077957, 2191314, 2617109, 2191319]⟩,
⟨47855,100053194863,18440593899,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 52182053, 96862500, 174378150, 147127433, 174377715],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 4170033, 6676558, 6676558, 6676558, 3450511, 6676558, 6676558, 6676558, 3450511, 7149756, 7765080, 4093822, 2183073, 2618957, 2183078]⟩,
⟨54277,100698391146,18442953627,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 95072168, 60472108, 60472108, 60472108, 113851856, 60472108, 60472108, 60472108, 113851856, 56576663, 46610470, 94589330, 174380827, 146455247, 174240375],[3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 4169508, 6675647, 6675647, 6675647, 3449994, 6675647, 6675647, 6675647, 3449994, 7148805, 8718505, 4190816, 2183040, 2632752, 2184737]⟩]
private theorem success : checkAll pk2_13_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_12_0 lg mn ≤ 99773839695372675 := by decide +kernel
theorem cert : Cert pk2_13_13_12_0 ![5000000000000,1490000000000,0,0] 99773839695372675 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_12_0 99773839695372675 ≤ 102098756787830751 := by decide +kernel
end pk2_13_13_12_0_v

namespace pk2_13_13_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522469938200,108502257517,2388499713,154029861],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1224596868],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8151826449,0,183254292],
![0,0,0,0],
![389291882552,511434013341,69487338889,1435789623],
![7979316136118,0,0,0],
![40066547334360,0,0,0],
![0,907372377927,68855250989,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1012433645370,98416124811,17506358528,593521662]
  | some i => match i.val with
    | 1 => ![448875089306,129067432685,17506358528,401976795]
    | 3 => ![414177904920,119204524173,19738093028,437366705]
    | 4 => ![414177904920,129067432685,17506358528,437366705]
    | 5 => ![1000409411010,98416124811,17506358528,600726564]
    | 7 => ![1080879674700,100361252442,18627934928,552504510]
    | 9 => ![982779510570,97573249946,18639871967,611291394]
    | 10 => ![1081006510860,100364851066,18630121170,552428562]
    | 12 => ![948615116340,96815536406,18042786428,635436036]
    | 13 => ![1112524087000,105992921269,19173296228,540355962]
    | 15 => ![1392433279013,98416124811,17506358528,593521662]
    | 16 => ![1875144916080,131872087898,30869322925,322012044]
    | 17 => ![1118015310048,99041368858,17827551675,580335102]
    | 18 => ![1075570986788,100053974866,18441601649,558983538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129066652682,17505280109,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 122807707, 122807707, 102550765, 54538404, 54538404, 54538404, 122807707, 54538404, 54538404, 54538404, 122807707, 54538404, 39196622, 96323350, 99313441, 147760845, 175818840],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3190280, 3190280, 3853351, 7422375, 7422375, 7422375, 3190280, 7422375, 7422375, 7422375, 3190280, 7422375, 10401654, 4116615, 3990209, 2608408, 2165671]⟩,
⟨67524,119203744170,19737014609,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 114054551, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 95974038, 101793146, 147657552, 175818840],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3160192, 3160192, 3442946, 7647630, 7647630, 7647630, 3160192, 7647630, 7647630, 7647630, 3160192, 7647630, 10640934, 4131382, 3885379, 2610129, 2165671]⟩,
⟨67524,129066652682,17505280109,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 122807707, 122807707, 102550765, 52960399, 52960399, 52960399, 122807707, 52960399, 52960399, 52960399, 122807707, 52960399, 38340451, 95974038, 99313441, 147657552, 175818840],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3190280, 3190280, 3853351, 7647630, 7647630, 7647630, 3190280, 7647630, 7647630, 7647630, 3190280, 7647630, 10640934, 4131382, 3990209, 2610129, 2165671]⟩,
⟨52162,98415344808,17505336574,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 122807707, 122807707, 102550765, 65228970, 65228970, 65228970, 122807707, 65228970, 65228970, 65228970, 122807707, 61027103, 47183812, 99313441, 99313441, 148724463, 175818840],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3190280, 3190280, 3853351, 6171013, 6171013, 6171013, 3190280, 6171013, 6171013, 6171013, 3190280, 6611659, 8609906, 3990209, 3990209, 2592360, 2165671]⟩,
⟨53724,100360472439,18626908796,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 129731017, 129731017, 108332087, 68906269, 68906269, 68906269, 129731017, 68906269, 68906269, 68906269, 129731017, 64467522, 49169457, 100392202, 100559637, 148964022, 176712641],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3000033, 3000033, 3641925, 5833277, 5833277, 5833277, 3000033, 5833277, 5833277, 5833277, 3000033, 6249189, 8254783, 3944604, 3937526, 2588371, 2154875]⟩,
⟨51492,97572469943,18638852983,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 129804704, 129804704, 108393619, 68457768, 68457768, 68457768, 129804704, 68457768, 68457768, 68457768, 129804704, 64504139, 46748785, 99404584, 100572900, 148671979, 176512844],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 2998414, 2998414, 3639785, 5873989, 5873989, 5873989, 2998414, 5873989, 5873989, 5873989, 2998414, 6245430, 8692306, 3986356, 3936965, 2593235, 2157289]⟩,
⟨54930,100364071063,18629097752,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 129744513, 129744513, 108343356, 68913438, 68913438, 68913438, 129744513, 68913438, 68913438, 68913438, 129744513, 64474228, 49172587, 100393480, 100562066, 148964399, 176712899],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 2999736, 2999736, 3641533, 5832626, 5832626, 5832626, 2999736, 5832626, 5832626, 5832626, 2999736, 6248501, 8254242, 3944550, 3937423, 2588365, 2154872]⟩,
⟨51440,96814756403,18041760096,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 126118990, 126118990, 105315857, 66903993, 66903993, 66903993, 126118990, 66903993, 66903993, 66903993, 126118990, 62672588, 45905761, 99060636, 99909472, 148570272, 176414871],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3097563, 3097563, 3746804, 6015028, 6015028, 6015028, 3097563, 6015028, 6015028, 6015028, 3097563, 6433471, 8851986, 4000896, 3965012, 2594928, 2158472]⟩,
⟨59598,105992141266,19172234240,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 133097445, 133097445, 111143227, 70694339, 70694339, 70694339, 133097445, 70694339, 70694339, 70694339, 133097445, 66140409, 49950299, 100710781, 101165594, 149058227, 176777090],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2926103, 2926103, 3544177, 5680293, 5680293, 5680293, 2926103, 5680293, 5680293, 5680293, 2926103, 6084340, 8119600, 3931136, 3911909, 2586802, 2154097]⟩,
⟨49350,98415344808,17505348504,0,0,0,0,[107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 122807707, 122807707, 102550765, 65228970, 65228970, 65228970, 122807707, 65228970, 65228970, 65228970, 122807707, 61027103, 56857204, 99313441, 99313441, 149891513, 175818840],[3663706, 3663706, 3663706, 3663706, 3663706, 3663706, 3663706, 3663706, 3190280, 3190280, 3853351, 6171013, 6171013, 6171013, 3190280, 6171013, 6171013, 6171013, 3190280, 6611659, 7112712, 3990209, 3990209, 2572925, 2165671]⟩,
⟨29424,131871307895,30868398695,0,0,0,0,[190551316, 190551316, 190551316, 190551316, 190551316, 190551316, 190551316, 190551316, 202924353, 202924353, 171432026, 109041968, 109041968, 109041968, 202924353, 109041968, 109041968, 109041968, 170456466, 102017792, 68768362, 108388430, 114161179, 151328540, 178330289],[1987724, 1987724, 1987724, 1987724, 1987724, 1987724, 1987724, 1987724, 1838276, 1838276, 2218658, 3617241, 3617241, 3617241, 1838276, 3617241, 3617241, 3617241, 2230441, 3875883, 5845795, 3639966, 3439238, 2548993, 2135337]⟩,
⟨50208,99040588855,17826534329,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 124790381, 124790381, 104206401, 66282062, 66282062, 66282062, 124790381, 66282062, 66282062, 66282062, 124790381, 62012359, 50085799, 99670322, 99670322, 149074574, 176175721],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3134764, 3134764, 3785382, 6071482, 6071482, 6071482, 3134764, 6071482, 6071482, 6071482, 3134764, 6501255, 8096141, 3975122, 3975122, 2586530, 2161361]⟩,
⟨47855,100053194863,18440593844,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 128580813, 128580813, 107371607, 68295341, 68295341, 68295341, 128580813, 68295341, 68295341, 68295341, 128580813, 63895948, 49038463, 100338758, 100352600, 148948218, 176701829],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3028631, 3028631, 3675322, 5888732, 5888732, 5888732, 3028631, 5888732, 5888732, 5888732, 3028631, 6307872, 8277462, 3946864, 3946278, 2588634, 2155006]⟩,
⟨47901,98415344808,17505335159,0,0,0,0,[107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 122807707, 122807707, 102550765, 65228970, 65228970, 65228970, 122807707, 65228970, 65228970, 65228970, 122807707, 61027103, 47480513, 99313441, 99313441, 148760259, 175818840],[3663706, 3663706, 3663706, 3663706, 3663706, 3663706, 3663706, 3663706, 3190280, 3190280, 3853351, 6171013, 6171013, 6171013, 3190280, 6171013, 6171013, 6171013, 3190280, 6611659, 8553707, 3990209, 3990209, 2591764, 2165671]⟩]
private theorem success : checkAll pk2_13_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_5_0 lg mn ≤ 100688349425706399 := by decide +kernel
theorem cert : Cert pk2_13_13_5_0 ![5000000000000,1490000000000,0,0] 100688349425706399 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_5_0 100688349425706399 ≤ 102967255283239919 := by decide +kernel
end pk2_13_13_5_0_v

namespace pk2_13_13_9_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![8841763903,65663454777,0,232467254],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1163146646],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11259159423,0,268446050],
![0,0,0,0],
![531589423701,1452653546246,136462257328,1581370737],
![7391752204988,0,0,0],
![39915094161120,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1457863828578,110881578749,19569713654,528829719]
  | some i => match i.val with
    | 1 => ![448875089306,119948657721,19569713572,401976920]
    | 3 => ![414177909065,119948659280,19569713572,437366726]
    | 4 => ![414177909065,119948659280,19569713572,437366726]
    | 5 => ![1414063684848,110881578749,19569713654,548875419]
    | 7 => ![1541862389670,112729650366,20639717272,495969912]
    | 9 => ![1387899990858,109523866098,22462048936,560849019]
    | 10 => ![1541110221408,112713796908,20629647172,496251954]
    | 12 => ![1327238383878,108655972234,21417918816,588611319]
    | 13 => ![1561969560588,113153564028,20908874702,488433510]
    | 15 => ![1799165688888,110881578749,19569713654,528829418]
    | 16 => ![2290683645018,136674222996,38957403739,361332198]
    | 17 => ![1477100555448,111364305984,19772800202,520244619]
    | 18 => ![1433512387878,110445352962,20510390872,539974419]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119947877718,19568635153,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 79644652, 79644652, 79644652, 56851455, 56851455, 56851455, 79644652, 56851455, 56851455, 56851455, 79644652, 54369335, 36900977, 89471470, 173368745, 145283841, 173368310],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5018709, 5018709, 5018709, 7113452, 7113452, 7113452, 5018709, 7113452, 7113452, 7113452, 5018709, 7446509, 11063389, 4449320, 2195265, 2658477, 2195270]⟩,
⟨67524,119947879277,19568635153,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76777592, 76777592, 76777592, 54804908, 54804908, 54804908, 76777592, 54804908, 54804908, 54804908, 76777592, 52412139, 36044806, 89122158, 173368745, 145180548, 173368310],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5217044, 5217044, 5217044, 7384333, 7384333, 7384333, 5217044, 7384333, 7384333, 7384333, 5217044, 7728825, 11330475, 4466964, 2195265, 2660746, 2195270]⟩,
⟨67524,119947879277,19568635153,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76777592, 76777592, 76777592, 54804908, 54804908, 54804908, 76777592, 54804908, 54804908, 54804908, 76777592, 52412139, 36044806, 89122158, 173368745, 145180548, 173368310],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5217044, 5217044, 5217044, 7384333, 7384333, 7384333, 5217044, 7384333, 7384333, 7384333, 5217044, 7728825, 11330475, 4466964, 2195265, 2660746, 2195270]⟩,
⟨52162,110880798746,19568691700,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 117576044, 117576044, 100874749, 64162939, 64162939, 64162939, 117576044, 64162939, 64162939, 64162939, 117576044, 60029741, 48228166, 94092891, 173368745, 146650415, 173368310],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3336768, 3336768, 3924205, 6280460, 6280460, 6280460, 3336768, 6280460, 6280460, 6280460, 3336768, 6726650, 8417745, 4215891, 2195265, 2628466, 2195270]⟩,
⟨53724,112728870363,20638691140,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 95379499, 146945235, 147030870, 174557203],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3709446, 5945392, 5945392, 5945392, 3061538, 5945392, 5945392, 5945392, 3061538, 6367828, 7891197, 4156516, 2621991, 2620565, 2180910]⟩,
⟨51492,109523086095,22461029952,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 115414112, 115414112, 115414112, 73646005, 73646005, 73646005, 115414112, 73646005, 73646005, 73646005, 115414112, 68901935, 47582564, 93829489, 176582451, 146572526, 174320610],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3397302, 3397302, 3397302, 5445315, 5445315, 5445315, 3397302, 5445315, 5445315, 5445315, 3397302, 5833671, 8534377, 4229195, 2156448, 2630176, 2183768]⟩,
⟨54930,112713016905,20628623754,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 95371926, 174546449, 147028631, 174546014],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3711251, 5948389, 5948389, 5948389, 3063279, 5948389, 5948389, 5948389, 3063279, 6371000, 7894122, 4156836, 2181040, 2620602, 2181045]⟩,
⟨51440,108655192231,21416892484,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 110401580, 110401580, 110401580, 70222628, 70222628, 70222628, 110401580, 70222628, 70222628, 70222628, 110401580, 65699082, 46085706, 93218780, 146945235, 146391936, 174197063],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3569965, 3569965, 3569965, 5717845, 5717845, 5717845, 3569965, 5717845, 5717845, 5717845, 3569965, 6124400, 8817902, 4260042, 2621991, 2634142, 2185260]⟩,
⟨59598,113152784025,20907812714,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 95581926, 174856702, 147090729, 174675130],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3661204, 5865287, 5865287, 5865287, 3015017, 5865287, 5865287, 5865287, 3015017, 6283062, 7813018, 4147958, 2177292, 2619568, 2179486]⟩,
⟨49350,110880798746,19568703630,0,0,0,0,[120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120800625, 120800625, 100874749, 64162939, 64162939, 64162939, 120800625, 64162939, 64162939, 64162939, 120800625, 60029741, 57730758, 97969887, 173368745, 147796859, 173368310],[3264374, 3264374, 3264374, 3264374, 3264374, 3264374, 3264374, 3264374, 3246479, 3246479, 3924205, 6280460, 6280460, 6280460, 3246479, 6280460, 6280460, 6280460, 3246479, 6726650, 7000325, 4047007, 2195265, 2607809, 2195270]⟩,
⟨29424,136673442993,38956479509,0,0,0,0,[170456466, 189281404, 189281404, 170456466, 189281404, 189281404, 189281404, 170456466, 190012008, 190012008, 190012008, 127729136, 127729136, 127729136, 190012008, 127729136, 127729136, 127729136, 190012008, 119501183, 69859219, 102918221, 194910623, 149260102, 176159273],[2230441, 2003063, 2003063, 2230441, 2003063, 2003063, 2003063, 2230441, 1994238, 1994238, 1994238, 3052479, 3052479, 3052479, 1994238, 3052479, 3052479, 3052479, 1994238, 3282863, 5746776, 3837817, 1935070, 2583440, 2161559]⟩,
⟨50208,111363525981,19771782856,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64152847, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 49783636, 94727512, 173594397, 146838075, 173593961],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3879950, 6281496, 6212098, 6212098, 3211377, 6212098, 6212098, 6212098, 3211377, 6654825, 8148453, 4184079, 2192539, 2624345, 2192545]⟩,
⟨47855,110444572959,20509383067,0,0,0,0,[118452514, 118452514, 118452514, 118452514, 118452514, 118452514, 118452514, 118452514, 119183118, 119183118, 105723600, 67247126, 67247126, 67247126, 119183118, 67247126, 67247126, 67247126, 119183118, 62915254, 48708076, 94288691, 146945235, 146708313, 174413507],[3312226, 3312226, 3312226, 3312226, 3312226, 3312226, 3312226, 3312226, 3291769, 3291769, 3732626, 5983881, 5983881, 5983881, 3291769, 5983881, 5983881, 5983881, 3291769, 6408557, 8334660, 4206001, 2621991, 2627194, 2182646]⟩,
⟨47901,110880798746,19568690285,0,0,0,0,[120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120800625, 120800625, 100874749, 64162939, 64162939, 64162939, 120800625, 64162939, 64162939, 64162939, 120800625, 60029741, 49308961, 94533848, 173368745, 146780807, 173368310],[3264374, 3264374, 3264374, 3264374, 3264374, 3264374, 3264374, 3264374, 3246479, 3246479, 3924205, 6280460, 6280460, 6280460, 3246479, 6280460, 6280460, 6280460, 3246479, 6726650, 8230632, 4193618, 2195265, 2625602, 2195270]⟩]
private theorem success : checkAll pk2_13_13_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_9_0 lg mn ≤ 103643302395516520 := by decide +kernel
theorem cert : Cert pk2_13_13_9_0 ![5000000000000,1490000000000,0,0] 103643302395516520 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_9_0 103643302395516520 ≤ 105922208253050040 := by decide +kernel
end pk2_13_13_9_0_v

namespace pk2_13_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531543713518,111907652437,1023792899,179933382],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1053058412],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8981691317,195754122,235572567],
![0,0,0,0],
![0,479280913806,75944343187,1293234656],
![8414589277490,0,0,0],
![39450398775180,0,0,0],
![0,910860199363,62159448130,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941213594042,121705329980,21679085322,476013689]
  | some i => match i.val with
    | 1 => ![448875073000,122846143122,18914109822,401976846]
    | 3 => ![414177910492,122846143122,18914109822,437366520]
    | 4 => ![414177910492,122846143122,18914109822,437366520]
    | 5 => ![1829428115042,119847224912,20430687521,512613989]
    | 7 => ![2008419219042,122981401440,22429622373,454971114]
    | 9 => ![1813238928702,119730081422,25926740932,516332789]
    | 10 => ![2006541144042,122945750136,22408647859,455432489]
    | 12 => ![1703874014042,120107489762,25924650822,550789289]
    | 13 => ![2010515848512,123021217344,22453038522,454456926]
    | 15 => ![2563320584142,119729080698,20328747822,516158189]
    | 16 => ![3531059155002,147203097932,45671058522,361332198]
    | 17 => ![2134816149490,121406921582,21503509237,475309889]
    | 18 => ![2100932457042,122734101564,22284165222,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122845363119,18913031403,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 102526396, 106753222, 147760845, 175818840],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 3213618, 3213618, 3843972, 6156526, 6156526, 6156526, 3213618, 6156526, 6156526, 6156526, 3213618, 6527205, 9319026, 3854381, 3696825, 2608408, 2165671]⟩,
⟨67524,122845363119,18913031403,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106753222, 147657552, 175818840],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 3869149, 3696825, 2610129, 2165671]⟩,
⟨67524,122845363119,18913031403,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106753222, 147657552, 175818840],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 3869149, 3696825, 2610129, 2165671]⟩,
⟨52162,119846444909,20429665567,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 132434973, 132434973, 110590029, 70342470, 70342470, 70342470, 132434973, 70342470, 70342470, 70342470, 133643332, 66411680, 58258197, 108438308, 108438308, 149522073, 177094423],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2940651, 2940651, 3563413, 5708305, 5708305, 5708305, 2940651, 5708305, 5708305, 5708305, 2914114, 6059716, 6932468, 3638232, 3638232, 2579077, 2150264]⟩,
⟨53724,122980621437,22428596241,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 144774077, 144774077, 120893817, 76896355, 76896355, 76896355, 144774077, 76896355, 76896355, 76896355, 145982436, 72543382, 62674894, 110284425, 110659347, 150054927, 177458967],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2669672, 2669672, 3243869, 5208828, 5208828, 5208828, 2669672, 5208828, 5208828, 5208828, 2643135, 5533093, 6433234, 3574039, 3561003, 2570203, 2145861]⟩,
⟨51492,119729301419,25925721948,0,0,0,0,[124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 161642250, 146945235, 138920201, 88362318, 88362318, 88362318, 161642250, 88362318, 88362318, 88362318, 161642250, 83270739, 57858719, 108319457, 114545034, 149473878, 176979180],[3128917, 3128917, 3128917, 3128917, 3128917, 3128917, 3128917, 3128917, 2377231, 2621991, 2798229, 4505344, 4505344, 4505344, 2377231, 4505344, 4505344, 4505344, 2377231, 4795672, 6983862, 3642364, 3425891, 2579880, 2151656]⟩,
⟨54930,122944970133,22407624441,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 144644605, 144644605, 120785701, 76827586, 76827586, 76827586, 144644605, 76827586, 76827586, 76827586, 145852964, 72479043, 62628550, 110265517, 110636042, 150049336, 177455142],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2672515, 2672515, 3246897, 5213585, 5213585, 5213585, 2672515, 5213585, 5213585, 5213585, 2645979, 5538215, 6437992, 3574697, 3561813, 2570296, 2145907]⟩,
⟨51440,120106709759,25923624490,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 138909427, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 83264328, 55160083, 107218431, 114542712, 149148299, 176838712],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2502788, 2502788, 2798466, 4737967, 4737967, 4737967, 2502788, 4737967, 4737967, 4737967, 2502788, 4796053, 7333633, 3680649, 3425972, 2585302, 2153353]⟩,
⟨59598,123020437341,22451976534,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 144918619, 144918619, 121014517, 76973128, 76973128, 76973128, 144918619, 76973128, 76973128, 76973128, 146126978, 72615209, 62726632, 110305534, 110685365, 150061169, 177463237],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2666498, 2666498, 3240490, 5203517, 5203517, 5203517, 2666498, 5203517, 5203517, 5203517, 2639961, 5527375, 6427922, 3573305, 3560098, 2570099, 2145809]⟩,
⟨49350,119728300695,20327737798,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 131805715, 131805715, 110064566, 70008242, 70008242, 70008242, 131805715, 70008242, 70008242, 70008242, 133014074, 66098981, 76367375, 108325042, 108325042, 151706862, 177390660],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2954470, 2954470, 3581684, 5734912, 5734912, 5734912, 2954470, 5734912, 5734912, 5734912, 2927933, 6088101, 5245421, 3642170, 3642170, 2542692, 2146686]⟩,
⟨29424,147202317929,45670134292,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 153097785, 153097785, 153097785, 250671240, 153097785, 153097785, 153097785, 170456466, 143836130, 100246824, 125613531, 136483165, 154587808, 175818840],[2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 1838276, 2230441, 2230441, 1838276, 1838276, 2519528, 2519528, 2519528, 1445062, 2519528, 2519528, 2519528, 2230441, 2690270, 3950750, 3111716, 2851749, 2494714, 2165671]⟩,
⟨50208,121406141579,21502491891,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 139057329, 139057329, 116120038, 73859919, 73859919, 73859919, 139057329, 73859919, 73859919, 73859919, 140265688, 69702544, 65793807, 109630332, 109630332, 150431209, 176354748],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2795218, 2795218, 3377536, 5428286, 5428286, 5428286, 2795218, 5428286, 5428286, 5428286, 2768681, 5760998, 6115802, 3596783, 3596783, 2563937, 2159198]⟩,
⟨47855,122733321561,22283157417,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 143876192, 143876192, 120144036, 76419446, 76419446, 76419446, 143876192, 76419446, 76419446, 76419446, 145084551, 72097193, 64957709, 110497728, 110497728, 150330338, 177647385],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2689391, 2689391, 3264863, 5241819, 5241819, 5241819, 2689391, 5241819, 5241819, 5241819, 2662854, 5568614, 6198863, 3566622, 3566622, 2565617, 2143585]⟩,
⟨54277,121704549977,21678028479,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 140141131, 140141131, 117025068, 74435577, 74435577, 74435577, 140141131, 74435577, 74435577, 74435577, 141349490, 70241120, 61016563, 109607837, 109825417, 149854857, 177322092],[2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2771416, 2771416, 3352195, 5382458, 5382458, 5382458, 2771416, 5382458, 5382458, 5382458, 2744879, 5716373, 6612874, 3597565, 3590000, 2573535, 2147514]⟩]
private theorem success : checkAll pk2_13_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_1_0_0 lg mn ≤ 113698353075544928 := by decide +kernel
theorem cert : Cert pk2_13_1_0_0 ![5000000000000,1490000000000,0,0] 113698353075544928 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_1_0_0 113698353075544928 ≤ 116023270168003004 := by decide +kernel
end pk2_13_1_0_0_v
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

namespace pk2_13_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![869899335224,133717478341,3030949629,131690866],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2659975556],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9681202072,0,0],
![0,0,0,0],
![126087144490,480137933463,73929496350,0],
![8511240036336,0,0,0],
![39450398775180,0,0,0],
![0,911862230752,63791297545,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1151785920000,102844678922,22322405451,518084184]
  | some i => match i.val with
    | 1 => ![448875089306,129158710504,17485704651,401976795]
    | 3 => ![414177904920,119289021838,19718973007,437366520]
    | 4 => ![414177904920,129158710504,17485704651,437366520]
    | 5 => ![1000409411010,98477755417,17485704651,600726564]
    | 7 => ![1080879674700,100361252442,18627934729,552504684]
    | 9 => ![982779510570,97573647862,18639871872,611291394]
    | 10 => ![1081006480536,100364851066,18630121251,552429084]
    | 12 => ![948615116340,96815629517,18042786651,635436036]
    | 13 => ![1112524087000,101463003874,20130705049,537029946]
    | 15 => ![2232809197301,98477755417,17485704651,592221684]
    | 16 => ![2962890693540,137816860676,41022473232,361332198]
    | 17 => ![1885606161210,99041368858,17827551717,580335384]
    | 18 => ![1762112668000,105208702914,20994769012,486481896]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129157930501,17484626232,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 126645953, 126645953, 105755899, 58283834, 58283834, 58283834, 126645953, 58283834, 58283834, 58283834, 126645953, 58283834, 41274909, 102526396, 104940056, 147760845, 175818840],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3082808, 3082808, 3731503, 6929169, 6929169, 6929169, 3082808, 6929169, 6929169, 6929169, 3082808, 6929169, 9870641, 3854381, 3759871, 2608408, 2165671]⟩,
⟨67524,119288241835,19717894588,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 140431562, 140431562, 117267593, 56976283, 56976283, 56976283, 140431562, 56976283, 56976283, 56976283, 140431562, 56976283, 40418738, 102177084, 107421465, 147657552, 175818840],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2765038, 2765038, 3345405, 7097392, 7097392, 7097392, 2765038, 7097392, 7097392, 7097392, 2765038, 7097392, 10081600, 3869149, 3673589, 2610129, 2165671]⟩,
⟨67524,129157930501,17484626232,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 126645953, 126645953, 105755899, 56976283, 56976283, 56976283, 126645953, 56976283, 56976283, 56976283, 126645953, 56976283, 40418738, 102177084, 104940056, 147657552, 175818840],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3082808, 3082808, 3731503, 7097392, 7097392, 7097392, 3082808, 7097392, 7097392, 7097392, 3082808, 7097392, 10081600, 3869149, 3759871, 2610129, 2165671]⟩,
⟨52162,98476975414,17484682697,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 49262099, 104940056, 104940056, 148724463, 175818840],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3082808, 3082808, 3731503, 5982020, 5982020, 5982020, 3082808, 5982020, 5982020, 5982020, 3082808, 6406587, 8238745, 3759871, 3759871, 2592360, 2165671]⟩,
⟨53724,100360472439,18626908597,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 133696758, 133696758, 111643684, 71012647, 71012647, 71012647, 133696758, 71012647, 71012647, 71012647, 133696758, 66438213, 51247744, 106209200, 106209200, 148964022, 176712641],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 2912941, 2912941, 3526776, 5654953, 5654953, 5654953, 2912941, 5654953, 5654953, 5654953, 2912941, 6057308, 7912299, 3715741, 3715741, 2588371, 2154875]⟩,
⟨51492,97572867859,18638852888,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 133770444, 133770444, 111705216, 69817561, 69817561, 69817561, 133770444, 69817561, 69817561, 69817561, 133770444, 66474830, 48827072, 105607630, 106222464, 148671979, 176155601],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 2911323, 2911323, 3524636, 5750557, 5750557, 5750557, 2911323, 5750557, 5750557, 5750557, 2911323, 6053984, 8314059, 3736659, 3715280, 2593235, 2161604]⟩,
⟨54930,100364071063,18629097833,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 133710254, 133710254, 111654954, 71019816, 71019816, 71019816, 133710254, 71019816, 71019816, 71019816, 133710254, 66444920, 51250874, 106211630, 106211630, 148964399, 176712899],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 2912645, 2912645, 3526384, 5654382, 5654382, 5654382, 2912645, 5654382, 5654382, 5654382, 2912645, 6056699, 7911806, 3715657, 3715657, 2588365, 2154872]⟩,
⟨51440,96814849514,18041760319,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 130084730, 130084730, 108627455, 68530087, 68530087, 68530087, 130084730, 68530087, 68530087, 68530087, 130084730, 64643279, 47984048, 105263682, 105559036, 148570272, 176437820],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 2992265, 2992265, 3631655, 5867424, 5867424, 5867424, 2992265, 5867424, 5867424, 5867424, 2992265, 6231145, 8460008, 3748618, 3738348, 2594928, 2158195]⟩,
⟨59598,101462223871,20129643061,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 142973118, 142973118, 119389923, 74706939, 74706939, 74706939, 142973118, 74706939, 74706939, 74706939, 142973118, 71047938, 52028586, 106913827, 107878945, 149058227, 176777090],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2709223, 2709223, 3285979, 5360856, 5360856, 5360856, 2709223, 5360856, 5360856, 5360856, 2709223, 5652144, 7789262, 3691240, 3657681, 2586802, 2154097]⟩,
⟨49350,98476975414,17484694627,0,0,0,0,[107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 79672201, 104940056, 104940056, 152393302, 175818840],[3655684, 3655684, 3655684, 3655684, 3655684, 3655684, 3655684, 3655684, 3082808, 3082808, 3731503, 5982020, 5982020, 5982020, 3082808, 5982020, 5982020, 5982020, 3082808, 6406587, 5016803, 3759871, 3759871, 2531261, 2165671]⟩,
⟨29424,137816080673,41021549002,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 144437364, 144437364, 144437364, 170456466, 144437364, 144437364, 144437364, 202924353, 135133116, 97687337, 125542303, 131092021, 154566746, 180545657],[2230441, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2677067, 2677067, 2677067, 2230441, 2677067, 2677067, 2677067, 1838276, 2881397, 4058952, 3113710, 2970144, 2495065, 2108578]⟩,
⟨50208,99040588855,17826534371,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 128756122, 128756122, 107517998, 68388441, 68388441, 68388441, 128756122, 68388441, 68388441, 68388441, 128756122, 63983050, 71104783, 105319886, 105319886, 151359683, 176198670],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3023723, 3023723, 3670232, 5880282, 5880282, 5880282, 3023723, 5880282, 5880282, 5880282, 3023723, 6298929, 5647618, 3746664, 3746664, 2548474, 2161083]⟩,
⟨47855,105207922911,20993761207,0,0,0,0,[129597280, 129597280, 129597280, 129597280, 129597280, 129597280, 129597280, 129597280, 148306845, 148306845, 123843860, 78772760, 78772760, 78772760, 148306845, 78772760, 78772760, 78772760, 148306845, 73698441, 68057517, 108839016, 108839016, 150992044, 178100081],[3002970, 3002970, 3002970, 3002970, 3002970, 3002970, 3002970, 3002970, 2599315, 2599315, 3161267, 5079024, 5079024, 5079024, 2599315, 5079024, 5079024, 5079024, 2599315, 5441141, 5910320, 3624298, 3624298, 2554597, 2138117]⟩,
⟨60285,102843898919,22321317066,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 156502130, 156502130, 130687346, 76186509, 76186509, 76186509, 156502130, 76186509, 76186509, 76186509, 156502130, 76186509, 52997392, 107309094, 110314168, 149175109, 176857053],[3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 2462833, 2462833, 2979031, 5257933, 5257933, 5257933, 2462833, 5257933, 5257933, 5257933, 2462833, 5257933, 7642349, 3677496, 3573005, 2584856, 2153131]⟩]
private theorem success : checkAll pk2_13_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_4_4_0 lg mn ≤ 105590554921692222 := by decide +kernel
theorem cert : Cert pk2_13_4_4_0 ![5000000000000,1490000000000,0,0] 105590554921692222 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_4_4_0 105590554921692222 ≤ 107982698546112052 := by decide +kernel
end pk2_13_4_4_0_v

namespace pk2_13_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![709613627018,122257500982,413385193,215159639],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1119111283],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4099561605,1186464060,146151150],
![0,0,0,0],
![8075528818,484706908388,75520337697,1298141748],
![8511240036336,0,0,0],
![39450398775180,0,0,0],
![0,911448214538,61344461158,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1505723446548,111967752732,20155951587,509515542]
  | some i => match i.val with
    | 1 => ![448875089306,119051140181,19772799980,401976920]
    | 3 => ![414177904920,119051154910,19772799980,437366520]
    | 4 => ![414177904920,119051154910,19772799980,437366520]
    | 5 => ![1414063684848,111364414532,19772799980,543871206]
    | 7 => ![1541862389670,112729650366,20639717005,495970686]
    | 9 => ![1387899990858,109523866098,22462049027,554215068]
    | 10 => ![1541110221408,112713796908,20629647005,496251954]
    | 12 => ![1327238383878,109138808017,22005231413,582450696]
    | 13 => ![1561969560588,113153564028,20908874480,489635586]
    | 15 => ![2075892713718,111364414532,19772799980,520244586]
    | 16 => ![2826505901878,142783882428,40230159980,361332198]
    | 17 => ![1735605847377,111364414532,19772799980,520244586]
    | 18 => ![1531343792058,112507892136,20498912063,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119050360178,19771721561,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 124606004, 124606004, 104052437, 62731061, 62731061, 62731061, 124606004, 62731061, 62731061, 62731061, 131929857, 62731061, 41274909, 102526396, 107658763, 147760845, 175818840],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 3139927, 3139927, 3790735, 6427468, 6427468, 6427468, 3139927, 6427468, 6427468, 6427468, 2951744, 6427468, 9870641, 3854381, 3665338, 2608408, 2165671]⟩,
⟨67524,119050374907,19771721561,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124606004, 124606004, 104052437, 61423510, 61423510, 61423510, 124606004, 61423510, 61423510, 61423510, 131929857, 61423510, 40418738, 102177084, 107658763, 147657552, 175818840],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3139927, 3139927, 3790735, 6565955, 6565955, 6565955, 3139927, 6565955, 6565955, 6565955, 2951744, 6565955, 10081600, 3869149, 3665338, 2610129, 2165671]⟩,
⟨67524,119050374907,19771721561,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124606004, 124606004, 104052437, 61423510, 61423510, 61423510, 124606004, 61423510, 61423510, 61423510, 131929857, 61423510, 40418738, 102177084, 107658763, 147657552, 175818840],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3139927, 3139927, 3790735, 6565955, 6565955, 6565955, 3139927, 6565955, 6565955, 6565955, 2951744, 6565955, 10081600, 3869149, 3665338, 2610129, 2165671]⟩,
⟨52162,111363634529,19771778026,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 124606004, 124606004, 104052437, 66184125, 66184125, 66184125, 124606004, 66184125, 66184125, 66184125, 129133695, 65560191, 52602098, 107147817, 107658763, 149127419, 175818840],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3139927, 3139927, 3790735, 6080372, 6080372, 6080372, 3139927, 6080372, 6080372, 6080372, 3013150, 6137008, 7698894, 3683104, 3665338, 2585650, 2165671]⟩,
⟨53724,112728870363,20638690873,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 129957344, 129957344, 108521081, 69026476, 69026476, 69026476, 129957344, 69026476, 69026476, 69026476, 137281197, 68219446, 55755601, 108434425, 108622004, 149507874, 176782081],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2995062, 2995062, 3635353, 5822366, 5822366, 5822366, 2995062, 5822366, 5822366, 5822366, 2834223, 5895622, 7254439, 3638367, 3631844, 2579314, 2154037]⟩,
⟨51492,109523086095,22461030043,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141206308, 141206308, 117914546, 75001335, 75001335, 75001335, 141206308, 75001335, 75001335, 75001335, 148530160, 73809421, 51956496, 106884415, 110646817, 149049530, 176771140],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2748024, 2748024, 3327290, 5339920, 5339920, 5339920, 2748024, 5339920, 5339920, 5339920, 2595596, 5432306, 7800621, 3692263, 3561438, 2586947, 2154169]⟩,
⟨54930,112713016905,20628623587,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 129895184, 129895184, 108469174, 68993460, 68993460, 68993460, 129895184, 68993460, 68993460, 68993460, 137219037, 68188556, 55737039, 108426852, 108610815, 149505635, 176770892],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 2996427, 2996427, 3637158, 5825363, 5825363, 5825363, 2996427, 5825363, 5825363, 5825363, 2835588, 5898425, 7256827, 3638630, 3632233, 2579351, 2154172]⟩,
⟨51440,109138028014,22004205081,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 138386446, 138386446, 115559816, 73503573, 73503573, 73503573, 138386446, 73503573, 73503573, 73503573, 145710298, 72408140, 50459638, 106273706, 110139242, 148868940, 176647593],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2809951, 2809951, 3393223, 5456654, 5456654, 5456654, 2809951, 5456654, 5456654, 5456654, 2649112, 5543860, 8036481, 3713498, 3579087, 2589954, 2155661]⟩,
⟨59598,113152784025,20907812492,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 131618810, 131618810, 109908491, 69908960, 69908960, 69908960, 131618810, 69908960, 69908960, 69908960, 138942663, 69045082, 56251754, 108636852, 108921068, 149567733, 177081145],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2958575, 2958575, 3587111, 5742816, 5742816, 5742816, 2958575, 5742816, 5742816, 5742816, 2797736, 5820677, 7190606, 3631328, 3621445, 2578317, 2150424]⟩,
⟨49350,111363634529,19771789956,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 124606004, 124606004, 104052437, 66184125, 66184125, 66184125, 124606004, 66184125, 66184125, 66184125, 131929857, 65560191, 68933075, 107658763, 107658763, 151097676, 175818840],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3139927, 3139927, 3790735, 6080372, 6080372, 6080372, 3139927, 6080372, 6080372, 6080372, 2951744, 6137008, 5830844, 3665338, 3665338, 2552838, 2165671]⟩,
⟨29424,142783102425,40229235750,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 209502745, 133257436, 133257436, 133257436, 202924353, 133257436, 133257436, 133257436, 170456466, 128312828, 87454840, 121367510, 130389163, 153332242, 179701091],[1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 2230441, 1784100, 2922589, 2922589, 2922589, 1838276, 2922589, 2922589, 2922589, 2230441, 3036135, 4551181, 3230606, 2985579, 2515624, 2118779]⟩,
⟨50208,111363634529,19771782634,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 124606004, 124606004, 104052437, 66184125, 66184125, 66184125, 124606004, 66184125, 66184125, 66184125, 131929857, 65560191, 60536321, 107658763, 107658763, 150084646, 175818840],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3139927, 3139927, 3790735, 6080372, 6080372, 6080372, 3139927, 6080372, 6080372, 6080372, 2951744, 6137008, 6668244, 3665338, 3665338, 2569708, 2165671]⟩,
⟨47855,112507112133,20497904258,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 129088178, 129088178, 107795283, 68564821, 68564821, 68564821, 129088178, 68564821, 68564821, 68564821, 136412031, 67787529, 55496048, 108328530, 108465554, 149476560, 176625631],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3014425, 3014425, 3660591, 5864271, 5864271, 5864271, 3014425, 5864271, 5864271, 5864271, 2853311, 5934828, 7287831, 3642049, 3637284, 2579835, 2155926]⟩,
⟨54277,111966972729,20154894744,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 126971138, 126971138, 106027445, 67440360, 67440360, 67440360, 126971138, 67440360, 67440360, 67440360, 134294991, 66735503, 54863851, 108070597, 108084487, 149400289, 176244564],[3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3073703, 3073703, 3722061, 5966341, 5966341, 5966341, 3073703, 5966341, 5966341, 5966341, 2899803, 6030322, 7375919, 3651017, 3650534, 2581105, 2160529]⟩]
private theorem success : checkAll pk2_13_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_0_0 lg mn ≤ 108372711420896540 := by decide +kernel
theorem cert : Cert pk2_13_5_0_0 ![5000000000000,1490000000000,0,0] 108372711420896540 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_0_0 108372711420896540 ≤ 110697628513354616 := by decide +kernel
end pk2_13_5_0_0_v

namespace pk2_13_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![869899335224,133717478341,3030949629,131690866],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2647930463],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9681202072,0,0],
![0,0,0,0],
![126087144490,480137933463,74275902673,0],
![8511240036336,0,0,0],
![39450398775180,0,0,0],
![0,911862230752,63444891222,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070207478090,100699171149,18444010361,558900477]
  | some i => match i.val with
    | 1 => ![448875089306,129158710504,17485704728,401976795]
    | 3 => ![414177904920,119289021838,19718973007,437366520]
    | 4 => ![414177904920,129158710504,17485704728,437366520]
    | 5 => ![1000409411010,98477755417,17485704728,600726564]
    | 7 => ![1080879674700,100361252442,18627934729,552505077]
    | 9 => ![982779510570,97573249946,18639871928,611291394]
    | 10 => ![1081006510860,100364851066,18630121328,552428577]
    | 12 => ![948615116340,96815629517,18042786376,635436036]
    | 13 => ![1112524087000,101463003874,20130705049,542498877]
    | 15 => ![1628554413718,98477755417,17485704728,592222077]
    | 16 => ![2250165253290,137688680750,32830536550,361332198]
    | 17 => ![1333279425510,99041368858,17827551728,580335777]
    | 18 => ![1296001477350,100053974866,18441601928,558984177]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129157930501,17484626309,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 126645953, 126645953, 105755899, 58283834, 58283834, 58283834, 126645953, 58283834, 58283834, 58283834, 126645953, 58283834, 41274909, 102526396, 105324952, 147760845, 175818840],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3082808, 3082808, 3731503, 6929169, 6929169, 6929169, 3082808, 6929169, 6929169, 6929169, 3082808, 6929169, 9870641, 3854381, 3746488, 2608408, 2165671]⟩,
⟨67524,119288241835,19717894588,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 140431562, 140431562, 117267593, 56976283, 56976283, 56976283, 140431562, 56976283, 56976283, 56976283, 140431562, 56976283, 40418738, 102177084, 107806361, 147657552, 175818840],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2765038, 2765038, 3345405, 7097392, 7097392, 7097392, 2765038, 7097392, 7097392, 7097392, 2765038, 7097392, 10081600, 3869149, 3660205, 2610129, 2165671]⟩,
⟨67524,129157930501,17484626309,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 126645953, 126645953, 105755899, 56976283, 56976283, 56976283, 126645953, 56976283, 56976283, 56976283, 126645953, 56976283, 40418738, 102177084, 105324952, 147657552, 175818840],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3082808, 3082808, 3731503, 7097392, 7097392, 7097392, 3082808, 7097392, 7097392, 7097392, 3082808, 7097392, 10081600, 3869149, 3746488, 2610129, 2165671]⟩,
⟨52162,98476975414,17484682774,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 49262099, 105324952, 105324952, 148724463, 175818840],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3082808, 3082808, 3731503, 5982020, 5982020, 5982020, 3082808, 5982020, 5982020, 5982020, 3082808, 6406587, 8238745, 3746488, 3746488, 2592360, 2165671]⟩,
⟨53724,100360472439,18626908597,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 133696758, 133696758, 111643684, 71012647, 71012647, 71012647, 133696758, 71012647, 71012647, 71012647, 133696758, 66438213, 51247744, 106594096, 106594096, 148964022, 176712641],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 2912941, 2912941, 3526776, 5654953, 5654953, 5654953, 2912941, 5654953, 5654953, 5654953, 2912941, 6057308, 7912299, 3702358, 3702358, 2588371, 2154875]⟩,
⟨51492,97572469943,18638852944,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 133770444, 133770444, 111705216, 69817561, 69817561, 69817561, 133770444, 69817561, 69817561, 69817561, 133770444, 66474830, 48827072, 105607630, 106607360, 148671979, 176512844],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 2911323, 2911323, 3524636, 5750557, 5750557, 5750557, 2911323, 5750557, 5750557, 5750557, 2911323, 6053984, 8314059, 3736659, 3701897, 2593235, 2157289]⟩,
⟨54930,100364071063,18629097910,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 133710254, 133710254, 111654954, 71019816, 71019816, 71019816, 133710254, 71019816, 71019816, 71019816, 133710254, 66444920, 51250874, 106596526, 106596526, 148964399, 176712899],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 2912645, 2912645, 3526384, 5654382, 5654382, 5654382, 2912645, 5654382, 5654382, 5654382, 2912645, 6056699, 7911806, 3702273, 3702273, 2588365, 2154872]⟩,
⟨51440,96814849514,18041760044,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 130084730, 130084730, 108627455, 68530087, 68530087, 68530087, 130084730, 68530087, 68530087, 68530087, 130084730, 64643279, 47984048, 105263682, 105943931, 148570272, 176437820],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 2992265, 2992265, 3631655, 5867424, 5867424, 5867424, 2992265, 5867424, 5867424, 5867424, 2992265, 6231145, 8460008, 3748618, 3724965, 2594928, 2158195]⟩,
⟨59598,101462223871,20129643061,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 129133695, 142973118, 119389923, 74706939, 74706939, 74706939, 142973118, 74706939, 74706939, 74706939, 142973118, 71047938, 52028586, 106913827, 108263841, 149058227, 176777090],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3013150, 2709223, 3285979, 5360856, 5360856, 5360856, 2709223, 5360856, 5360856, 5360856, 2709223, 5652144, 7789262, 3691240, 3644298, 2586802, 2154097]⟩,
⟨49350,98476975414,17484694704,0,0,0,0,[107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 64761902, 105324952, 105324952, 150594443, 175818840],[3655684, 3655684, 3655684, 3655684, 3655684, 3655684, 3655684, 3655684, 3082808, 3082808, 3731503, 5982020, 5982020, 5982020, 3082808, 5982020, 5982020, 5982020, 3082808, 6406587, 6218966, 3746488, 3746488, 2561218, 2165671]⟩,
⟨29424,137687900747,32829612320,0,0,0,0,[202657574, 170456466, 202657574, 202657574, 202657574, 202657574, 170456466, 202657574, 202924353, 221367139, 170456466, 117578555, 117578555, 117578555, 221367139, 117578555, 117578555, 117578555, 202924353, 110004476, 80100470, 118366975, 122374765, 152444971, 179094078],[1841498, 2230441, 1841498, 1841498, 1841498, 1841498, 2230441, 1841498, 1838276, 1686393, 2230441, 3336698, 3336698, 3336698, 1686393, 3336698, 3336698, 3336698, 1838276, 3583773, 4987176, 3314622, 3202402, 2530400, 2126111]⟩,
⟨50208,99040588855,17826534382,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 128756122, 128756122, 107517998, 68388441, 68388441, 68388441, 128756122, 68388441, 68388441, 68388441, 128756122, 63983050, 57475838, 105704782, 105704782, 149715413, 176198670],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3023723, 3023723, 3670232, 5880282, 5880282, 5880282, 3023723, 5880282, 5880282, 5880282, 3023723, 6298929, 7033122, 3733281, 3733281, 2575857, 2161083]⟩,
⟨47855,100053194863,18440594123,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 132546554, 132546554, 110683204, 70401719, 70401719, 70401719, 132546554, 70401719, 70401719, 70401719, 132546554, 65866639, 56555985, 106387060, 106387060, 149604437, 176880948],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 2938201, 2938201, 3560173, 5703588, 5703588, 5703588, 2938201, 5703588, 5703588, 5703588, 2938201, 6109191, 7151465, 3709557, 3709557, 2577706, 2152843]⟩,
⟨54277,100698391146,18442953518,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 132561422, 132561422, 110695620, 70409616, 70409616, 70409616, 132561422, 70409616, 70409616, 70409616, 132561422, 65874028, 50984402, 106389736, 106389736, 148932251, 176690905],[3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 2937874, 2937874, 3559741, 5702960, 5702960, 5702960, 2937874, 5702960, 5702960, 5702960, 2937874, 6108520, 7953794, 3709464, 3709464, 2588900, 2155138]⟩]
private theorem success : checkAll pk2_13_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_4_0 lg mn ≤ 102871715047750748 := by decide +kernel
theorem cert : Cert pk2_13_5_4_0 ![5000000000000,1490000000000,0,0] 102871715047750748 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_4_0 102871715047750748 ≤ 105196632140208824 := by decide +kernel
end pk2_13_5_4_0_v

namespace pk2_13_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145939309546,88700673770,0,214288605],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047532738],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7217351313,116329994,254323368],
![0,0,0,0],
![204728986164,508896219400,71546221597,1439775015],
![7979316136118,0,0,0],
![40066547334360,0,0,0],
![0,906216212440,67660786747,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067104697522,124095708210,23085011260,440578224]
  | some i => match i.val with
    | 1 => ![448875089306,122846143122,18914109598,401976846]
    | 3 => ![414177904920,122846143122,18914109562,437366520]
    | 4 => ![414177904920,122846143122,18914109562,437366520]
    | 5 => ![1829428115042,119847224912,20430687639,570498969]
    | 7 => ![2008419219042,122981401440,22429622296,454971114]
    | 9 => ![1806251933042,119547272467,26028859539,531302780]
    | 10 => ![2006541144042,122945750136,22408648239,455431880]
    | 12 => ![1703874014042,120107489762,25924650632,570517580]
    | 13 => ![2010515848512,123021217344,22453038096,454456926]
    | 15 => ![3065395855662,119729041380,20328747788,579752485]
    | 16 => ![3602057486850,168742671866,51989244452,297801468]
    | 17 => ![2593744288752,121406823404,21503509239,475310180]
    | 18 => ![2570874940042,122734101564,22284165008,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122845363119,18913031179,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 62013401, 62013401, 62013401, 95391791, 62013401, 62013401, 62013401, 95391791, 58375513, 39196622, 96323350, 100640623, 147760845, 175818840],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4155996, 4155996, 4155996, 6501148, 6501148, 6501148, 4155996, 6501148, 6501148, 6501148, 4155996, 6917374, 10401654, 4116615, 3934102, 2608408, 2165671]⟩,
⟨67524,122845363119,18913031143,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 95974038, 100640623, 147657552, 175818840],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4131382, 3934102, 2610129, 2165671]⟩,
⟨67524,122845363119,18913031143,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 95974038, 100640623, 147657552, 175818840],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4131382, 3934102, 2610129, 2165671]⟩,
⟨52162,119846444909,20429665685,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985787, 66985787, 66985787, 126115264, 66985787, 66985787, 66985787, 126833350, 63027592, 53795003, 102279396, 102325710, 149522073, 177094423],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3746912, 6007603, 6007603, 6007603, 3097667, 6007603, 6007603, 6007603, 3077561, 6397024, 7528493, 3864823, 3862865, 2579077, 2150264]⟩,
⟨53724,122980621437,22428596164,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539672, 73539672, 73539672, 138454368, 73539672, 73539672, 73539672, 139172454, 69159294, 58211699, 104081379, 104546748, 150054927, 177458967],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 3391635, 5453780, 5453780, 5453780, 2808459, 5453780, 5453780, 5453780, 2792689, 5810310, 6938450, 3789729, 3773547, 2570203, 2145861]⟩,
⟨51492,119546492464,26027840555,0,0,0,0,[124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 134578176, 134578176, 134169302, 85340449, 85340449, 85340449, 134578176, 85340449, 85340449, 85340449, 134578176, 80199899, 53223115, 102046069, 108545901, 149453077, 177047221],[3142404, 3142404, 3142404, 3142404, 3142404, 3142404, 3142404, 3142404, 2893584, 2893584, 2902564, 4672570, 4672570, 4672570, 2893584, 4672570, 4672570, 4672570, 2893584, 4980298, 7610128, 3874687, 3634490, 2580226, 2150834]⟩,
⟨54930,122944970133,22407624821,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470903, 73470903, 73470903, 138324896, 73470903, 73470903, 73470903, 139042982, 69094956, 58165356, 104062471, 104523444, 150049336, 177455142],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 3394662, 5459255, 5459255, 5459255, 2811303, 5459255, 5459255, 5459255, 2795533, 5816150, 6944412, 3790386, 3774358, 2570296, 2145907]⟩,
⟨51440,120106709759,25923624300,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 79880240, 50696888, 101015385, 108430113, 149148299, 176838712],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3058319, 3058319, 3058319, 4744666, 4744666, 4744666, 3058319, 4744666, 4744666, 4744666, 3058319, 5002411, 7999098, 3918259, 3638517, 2585302, 2153353]⟩,
⟨59598,123020437341,22451976108,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616445, 73616445, 73616445, 138598910, 73616445, 73616445, 73616445, 139316996, 69231122, 58263437, 104102488, 104572766, 150061169, 177463237],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 3388255, 5447668, 5447668, 5447668, 2805285, 5447668, 5447668, 5447668, 2789515, 5803790, 6931793, 3788995, 3772643, 2570099, 2145809]⟩,
⟨49350,119728261377,20327737764,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651559, 66651559, 66651559, 125486006, 66651559, 66651559, 66651559, 126204092, 62714894, 84293145, 102212443, 102212443, 153201534, 177390660],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3765183, 6037942, 6037942, 6037942, 3115287, 6037942, 6037942, 6037942, 3095180, 6429128, 4734862, 3867654, 3867654, 2517800, 2146686]⟩,
⟨29424,168741891863,51988320222,0,0,0,0,[202924353, 248315005, 248315005, 202924353, 248315005, 202924353, 248315005, 202924353, 250671240, 250671240, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159832982, 97535551, 120125257, 137390773, 154799169, 180704666],[1838276, 1464467, 1464467, 1838276, 1464467, 1838276, 1464467, 1838276, 1445062, 1445062, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2407362, 4065369, 3265389, 2831817, 2491194, 2106658]⟩,
⟨50208,121406043401,21502491893,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503235, 70503235, 70503235, 132737620, 70503235, 70503235, 70503235, 133455706, 66318456, 72654900, 103517734, 103517734, 151797433, 178651075],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 3554625, 5695507, 5695507, 5695507, 2934005, 5695507, 5695507, 5695507, 2918235, 6068178, 5524216, 3812473, 3812473, 2541184, 2131462]⟩,
⟨47855,122733321561,22283157203,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062763, 73062763, 73062763, 137556483, 73062763, 73062763, 73062763, 138274569, 68713106, 72090585, 104385129, 104385129, 151729351, 178604498],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 3414704, 5491746, 5491746, 5491746, 2828178, 5491746, 5491746, 5491746, 2812408, 5850811, 5569140, 3779167, 3779167, 2542318, 2132025]⟩,
⟨60285,124094928207,23083922875,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 118994827, 75688488, 75688488, 75688488, 142499978, 75688488, 75688488, 75688488, 143218064, 71169690, 59659797, 104672194, 105274958, 150229633, 177578489],[2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 3297042, 5292385, 5292385, 5292385, 2719614, 5292385, 5292385, 5292385, 2703844, 5642451, 6769303, 3769185, 3748226, 2567294, 2144417]⟩]
private theorem success : checkAll pk2_13_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_0_0 lg mn ≤ 114761805597713810 := by decide +kernel
theorem cert : Cert pk2_13_8_0_0 ![5000000000000,1490000000000,0,0] 114761805597713810 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_0_0 114761805597713810 ≤ 117153949222133640 := by decide +kernel
end pk2_13_8_0_0_v

namespace pk2_13_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55154149061,0,214288605],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047532337],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11726895097,0,266266713],
![0,0,0,0],
![257634986440,1450848241554,137091214372,1525583042],
![7814937864358,0,0,0],
![39491908501750,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067104695374,124095708210,23085011138,440578224]
  | some i => match i.val with
    | 1 => ![448875089306,122728453483,18940756604,401977235]
    | 3 => ![414177904920,122728453483,18940756604,437366520]
    | 4 => ![414177904920,122728453483,18940756604,437366520]
    | 5 => ![1829428115042,119847234307,20430687479,570499065]
    | 7 => ![2008419114862,122981401440,22429622404,454971114]
    | 9 => ![1794370715042,119494432318,26202507158,536701709]
    | 10 => ![2006541144042,122945750136,22408648058,455431842]
    | 12 => ![1703874014042,119989800123,25924650692,571366109]
    | 13 => ![2010515848512,123021217344,22453038224,454456926]
    | 15 => ![3065395855662,119996718173,20328748058,579752225]
    | 16 => ![3954511095968,169860798985,52354180442,361332198]
    | 17 => ![2593744288752,121406823404,21503509170,475309566]
    | 18 => ![2570874864132,122734101564,22284165008,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122727673480,18939678185,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 93731871, 173368745, 145283841, 173368310],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 6492177, 6492177, 6492177, 4673122, 6492177, 6492177, 6492177, 4673122, 6952766, 11063389, 4234126, 2195265, 2658477, 2195270]⟩,
⟨67524,122727673480,18939678185,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4251770, 2195265, 2660746, 2195270]⟩,
⟨67524,122727673480,18939678185,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4251770, 2195265, 2660746, 2195270]⟩,
⟨52162,119846454304,20429665525,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 99687917, 175024224, 147045069, 174643893],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3746912, 6007602, 6007602, 6007602, 3097667, 6007602, 6007602, 6007602, 3097667, 6433658, 7872652, 3974378, 2175269, 2620329, 2179863]⟩,
⟨53724,122980621437,22428596272,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 101489901, 146945235, 147577923, 173368310],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 3391635, 5453779, 5453779, 5453779, 2808459, 5453779, 5453779, 5453779, 2808459, 5842700, 7233796, 3898199, 2621991, 2611455, 2195270]⟩,
⟨51492,119493652315,26201488174,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 99334978, 181437357, 146940703, 174572493],[3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 4638707, 4638707, 4638707, 3165337, 4638707, 4638707, 4638707, 3165337, 4968134, 8008960, 3989298, 2097808, 2622091, 2180725]⟩,
⟨54930,122944970133,22407624640,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 101470993, 177221958, 147572332, 175004612],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 3394662, 5459253, 5459253, 5459253, 2811303, 5459253, 5459253, 5459253, 2811303, 5848540, 7239758, 3898998, 2148724, 2611548, 2175506]⟩,
⟨51440,119989020120,25923624360,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 98423906, 170456466, 146671295, 174388182],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 4692891, 4692891, 4692891, 3340019, 4692891, 4692891, 4692891, 3340019, 5027096, 8387781, 4027814, 2230441, 2628007, 2182952]⟩,
⟨59598,123020437341,22451976236,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 101511009, 177271280, 147584165, 175012707],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 3388255, 5447667, 5447667, 5447667, 2805285, 5447667, 5447667, 5447667, 2805285, 5836180, 7227139, 3897307, 2148128, 2611351, 2175408]⟩,
⟨49350,119995938170,20327738034,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 81997500, 112130962, 174910958, 150724530, 174385472],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3765183, 6037940, 6037940, 6037940, 3115287, 6037940, 6037940, 6037940, 3115287, 6465762, 4871401, 3509832, 2176637, 2559052, 2182984]⟩,
⟨29424,169860018982,52353256212,0,0,0,0,[202924353, 250671240, 202924353, 250671240, 202924353, 250671240, 250671240, 170456466, 170456466, 170456466, 250671240, 171652994, 171652994, 171652994, 202924353, 171652994, 171652994, 171652994, 170456466, 160595590, 103936881, 121082088, 202924353, 153371415, 178971964],[1838276, 1445062, 1838276, 1445062, 1838276, 1445062, 1445062, 2230441, 2230441, 2230441, 1445062, 2215989, 2215989, 2215989, 1838276, 2215989, 2215989, 2215989, 2230441, 2394662, 3794753, 3238598, 1838276, 2514971, 2127586]⟩,
⟨50208,121406043401,21502491824,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 70359255, 107382633, 176216248, 149320429, 176200545],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 3554625, 5695505, 5695505, 5695505, 2934005, 5695505, 5695505, 5695505, 2934005, 6100568, 5706969, 3674939, 2160871, 2582435, 2161061]⟩,
⟨47855,122733321561,22283157203,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 69794940, 107152397, 177083643, 149252347, 173368310],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 3414704, 5491745, 5491745, 5491745, 2828178, 5491745, 5491745, 5491745, 2828178, 5883201, 5752611, 3682945, 2150394, 2583569, 2195270]⟩,
⟨60285,124094928207,23083922753,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 118994827, 75688504, 75688504, 75688504, 142499978, 75688504, 75688504, 75688504, 142499978, 70812862, 57364152, 102080715, 177973472, 147752629, 175127959],[2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 3297042, 5292383, 5292383, 5292383, 2719614, 5292383, 5292383, 5292383, 2719614, 5670858, 7047491, 3873223, 2139646, 2608545, 2174016]⟩]
private theorem success : checkAll pk2_13_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_8_0 lg mn ≤ 112680701718494462 := by decide +kernel
theorem cert : Cert pk2_13_8_8_0 ![5000000000000,1490000000000,0,0] 112680701718494462 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_8_0 112680701718494462 ≤ 115072845342914292 := by decide +kernel
end pk2_13_8_8_0_v

namespace pk2_13_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145939309546,88700673770,0,214288605],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047532738],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7217351313,116329994,254323368],
![0,0,0,0],
![204728986164,508896219400,71546221597,1439775015],
![7979316136118,0,0,0],
![40066547334360,0,0,0],
![0,906216212440,67660786747,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941213594042,121705329980,21679085078,479606780]
  | some i => match i.val with
    | 1 => ![448875089306,122846143122,18914109598,401976846]
    | 3 => ![414177904920,122846143122,18914109562,437366520]
    | 4 => ![414177904920,122846143122,18914109562,437366520]
    | 5 => ![1829428115042,119847224912,20430687639,570498969]
    | 7 => ![2008419219042,122981401440,22429622296,454971114]
    | 9 => ![1806251933042,119547272467,26028859539,531302780]
    | 10 => ![2006541144042,122945750136,22408648239,455431880]
    | 12 => ![1703874014042,120107489762,25924650632,570517580]
    | 13 => ![2010515848512,123021217344,22453038096,454456926]
    | 15 => ![2563320584142,119729041380,20328747788,579752485]
    | 16 => ![3330070482025,147203097932,48216457839,361332198]
    | 17 => ![2134816367042,121406823404,21503509239,475310180]
    | 18 => ![2100932459706,122734101564,22284165008,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122845363119,18913031179,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 62013401, 62013401, 62013401, 95391791, 62013401, 62013401, 62013401, 95391791, 58375513, 39196622, 96323350, 100640623, 147760845, 175818840],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4155996, 4155996, 4155996, 6501148, 6501148, 6501148, 4155996, 6501148, 6501148, 6501148, 4155996, 6917374, 10401654, 4116615, 3934102, 2608408, 2165671]⟩,
⟨67524,122845363119,18913031143,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 95974038, 100640623, 147657552, 175818840],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4131382, 3934102, 2610129, 2165671]⟩,
⟨67524,122845363119,18913031143,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 95974038, 100640623, 147657552, 175818840],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4131382, 3934102, 2610129, 2165671]⟩,
⟨52162,119846444909,20429665685,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985787, 66985787, 66985787, 126115264, 66985787, 66985787, 66985787, 126833350, 63027592, 53795003, 102279396, 102325710, 149522073, 177094423],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3746912, 6007603, 6007603, 6007603, 3097667, 6007603, 6007603, 6007603, 3077561, 6397024, 7528493, 3864823, 3862865, 2579077, 2150264]⟩,
⟨53724,122980621437,22428596164,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539672, 73539672, 73539672, 138454368, 73539672, 73539672, 73539672, 139172454, 69159294, 58211699, 104081379, 104546748, 150054927, 177458967],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 3391635, 5453780, 5453780, 5453780, 2808459, 5453780, 5453780, 5453780, 2792689, 5810310, 6938450, 3789729, 3773547, 2570203, 2145861]⟩,
⟨51492,119546492464,26027840555,0,0,0,0,[124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 134578176, 134578176, 134169302, 85340449, 85340449, 85340449, 134578176, 85340449, 85340449, 85340449, 134578176, 80199899, 53223115, 102046069, 108545901, 149453077, 177047221],[3142404, 3142404, 3142404, 3142404, 3142404, 3142404, 3142404, 3142404, 2893584, 2893584, 2902564, 4672570, 4672570, 4672570, 2893584, 4672570, 4672570, 4672570, 2893584, 4980298, 7610128, 3874687, 3634490, 2580226, 2150834]⟩,
⟨54930,122944970133,22407624821,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470903, 73470903, 73470903, 138324896, 73470903, 73470903, 73470903, 139042982, 69094956, 58165356, 104062471, 104523444, 150049336, 177455142],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 3394662, 5459255, 5459255, 5459255, 2811303, 5459255, 5459255, 5459255, 2795533, 5816150, 6944412, 3790386, 3774358, 2570296, 2145907]⟩,
⟨51440,120106709759,25923624300,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 79880240, 50696888, 101015385, 108430113, 149148299, 176838712],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3058319, 3058319, 3058319, 4744666, 4744666, 4744666, 3058319, 4744666, 4744666, 4744666, 3058319, 5002411, 7999098, 3918259, 3638517, 2585302, 2153353]⟩,
⟨59598,123020437341,22451976108,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616445, 73616445, 73616445, 138598910, 73616445, 73616445, 73616445, 139316996, 69231122, 58263437, 104102488, 104572766, 150061169, 177463237],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 3388255, 5447668, 5447668, 5447668, 2805285, 5447668, 5447668, 5447668, 2789515, 5803790, 6931793, 3788995, 3772643, 2570099, 2145809]⟩,
⟨49350,119728261377,20327737764,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651559, 66651559, 66651559, 125486006, 66651559, 66651559, 66651559, 126204092, 62714894, 71904181, 102212443, 102212443, 151706862, 177390660],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3765183, 6037942, 6037942, 6037942, 3115287, 6037942, 6037942, 6037942, 3095180, 6429128, 5583979, 3867654, 3867654, 2542692, 2146686]⟩,
⟨29424,147202317929,48215533609,0,0,0,0,[202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 158086673, 158086673, 158086673, 170456466, 158086673, 158086673, 158086673, 202924353, 148260016, 90824131, 117387041, 133198788, 153989467, 180150721],[1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 1838276, 1838276, 2230441, 1838276, 2436444, 2436444, 2436444, 2230441, 2436444, 2436444, 2436444, 1838276, 2600095, 4380997, 3342060, 2923877, 2504678, 2113348]⟩,
⟨50208,121406043401,21502491893,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503235, 70503235, 70503235, 132737620, 70503235, 70503235, 70503235, 133455706, 66318456, 61330612, 103517734, 103517734, 150431209, 177716395],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 3554625, 5695507, 5695507, 5695507, 2934005, 5695507, 5695507, 5695507, 2918235, 6068178, 6576666, 3812473, 3812473, 2563937, 2142752]⟩,
⟨47855,122733321561,22283157203,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062763, 73062763, 73062763, 137556483, 73062763, 73062763, 73062763, 138274569, 68713106, 60494515, 104385129, 104385129, 150330338, 177647385],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 3414704, 5491746, 5491746, 5491746, 2828178, 5491746, 5491746, 5491746, 2812408, 5850811, 6673064, 3779167, 3779167, 2565617, 2143585]⟩,
⟨54277,121704549977,21678028235,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 111747785, 71078894, 71078894, 71078894, 133821422, 71078894, 71078894, 71078894, 134539508, 66857033, 56553369, 103404791, 103712818, 149854857, 177322092],[2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 3523156, 5649679, 5649679, 5649679, 2910203, 5649679, 5649679, 5649679, 2894433, 6019291, 7151802, 3817247, 3804226, 2573535, 2147514]⟩]
private theorem success : checkAll pk2_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_0_0 lg mn ≤ 112499640690377950 := by decide +kernel
theorem cert : Cert pk2_13_9_0_0 ![5000000000000,1490000000000,0,0] 112499640690377950 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_0_0 112499640690377950 ≤ 114824557782836026 := by decide +kernel
end pk2_13_9_0_0_v

namespace pk2_13_9_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55154149061,0,214288605],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047532337],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11726895097,0,266266713],
![0,0,0,0],
![257634986440,1450848241554,137091214372,1525583042],
![7814937864358,0,0,0],
![39491908501750,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941213594042,121705329980,21679085114,480455309]
  | some i => match i.val with
    | 1 => ![448875089306,122728453483,18940756604,401977235]
    | 3 => ![414177904920,122728453483,18940756604,437366520]
    | 4 => ![414177904920,122728453483,18940756604,437366520]
    | 5 => ![1829428115042,119847234307,20430687479,570499065]
    | 7 => ![2008419219042,122981401440,22429622558,454971114]
    | 9 => ![1794370715042,119494432318,26202507158,536701709]
    | 10 => ![2006541144042,122945750136,22408648058,455431842]
    | 12 => ![1703874014042,119989800123,25924651058,571366109]
    | 13 => ![2010515848512,123021217344,22453038224,454456926]
    | 15 => ![2563320597382,119996606691,20328748058,579752225]
    | 16 => ![3314073653042,159321796242,48419050042,297801468]
    | 17 => ![2134816367042,121406823404,21503509170,475309566]
    | 18 => ![1994275473042,122712851192,22271668058,460130609]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122727673480,18939678185,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 93731871, 170456466, 145283841, 173368310],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 6492177, 6492177, 6492177, 4673122, 6492177, 6492177, 6492177, 4673122, 6952766, 11063389, 4234126, 2230441, 2658477, 2195270]⟩,
⟨67524,122727673480,18939678185,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4251770, 2195265, 2660746, 2195270]⟩,
⟨67524,122727673480,18939678185,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4251770, 2195265, 2660746, 2195270]⟩,
⟨52162,119846454304,20429665525,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 99687917, 175024224, 147045069, 174643893],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3746912, 6007602, 6007602, 6007602, 3097667, 6007602, 6007602, 6007602, 3097667, 6433658, 7872652, 3974378, 2175269, 2620329, 2179863]⟩,
⟨53724,122980621437,22428596426,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 101489901, 177245263, 147577923, 175008437],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 3391635, 5453779, 5453779, 5453779, 2808459, 5453779, 5453779, 5453779, 2808459, 5842700, 7233796, 3898199, 2148442, 2611455, 2175460]⟩,
⟨51492,119493652315,26201488174,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 99334978, 181437357, 146940703, 174572493],[3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 4638707, 4638707, 4638707, 3165337, 4638707, 4638707, 4638707, 3165337, 4968134, 8008960, 3989298, 2097808, 2622091, 2180725]⟩,
⟨54930,122944970133,22407624640,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 101470993, 177221958, 147572332, 175004612],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 3394662, 5459253, 5459253, 5459253, 2811303, 5459253, 5459253, 5459253, 2811303, 5848540, 7239758, 3898998, 2148724, 2611548, 2175506]⟩,
⟨51440,119989020120,25923624726,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 98423906, 181128628, 146671295, 174388182],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 4692891, 4692891, 4692891, 3340019, 4692891, 4692891, 4692891, 3340019, 5027096, 8387781, 4027814, 2101537, 2628007, 2182952]⟩,
⟨59598,123020437341,22451976236,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 101511009, 177271280, 147584165, 175012707],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 3388255, 5447667, 5447667, 5447667, 2805285, 5447667, 5447667, 5447667, 2805285, 5836180, 7227139, 3897307, 2148128, 2611351, 2175408]⟩,
⟨49350,119995826688,20327738034,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 69608536, 107076345, 174910958, 149229858, 174910522],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3765183, 6037940, 6037940, 6037940, 3115287, 6037940, 6037940, 6037940, 3115287, 6465762, 5769531, 3685589, 2176637, 2583944, 2176642]⟩,
⟨29424,159321016239,48418125812,0,0,0,0,[228462254, 202924353, 228462254, 202924353, 228462254, 202924353, 228462254, 202924353, 228462254, 170456466, 202924353, 158750927, 158750927, 158750927, 170456466, 158750927, 158750927, 158750927, 228462254, 148524638, 88133752, 114634513, 202924353, 151464840, 177667611],[1627962, 1838276, 1627962, 1838276, 1627962, 1838276, 1627962, 1838276, 1627962, 2230441, 1838276, 2425382, 2425382, 2425382, 2230441, 2425382, 2425382, 2425382, 1627962, 2595688, 4516889, 3422780, 1838276, 2546723, 2143341]⟩,
⟨50208,121406043401,21502491824,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 59034967, 102762397, 176216248, 147954205, 175265865],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 3554625, 5695505, 5695505, 5695505, 2934005, 5695505, 5695505, 5695505, 2934005, 6100568, 6841342, 3844404, 2160871, 2605188, 2172350]⟩,
⟨47855,122712071189,22270660253,0,0,0,0,[137479339, 137004305, 137479339, 137479339, 137479339, 137479339, 137479339, 137479339, 137479339, 137479339, 114802335, 73021804, 73021804, 73021804, 137479339, 73021804, 73021804, 73021804, 137479339, 68317943, 55567050, 101347509, 177069758, 147535817, 174979631],[2829872, 2840304, 2829872, 2829872, 2829872, 2829872, 2829872, 2829872, 2829872, 2829872, 3416944, 5495007, 5495007, 5495007, 2829872, 5495007, 5495007, 5495007, 2829872, 5886681, 7278697, 3904219, 2150562, 2612156, 2175808]⟩,
⟨54277,121704549977,21678028271,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 111747785, 71078911, 71078911, 71078911, 133821422, 71078911, 71078911, 71078911, 133821422, 66500205, 54257724, 100813312, 176411332, 147377853, 174871562],[2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 3523156, 5649678, 5649678, 5649678, 2910203, 5649678, 5649678, 5649678, 2910203, 6051681, 7462441, 3926802, 2158515, 2614787, 2177113]⟩]
private theorem success : checkAll pk2_13_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_8_0 lg mn ≤ 110418580527602209 := by decide +kernel
theorem cert : Cert pk2_13_9_8_0 ![5000000000000,1490000000000,0,0] 110418580527602209 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_8_0 110418580527602209 ≤ 112743497620060285 := by decide +kernel
end pk2_13_9_8_0_v

namespace pk2_16_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1260775250148,0,0,274544896],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![876139707818,124364001773,6681093415,53993465],
![0,0,0,0],
![0,0,0,0],
![0,0,0,850600151],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10462504275,0,229536984],
![0,0,0,0],
![0,289943296463,62502853118,1920736898],
![2896082111772,0,0,0],
![38993232636952,0,0,0],
![0,1140008552082,58541743086,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3007890493508,140407672950,27052996569,370674554]
  | some i => match i.val with
    | 1 => ![448875083390,131827305547,16881879736,401977412]
    | 3 => ![414177904920,132175901377,16803017169,437366520]
    | 4 => ![414177904920,132175901377,16803017169,437366520]
    | 5 => ![2515094967228,133062040573,22620790974,451209108]
    | 7 => ![2784077963508,136754109870,25040025226,404198046]
    | 9 => ![2702424248298,135421208785,28515096486,416428398]
    | 10 => ![2779977622508,136687175202,25003147569,404812188]
    | 12 => ![2595580346868,133948740513,27464257971,434875662]
    | 13 => ![2746833649508,136146113154,24705050981,409776516]
    | 15 => ![2516706414214,133079794373,22635285497,450454908]
    | 16 => ![4357132478554,163371848832,41474011741,361332198]
    | 17 => ![2961593612508,134916500790,24027580481,421059006]
    | 18 => ![2806354142508,137117743236,25240378181,400861332]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131826525544,16880801317,140361184,2766584,103142248,3828346,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 143559294, 143559294, 121458530, 77255540, 77255540, 77255540, 143559294, 77255540, 77255540, 77255540, 143559294, 72278956, 63805705, 95628631, 95628636, 132401847, 160657571],[4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 2696350, 2696350, 3228057, 5183980, 5183980, 5183980, 2696350, 5183980, 5183980, 5183980, 2696350, 5554144, 6317137, 4145984, 4145984, 2941379, 2393629]⟩,
⟨67524,132175121374,16801938750,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 141632958, 141632958, 121052021, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72037045, 62949534, 95541006, 95541011, 132298554, 160586905],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 2738654, 2738654, 3239440, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5573402, 6405038, 4149688, 4149688, 2943647, 2394806]⟩,
⟨67524,132175121374,16801938750,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 141632958, 141632958, 121052021, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72037045, 62949534, 95541006, 95541011, 132298554, 160586905],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 2738654, 2738654, 3239440, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5573402, 6405038, 4149688, 4149688, 2943647, 2394806]⟩,
⟨52162,133061260570,22619769020,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 180875717, 146945235, 151040547, 96071642, 96071642, 96071642, 180875717, 96071642, 96071642, 96071642, 180875717, 89882978, 83680464, 101550529, 102005204, 134799646, 162297988],[2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2104592, 2621991, 2553789, 4127256, 4127256, 4127256, 2104592, 4127256, 4127256, 4127256, 2104592, 4428535, 4771302, 3895636, 3876415, 2888721, 2366310]⟩,
⟨53724,136753329867,25038999094,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 195809261, 195809261, 163510826, 104003558, 104003558, 104003558, 195809261, 104003558, 104003558, 104003558, 170456466, 97303942, 90317759, 104693237, 104693242, 135600405, 162845815],[2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 1924216, 1924216, 2346112, 3792435, 3792435, 3792435, 1924216, 3792435, 3792435, 3792435, 2230441, 4075160, 4406574, 3768454, 3768453, 2871135, 2357187]⟩,
⟨51492,135420428782,28514077502,0,0,0,0,[150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 198676650, 198676650, 170456466, 107963670, 107963670, 107963670, 198676650, 107963670, 107963670, 107963670, 198676650, 107963670, 88302912, 104104307, 108554432, 135357323, 162679514],[2570541, 2570541, 2570541, 2570541, 2570541, 2570541, 2570541, 2570541, 1889582, 1889582, 2230441, 3654735, 3654735, 3654735, 1889582, 3654735, 3654735, 3654735, 1889582, 3654735, 4508344, 3788932, 3634194, 2876473, 2359956]⟩,
⟨54930,136686395199,25002124151,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 195581621, 170456466, 163320735, 103882647, 103882647, 103882647, 195581621, 103882647, 103882647, 103882647, 195581621, 97190820, 90216583, 104652262, 104652267, 135588198, 162837464],[2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 1926966, 2230441, 2349278, 3797046, 3797046, 3797046, 1926966, 3797046, 3797046, 3797046, 1926966, 4079942, 4411684, 3769878, 3769878, 2871403, 2357326]⟩,
⟨51440,133947960510,27463231639,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 170456466, 192744835, 176006872, 104740239, 104740239, 104740239, 192744835, 104740239, 104740239, 104740239, 146945235, 104740239, 85666484, 102540450, 107386834, 135039250, 162461909],[2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2230441, 1961230, 2163400, 3766819, 3766819, 3766819, 1961230, 3766819, 3766819, 3766819, 2621991, 3766819, 4653179, 3853787, 3674793, 2883459, 2363580]⟩,
⟨59598,136145333151,24703988993,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 193741517, 170456466, 161784154, 102905280, 102905280, 102905280, 193741517, 102905280, 102905280, 102905280, 193741517, 96276413, 89398739, 104321044, 104321048, 135489529, 162769961],[2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 1949191, 2230441, 2374868, 3838364, 3838364, 3838364, 1949191, 3838364, 3838364, 3838364, 1949191, 4118599, 4452994, 3781395, 3781395, 2873570, 2358450]⟩,
⟨49350,133079014370,22634275473,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 180965189, 180965189, 151115261, 96119165, 96119165, 96119165, 170456466, 96119165, 96119165, 96119165, 180965189, 89927440, 83720231, 101570351, 102021309, 134804443, 162301270],[2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2103511, 2103511, 2552545, 4125247, 4125247, 4125247, 2230441, 4125247, 4125247, 4125247, 2103511, 4426289, 4768937, 3894798, 3875734, 2888615, 2366256]⟩,
⟨29424,163371068829,41473087511,0,0,0,0,[170456466, 202924353, 170456466, 224742911, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 157885481, 157885481, 157885481, 170456466, 157885481, 157885481, 157885481, 202924353, 147714943, 129133695, 122953222, 122953227, 140283369, 166049592],[2230441, 1838276, 2230441, 1658592, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2439795, 2439795, 2439795, 2230441, 2439795, 2439795, 2439795, 1838276, 2609173, 3013150, 3186205, 3186205, 2768293, 2303832]⟩,
⟨50208,134915720787,24026563135,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 189559601, 170456466, 158292038, 100684066, 100684066, 100684066, 170456466, 100684066, 100684066, 100684066, 189559601, 94198283, 94698049, 103568299, 103568303, 136128867, 163207354],[2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 1999703, 2230441, 2433024, 3932266, 3932266, 3932266, 2230441, 3932266, 3932266, 3932266, 1999703, 4210567, 4185324, 3810335, 3810335, 2859530, 2351166]⟩,
⟨47855,137116963233,25239370376,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 197046007, 197046007, 164543572, 104660452, 104660452, 104660452, 170456466, 104660452, 104660452, 104660452, 197046007, 97918521, 90867437, 104915852, 104915856, 135666721, 162891184],[2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 1909278, 1909278, 2328913, 3769594, 3769594, 3769594, 2230441, 3769594, 3769594, 3769594, 1909278, 4049179, 4378809, 3760713, 3760713, 2869679, 2356431]⟩,
⟨67749,140406892947,27051868998,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 202924353, 208235009, 173886966, 110603463, 110603463, 110603463, 146945235, 110603463, 110603463, 110603463, 202924353, 103478700, 95840450, 106929872, 106929877, 136266692, 163301645],[2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 1838276, 1794541, 2189006, 3562946, 3562946, 3562946, 2621991, 3562946, 3562946, 3562946, 1838276, 3814123, 4137029, 3690682, 3690682, 2856503, 2349596]⟩]
private theorem success : checkAll pk2_16_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_16_16_16_0 lg mn ≤ 124150960598403384 := by decide +kernel
theorem cert : Cert pk2_16_16_16_0 ![5000000000000,1490000000000,0,0] 124150960598403384 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_16_16_16_0 124150960598403384 ≤ 126626622670653196 := by decide +kernel
end pk2_16_16_16_0_v

namespace pk2_20_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157100913348,145289783460,2023071104,146360273],
![0,0,0,0],
![0,0,0,0],
![0,0,0,995358894],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5577140036,1056057691,153400366],
![0,0,0,0],
![0,382659297591,71322066620,1551020089],
![6153599533178,0,0,0],
![39101504130282,0,0,0],
![0,997802438996,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223504735644,127553187128,24831654332,407668086]
  | some i => match i.val with
    | 1 => ![448875069630,119395372887,19695010141,401976846]
    | 3 => ![414177914414,119395372887,19695010141,437366520]
    | 4 => ![414177914414,119395372887,19695010214,437366520]
    | 5 => ![1829428111152,119847224912,20430687508,524335784]
    | 7 => ![2008419219042,122981401440,22429622427,454971130]
    | 9 => ![1804720995042,119527327897,26051233643,541184684]
    | 10 => ![2006541144042,122945750136,22408647882,455558684]
    | 12 => ![1703874014042,120107093983,25590891056,541083834]
    | 13 => ![2010515848512,123021217344,22453038517,454456926]
    | 15 => ![2680632260952,119729051317,20328747817,527879985]
    | 16 => ![4492849268042,152494877695,49966184477,361332198]
    | 17 => ![3055045169060,121406823404,21503509142,487031684]
    | 18 => ![3141997833236,125348617286,23818261117,424544922]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119394592884,19693931722,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 104551248, 104551248, 141853527, 169960505],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6834333, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,119394592884,19693931722,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 3773391, 3773391, 2736079, 2238701]⟩,
⟨67524,119394592884,19693931795,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 3773391, 3773391, 2736079, 2238701]⟩,
⟨52162,119846444909,20429665554,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138603357, 138603357, 115740948, 73618771, 73618771, 73618771, 138603357, 73618771, 73618771, 73618771, 145122232, 72115898, 73694145, 105368667, 105368667, 143614755, 170777924],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2805187, 2805187, 3388151, 5447483, 5447483, 5447483, 2805187, 5447483, 5447483, 5447483, 2662026, 5567125, 5441483, 3744968, 3744968, 2695132, 2226558]⟩,
⟨53724,122980621437,22428596295,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 146945235, 146945235, 126044736, 80172656, 80172656, 80172656, 150942461, 80172656, 80172656, 80172656, 157461336, 78247600, 78110841, 107589706, 107589706, 144147609, 171600632],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2621991, 2621991, 3099642, 4982183, 4982183, 4982183, 2555422, 4982183, 4982183, 4982183, 2446859, 5115353, 5124813, 3667739, 3667739, 2683430, 2216621]⟩,
⟨51492,119526547894,26050214659,0,0,0,0,[124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 170456466, 170456466, 144712835, 89356837, 89356837, 89356837, 170456466, 89356837, 89356837, 89356837, 170456466, 89356837, 73084482, 104830255, 104830255, 143541202, 171185768],[3145359, 3145359, 3145359, 3145359, 3145359, 3145359, 3145359, 3145359, 2230441, 2230441, 2671017, 4455110, 4455110, 4455110, 2230441, 4455110, 4455110, 4455110, 2230441, 4455110, 5490017, 3763689, 3763689, 2696747, 2221632]⟩,
⟨54930,122944970133,22407624464,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150812989, 150812989, 125936620, 80103887, 80103887, 80103887, 150812989, 80103887, 80103887, 80103887, 157331864, 78183261, 78064498, 107566401, 107566401, 144142018, 171596807],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2557579, 2557579, 3102669, 4986940, 4986940, 4986940, 2557579, 4986940, 4986940, 4986940, 2449015, 5119803, 5128019, 3668549, 3668549, 2683553, 2216667]⟩,
⟨51440,120106313980,25589864724,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 170456466, 170456466, 142339935, 86314328, 86314328, 86314328, 170456466, 86314328, 86314328, 86314328, 146945235, 86314328, 70596030, 106052194, 106052194, 143240981, 170980377],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2230441, 2230441, 2723128, 4614646, 4614646, 4614646, 2230441, 4614646, 4614646, 4614646, 2621991, 4614646, 5688119, 3721200, 3721200, 2703340, 2224113]⟩,
⟨59598,123020437341,22451976529,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 151087003, 151087003, 126165436, 80249429, 80249429, 80249429, 151087003, 80249429, 80249429, 80249429, 157605878, 78319428, 78162579, 107615724, 107615724, 144153851, 171604902],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2553015, 2553015, 3096263, 4976872, 4976872, 4976872, 2553015, 4976872, 4976872, 4976872, 2444452, 5110384, 5121234, 3666834, 3666834, 2683293, 2216570]⟩,
⟨49350,119728271314,20327737793,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 137974099, 137974099, 115215485, 73284542, 73284542, 73284542, 137974099, 73284542, 73284542, 73284542, 144492974, 71803199, 94698049, 105255401, 105255401, 146148779, 170664658],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2819006, 2819006, 3402864, 5474091, 5474091, 5474091, 2819006, 5474091, 5474091, 5474091, 2675845, 5592018, 4185324, 3748906, 3748906, 2639482, 2227926]⟩,
⟨29424,152494097692,49965260247,0,0,0,0,[170456466, 170456466, 214075785, 202924353, 202924353, 214075785, 170456466, 202924353, 250671240, 202924353, 147246917, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 146945235, 162715582, 139415437, 138185886, 138185886, 151543727, 176660571],[2230441, 2230441, 1746440, 1838276, 1838276, 1746440, 2230441, 1838276, 1445062, 1838276, 2616967, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2621991, 2359356, 2787353, 2814355, 2814355, 2545409, 2155504]⟩,
⟨50208,121406043401,21502491796,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 145225713, 145225713, 121270956, 77136219, 77136219, 77136219, 145225713, 77136219, 77136219, 77136219, 151744588, 75406762, 103936881, 106560691, 106560691, 147263402, 171969948],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2659754, 2659754, 3233309, 5192235, 5192235, 5192235, 2659754, 5192235, 5192235, 5192235, 2542064, 5311874, 3794753, 3703519, 3703519, 2616693, 2212160]⟩,
⟨47855,125347837283,23817253312,0,0,0,0,[147026211, 147026211, 147026211, 147026211, 147026211, 147026211, 147026211, 147026211, 159514304, 159514304, 133202666, 84725569, 84725569, 84725569, 159514304, 84725569, 84725569, 84725569, 166033178, 82507227, 106082483, 109132638, 109132638, 147522259, 173909346],[2620643, 2620643, 2620643, 2620643, 2620643, 2620643, 2620643, 2620643, 2412669, 2412669, 2923792, 4709142, 4709142, 4709142, 2412669, 4709142, 4709142, 4709142, 2304105, 4841084, 3720147, 3614089, 3614089, 2612382, 2188735]⟩,
⟨67749,127552407125,24830526761,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 165769819, 165769819, 138426344, 88048170, 88048170, 88048170, 165769819, 88048170, 88048170, 88048170, 172288694, 85615796, 83418191, 110258630, 110258630, 144787916, 172038688],[2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2308491, 2308491, 2809075, 4521211, 4521211, 4521211, 2308491, 4521211, 4521211, 4521211, 2208310, 4656193, 4786902, 3574936, 3574936, 2669368, 2211330]⟩]
private theorem success : checkAll pk2_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_0_0_0 lg mn ≤ 118679724933744987 := by decide +kernel
theorem cert : Cert pk2_20_0_0_0 ![5000000000000,1490000000000,0,0] 118679724933744987 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_0_0_0 118679724933744987 ≤ 121155387005994799 := by decide +kernel
end pk2_20_0_0_0_v

namespace pk2_20_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157100913348,145531889500,1968288441,147894203],
![0,0,0,0],
![0,0,0,0],
![0,0,0,982579940],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5577140036,1056057691,153400366],
![0,0,0,0],
![0,282187013871,63212824402,1882887357],
![3086957197708,0,0,0],
![38993232636952,0,0,0],
![0,1144505268350,58541743086,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223504735644,127553187128,24831654480,407668086]
  | some i => match i.val with
    | 1 => ![448875069630,119152944213,19749793168,401976846]
    | 3 => ![414177914414,119152944213,19749793168,437366520]
    | 4 => ![414177914414,119152944213,19749793168,437366520]
    | 5 => ![1829428111152,119847224912,20430687780,539176840]
    | 7 => ![2008419219042,122981401440,22429622368,454971158]
    | 9 => ![1832469860042,119886611294,25645673778,536792740]
    | 10 => ![2006541144042,122945750136,22408647970,455558740]
    | 12 => ![1727088985042,119152837367,25647043168,567961540]
    | 13 => ![2010515848512,123021217344,22453038198,454456926]
    | 15 => ![1820300092812,119729041380,20328747868,543486204]
    | 16 => ![4492849268042,165497863169,50020967368,297801468]
    | 17 => ![2680632260952,121406823404,21503509380,493823140]
    | 18 => ![2680632260952,125320071630,23822787780,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119152164210,19748714749,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 95541006, 95541011, 132401847, 160586905],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6834333, 4149688, 4149688, 2941379, 2394806]⟩,
⟨67524,119152164210,19748714749,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 95541006, 95541011, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 4149688, 4149688, 2943647, 2394806]⟩,
⟨67524,119152164210,19748714749,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 95541006, 95541011, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 4149688, 4149688, 2943647, 2394806]⟩,
⟨52162,119846444909,20429665826,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138265193, 138265193, 115458563, 73439155, 73439155, 73439155, 138265193, 73439155, 73439155, 73439155, 144784067, 71947853, 73694145, 96297556, 96297560, 134163075, 161343455],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2812614, 2812614, 3396058, 5461782, 5461782, 5461782, 2812614, 5461782, 5461782, 5461782, 2669453, 5580503, 5441483, 4117705, 4117705, 2902700, 2382207]⟩,
⟨53724,122980621437,22428596236,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150604297, 150604297, 125762351, 79993040, 79993040, 79993040, 150604297, 79993040, 79993040, 79993040, 157123171, 78079555, 78110841, 98518594, 98518599, 134695929, 162227032],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2561054, 2561054, 3107549, 4994608, 4994608, 4994608, 2561054, 4994608, 4994608, 4994608, 2452490, 5126977, 5124813, 4023811, 4023811, 2890998, 2367492]⟩,
⟨51492,119885831291,25644654794,0,0,0,0,[126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 170456466, 170456466, 142339935, 90194007, 90194007, 90194007, 129133695, 90194007, 90194007, 90194007, 176975341, 87944743, 73769199, 96360207, 102091989, 134172130, 161868683],[3091796, 3091796, 3091796, 3091796, 3091796, 3091796, 3091796, 3091796, 2230441, 2230441, 2723128, 4412825, 4412825, 4412825, 3013150, 4412825, 4412825, 4412825, 2151702, 4526435, 5435508, 4115056, 3872746, 2902501, 2373460]⟩,
⟨54930,122944970133,22407624552,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150474825, 150474825, 125654235, 79924272, 79924272, 79924272, 150474825, 79924272, 79924272, 79924272, 156993699, 78015216, 78064498, 98495289, 98495294, 134690338, 162223207],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2563210, 2563210, 3110576, 4999365, 4999365, 4999365, 2563210, 4999365, 4999365, 4999365, 2454647, 5131428, 5128019, 4024796, 4024796, 2891121, 2367556]⟩,
⟨51440,119152057364,25646016836,0,0,0,0,[119060305, 119060305, 119060305, 119060305, 119060305, 119060305, 119060305, 119060305, 170464918, 170464918, 142346993, 87014713, 87014713, 87014713, 170456466, 87014713, 87014713, 87014713, 146945235, 87014713, 71168871, 95541006, 102093511, 133858412, 161654058],[3295208, 3295208, 3295208, 3295208, 3295208, 3295208, 3295208, 3295208, 2230339, 2230339, 2722973, 4573412, 4573412, 4573412, 2230441, 4573412, 4573412, 4573412, 2621991, 4573412, 5642516, 4149688, 3872682, 2909391, 2377034]⟩,
⟨59598,123020437341,22451976210,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 150748839, 150748839, 125883051, 80069813, 80069813, 80069813, 150748839, 80069813, 80069813, 80069813, 157267713, 78151383, 78162579, 98544612, 98544616, 134702171, 162231302],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2558647, 2558647, 3104169, 4989297, 4989297, 4989297, 2558647, 4989297, 4989297, 4989297, 2450083, 5122009, 5121234, 4022711, 4022711, 2890861, 2367421]⟩,
⟨49350,119728261377,20327737844,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 137635935, 137635935, 114933100, 73104927, 73104927, 73104927, 137635935, 73104927, 73104927, 73104927, 144154809, 71635154, 73468906, 96184289, 96184294, 134135901, 161230188],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2826433, 2826433, 3412397, 5488390, 5488390, 5488390, 2826433, 5488390, 5488390, 5488390, 2683272, 5605396, 5459414, 4122493, 4122493, 2903297, 2384093]⟩,
⟨29424,165497083166,50020043138,0,0,0,0,[241477160, 241477160, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 162715582, 139415437, 129175644, 129175649, 142092047, 167286971],[1520779, 1520779, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1445062, 2230441, 2230441, 2230441, 1838276, 2359356, 2787353, 3012229, 3012229, 2728572, 2283225]⟩,
⟨50208,121406043401,21502492034,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 144887549, 144887549, 120988571, 76956604, 76956604, 76956604, 144887549, 76956604, 76956604, 76956604, 151406423, 75238717, 94698049, 97489580, 97489584, 136697099, 162535479],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2667180, 2667180, 3241216, 5204660, 5204660, 5204660, 2667180, 5204660, 5204660, 5204660, 2547696, 5323498, 4185324, 4067312, 4067312, 2847051, 2362355]⟩,
⟨47855,125319291627,23821779975,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159204082, 159204082, 132943614, 84560795, 84560795, 84560795, 159204082, 84560795, 84560795, 84560795, 165722956, 82353068, 94698049, 100066556, 100066560, 136697099, 163596101],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2417835, 2417835, 2929481, 4718942, 4718942, 4718942, 2417835, 4718942, 4718942, 4718942, 2309272, 4850253, 4185324, 3958371, 3958371, 2847051, 2344692]⟩,
⟨67749,127552407125,24830526909,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 165431655, 165431655, 138143959, 87868555, 87868555, 87868555, 165431655, 87868555, 87868555, 87868555, 129133695, 85447751, 83418191, 101187519, 101187523, 135336236, 162665088],[2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2314123, 2314123, 2815276, 4530284, 4530284, 4530284, 2314123, 4530284, 4530284, 4530284, 3013150, 4666188, 4786902, 3910982, 3910982, 2876936, 2360197]⟩]
private theorem success : checkAll pk2_20_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_16_16_0 lg mn ≤ 115008156163387854 := by decide +kernel
theorem cert : Cert pk2_20_16_16_0 ![5000000000000,1490000000000,0,0] 115008156163387854 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_16_16_0 115008156163387854 ≤ 117483818235637666 := by decide +kernel
end pk2_20_16_16_0_v

namespace pk2_20_20_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309083972708,151570467698,2313766878,147339707],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1212147623],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8503939658,482049123,0],
![0,0,0,0],
![0,331221118940,67335561755,1677017651],
![4548032618454,0,0,0],
![39362061586350,0,0,0],
![0,1068172871313,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741231963008,118010609730,24692160184,435669624]
  | some i => match i.val with
    | 1 => ![448875075582,120180156006,19517331225,401976920]
    | 3 => ![414177910286,120180180474,19517331225,437366520]
    | 4 => ![414177910286,120180180474,19517331225,437366520]
    | 5 => ![1414063684848,110035539951,20011455883,543871206]
    | 7 => ![1541862389670,112729650366,20639716938,495970425]
    | 9 => ![1387899990858,109523907366,22462049057,554215068]
    | 10 => ![1541110221408,112713796908,20629647067,496396125]
    | 12 => ![1327238383878,108656172821,22005231451,582450696]
    | 13 => ![1561969560588,113153564028,20908874463,488433510]
    | 15 => ![2903062109700,110872793896,19858690384,528987825]
    | 16 => ![3924188213664,142783882428,45841338484,361332198]
    | 17 => ![1949368853118,111364310838,19772799858,532619325]
    | 18 => ![2707606831938,118945588740,23769990723,425535228]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120179376003,19516252806,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 134759789, 134759789, 112531370, 68306938, 68306938, 68306938, 134759789, 68306938, 68306938, 68306938, 137735401, 68306938, 55867881, 99609600, 99609600, 137460021, 165603660],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 2889596, 2889596, 3495909, 5887680, 5887680, 5887680, 2889596, 5887680, 5887680, 5887680, 2824248, 5887680, 7239993, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,120179400471,19516252806,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134759789, 134759789, 112531370, 67260140, 67260140, 67260140, 134759789, 67260140, 67260140, 67260140, 137735401, 67260140, 55011711, 99609600, 99609600, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 2889596, 2889596, 3495909, 5982700, 5982700, 5982700, 2889596, 5982700, 5982700, 5982700, 2824248, 5982700, 7354812, 3977689, 3977689, 2832564, 2311258]⟩,
⟨67524,120179400471,19516252806,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134759789, 134759789, 112531370, 67260140, 67260140, 67260140, 134759789, 67260140, 67260140, 67260140, 137735401, 67260140, 55011711, 99609600, 99609600, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 2889596, 2889596, 3495909, 5982700, 5982700, 5982700, 2889596, 5982700, 5982700, 5982700, 2824248, 5982700, 7354812, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,110034759948,20010433929,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 137809941, 137809941, 115078404, 73197342, 73197342, 73197342, 137809941, 73197342, 73197342, 73197342, 140785553, 69960854, 67195071, 100158627, 100158627, 138826595, 166152687],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 2822611, 2822611, 3407345, 5481033, 5481033, 5481033, 2822611, 5481033, 5481033, 5481033, 2757264, 5738685, 5988606, 3954479, 3954479, 2800285, 2302115]⟩,
⟨53724,112728870363,20638690806,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 141688096, 129133695, 118316863, 75257214, 75257214, 75257214, 141688096, 75257214, 75257214, 75257214, 144663707, 71888035, 70348574, 100856695, 100856695, 139207050, 166850755],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2737443, 3013150, 3316025, 5322219, 5322219, 5322219, 2737443, 5322219, 5322219, 5322219, 2672096, 5585265, 5707819, 3924968, 3924968, 2791930, 2290490]⟩,
⟨51492,109523127363,22461030073,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 152937059, 152937059, 127710327, 81232073, 81232073, 81232073, 152937059, 81232073, 81232073, 81232073, 155912671, 77478011, 66549468, 101630346, 101630346, 138748706, 166555960],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2522205, 2522205, 3053005, 4916927, 4916927, 4916927, 2522205, 4916927, 4916927, 4916927, 2472650, 5168591, 6047209, 3892262, 3892262, 2801995, 2295399]⟩,
⟨54930,112713016905,20628623649,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 141625936, 141625936, 118264956, 75224198, 75224198, 75224198, 141625936, 75224198, 75224198, 75224198, 144601547, 71857146, 70330012, 100845506, 100845506, 139204811, 166839566],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 2738808, 2738808, 3317478, 5324503, 5324503, 5324503, 2738808, 5324503, 5324503, 5324503, 2673461, 5587724, 5709297, 3925441, 3925441, 2791979, 2290676]⟩,
⟨51440,108655392818,22004205119,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 150117197, 150117197, 125355598, 79536659, 79536659, 79536659, 150117197, 79536659, 79536659, 79536659, 153092809, 76076730, 65052611, 99609600, 99609600, 138568116, 166432413],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2569166, 2569166, 3118938, 5026179, 5026179, 5026179, 2569166, 5026179, 5026179, 5026179, 2519611, 5265527, 6189120, 3977689, 3977689, 2805961, 2297457]⟩,
⟨59598,113152784025,20907812475,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 143349562, 143349562, 119704273, 76139698, 76139698, 76139698, 143349562, 76139698, 76139698, 76139698, 146325173, 72713671, 70844726, 101155759, 101155759, 139266909, 166910480],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2700956, 2700956, 3277177, 5261171, 5261171, 5261171, 2700956, 5261171, 5261171, 5261171, 2635608, 5519537, 5668321, 3912325, 3912325, 2790615, 2289495]⟩,
⟨49350,110872013893,19857680360,0,0,0,0,[120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 136866943, 136866943, 114290952, 72696471, 72696471, 72696471, 136866943, 72696471, 72696471, 72696471, 139842555, 69492248, 103936881, 99988888, 99988888, 143259325, 165982948],[3265352, 3265352, 3265352, 3265352, 3265352, 3265352, 3265352, 3265352, 2843321, 2843321, 3434726, 5520906, 5520906, 5520906, 2843321, 5520906, 5520906, 5520906, 2777973, 5780087, 3794753, 3961654, 3961654, 2702938, 2304942]⟩,
⟨29424,142783102425,45840414254,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 157885481, 157885481, 157885481, 250671240, 157885481, 157885481, 157885481, 170456466, 149193622, 129133695, 128858497, 128858497, 146299205, 171721516],[1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 1838276, 2439795, 2439795, 2439795, 1445062, 2439795, 2439795, 2439795, 2230441, 2584547, 3013150, 3020856, 3020856, 2636179, 2215161]⟩,
⟨50208,111363530835,19771782512,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 136336756, 136336756, 113848218, 72414863, 72414863, 72414863, 136336756, 72414863, 72414863, 72414863, 139312367, 69228780, 80404006, 99893454, 99893454, 140420192, 165887514],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 2854964, 2854964, 3450120, 5543325, 5543325, 5543325, 2854964, 5543325, 5543325, 5543325, 2789617, 5804002, 4966179, 3965689, 3965689, 2765288, 2306531]⟩,
⟨47855,118944808737,23768982918,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 161010773, 161010773, 134452295, 85520407, 85520407, 85520407, 161010773, 85520407, 85520407, 85520407, 163986385, 81490102, 99113921, 104334777, 104334777, 142677457, 169243754],[2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2387747, 2387747, 2896349, 4661867, 4661867, 4661867, 2387747, 4661867, 4661867, 4661867, 2338192, 4901580, 3998643, 3780918, 3780918, 2715716, 2250637]⟩,
⟨67749,118009829727,24691032613,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 166703176, 166703176, 139205745, 88543912, 88543912, 88543912, 146945235, 88543912, 88543912, 88543912, 169678788, 84318842, 75268121, 105359410, 105359410, 139800571, 167275577],[2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2292947, 2292947, 2791958, 4496171, 4496171, 4496171, 2621991, 4496171, 4496171, 4496171, 2243392, 4733333, 5321464, 3745290, 3745290, 2778895, 2283415]⟩]
private theorem success : checkAll pk2_20_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_0_0 lg mn ≤ 111748566671211873 := by decide +kernel
theorem cert : Cert pk2_20_20_0_0 ![5000000000000,1490000000000,0,0] 111748566671211873 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_0_0 111748566671211873 ≤ 114224228743461685 := by decide +kernel
end pk2_20_20_0_0_v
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

namespace pk2_20_20_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309083972708,152699483523,2091132634,153573525],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1205913805],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7374923833,704683367,0],
![0,0,0,0],
![0,283718734237,63418347521,1842617075],
![3217770339512,0,0,0],
![38993232636952,0,0,0],
![0,1141817831618,58541743086,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741231963008,118010609730,24692160192,435669624]
  | some i => match i.val with
    | 1 => ![448875075582,119051140181,19772800180,401976920]
    | 3 => ![414177910286,119051164649,19772800180,437366520]
    | 4 => ![414177910286,119051164649,19772800180,437366520]
    | 5 => ![1414063684848,110035513144,20011455987,543871206]
    | 7 => ![1541862389670,112729650366,20639717080,495970101]
    | 9 => ![1387899990858,109523910325,22462049057,554215068]
    | 10 => ![1541110221408,112713796908,20629647067,496395801]
    | 12 => ![1327238383878,108655739181,22005231451,582450696]
    | 13 => ![1561969560588,113153564028,20908874680,488433510]
    | 15 => ![2215364903840,110872767089,19858690392,528988401]
    | 16 => ![3924188213664,142783888467,46063972780,361332198]
    | 17 => ![2845351001598,111364310838,19772800180,532619001]
    | 18 => ![1949368853118,118945588740,23769990880,425535228]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119050360178,19771721761,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 134962470, 134962470, 112700619, 68306938, 68306938, 68306938, 134962470, 68306938, 68306938, 68306938, 139312367, 68306938, 55867881, 95541006, 95541011, 132401847, 160586905],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 2885145, 2885145, 3490024, 5887680, 5887680, 5887680, 2885145, 5887680, 5887680, 5887680, 2789617, 5887680, 7239993, 4149688, 4149688, 2941379, 2394806]⟩,
⟨67524,119050384646,19771721761,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134962470, 134962470, 112700619, 67260140, 67260140, 67260140, 134962470, 67260140, 67260140, 67260140, 139312367, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 2885145, 2885145, 3490024, 5982700, 5982700, 5982700, 2885145, 5982700, 5982700, 5982700, 2789617, 5982700, 7354812, 4149688, 4149688, 2943647, 2394806]⟩,
⟨67524,119050384646,19771721761,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134962470, 134962470, 112700619, 67260140, 67260140, 67260140, 134962470, 67260140, 67260140, 67260140, 139312367, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 2885145, 2885145, 3490024, 5982700, 5982700, 5982700, 2885145, 5982700, 5982700, 5982700, 2789617, 5982700, 7354812, 4149688, 4149688, 2943647, 2394806]⟩,
⟨52162,110034733141,20010434033,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 136435656, 136435656, 113930805, 72467394, 72467394, 72467394, 136435656, 72467394, 72467394, 72467394, 140785553, 69960854, 67195071, 95806179, 95806184, 133768421, 160852078],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 2852792, 2852792, 3447249, 5539143, 5539143, 5539143, 2852792, 5539143, 5539143, 5539143, 2757264, 5738685, 5988606, 4138478, 4138478, 2911367, 2390390]⟩,
⟨53724,112728870363,20638690948,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 140313810, 140313810, 117169264, 74527266, 74527266, 74527266, 140313810, 74527266, 74527266, 74527266, 144663707, 71888035, 70348574, 96504247, 96504252, 134148876, 161550146],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2767624, 2767624, 3348158, 5375159, 5375159, 5375159, 2767624, 5375159, 5375159, 5375159, 2672096, 5585265, 5707819, 4108967, 4108967, 2903012, 2378765]⟩,
⟨51492,109523130322,22461030073,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 151562773, 151562773, 126562728, 80502125, 80502125, 80502125, 151562773, 80502125, 80502125, 80502125, 155912671, 77478011, 66549468, 96510198, 98529065, 133690532, 161539205],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2545092, 2545092, 3085138, 4960343, 4960343, 4960343, 2545092, 4960343, 4960343, 4960343, 2472650, 5168591, 6047209, 4108716, 4023368, 2913078, 2378947]⟩,
⟨54930,112713016905,20628623649,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 140251650, 140251650, 117117357, 74494250, 74494250, 74494250, 140251650, 74494250, 74494250, 74494250, 144601547, 71857146, 70330012, 96493058, 96493063, 134146637, 161538957],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 2768989, 2768989, 3349611, 5377788, 5377788, 5377788, 2768989, 5377788, 5377788, 5377788, 2673461, 5587724, 5709297, 4109440, 4109440, 2903061, 2378951]⟩,
⟨51440,108654959178,22004205119,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 148742912, 148742912, 124207998, 79004362, 79004362, 79004362, 148742912, 79004362, 79004362, 79004362, 153092809, 76076730, 65052611, 95541006, 98021490, 133509942, 161415658],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2592053, 2592053, 3151071, 5063002, 5063002, 5063002, 2592053, 5063002, 5063002, 5063002, 2519611, 5265527, 6189120, 4149688, 4044826, 2917044, 2381004]⟩,
⟨59598,113152784025,20907812692,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 141975276, 141975276, 118556674, 75409749, 75409749, 75409749, 141975276, 75409749, 75409749, 75409749, 146325173, 72713671, 70844726, 96803311, 96803316, 134208735, 161849210],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2731137, 2731137, 3309310, 5311667, 5311667, 5311667, 2731137, 5311667, 5311667, 5311667, 2635608, 5519537, 5668321, 4096324, 4096324, 2901698, 2373784]⟩,
⟨49350,110871987086,19857680368,0,0,0,0,[120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 135492658, 135492658, 113143353, 71966523, 71966523, 71966523, 135492658, 71966523, 71966523, 71966523, 139842555, 69492248, 86967597, 95636440, 95636444, 136153885, 160682339],[3265352, 3265352, 3265352, 3265352, 3265352, 3265352, 3265352, 3265352, 2873501, 2873501, 3474630, 5579016, 5579016, 5579016, 2873501, 5579016, 5579016, 5579016, 2777973, 5780087, 4575791, 4145654, 4145654, 2858980, 2393217]⟩,
⟨29424,142783108464,46063048550,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 146945235, 157885481, 157885481, 157885481, 202924353, 157885481, 157885481, 157885481, 202924353, 149876549, 129133695, 122038020, 124753425, 141241031, 166704761],[1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2621991, 2439795, 2439795, 2439795, 1838276, 2439795, 2439795, 2439795, 1838276, 2573174, 3013150, 3211831, 3135799, 2747261, 2292921]⟩,
⟨50208,111363530835,19771782834,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 134962470, 134962470, 112700619, 71684915, 71684915, 71684915, 134962470, 71684915, 71684915, 71684915, 139312367, 69228780, 102512829, 95541006, 95541011, 138029346, 160586905],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 2885145, 2885145, 3490024, 5601435, 5601435, 5601435, 2885145, 5601435, 5601435, 5601435, 2789617, 5804002, 3854955, 4149688, 4149688, 2817793, 2394806]⟩,
⟨47855,118944808737,23768983075,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 159636488, 159636488, 133304696, 84790458, 84790458, 84790458, 159636488, 84790458, 84790458, 84790458, 163986385, 81490102, 80404006, 99982329, 99982334, 135362018, 162682726],[2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2410634, 2410634, 2921551, 4705283, 4705283, 4705283, 2410634, 4705283, 4705283, 4705283, 2338192, 4901580, 4966179, 3961932, 3961931, 2876370, 2359903]⟩,
⟨67749,118009829727,24691032621,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 129133695, 165328890, 138058145, 87813964, 87813964, 87813964, 165328890, 87813964, 87813964, 87813964, 169678788, 84318842, 75268121, 101006962, 101006966, 134742397, 162258822],[2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 3013150, 2315834, 2817161, 4533041, 4533041, 4533041, 2315834, 4533041, 4533041, 4533041, 2243392, 4733333, 5321464, 3918615, 3918615, 2889978, 2366963]⟩]
private theorem success : checkAll pk2_20_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_16_0 lg mn ≤ 109803884592320170 := by decide +kernel
theorem cert : Cert pk2_20_20_16_0 ![5000000000000,1490000000000,0,0] 109803884592320170 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_16_0 109803884592320170 ≤ 112279546664569982 := by decide +kernel
end pk2_20_20_16_0_v

namespace pk2_20_20_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439973510444,172068495261,4866418816,75675420],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2917338215],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,330309503855,66968208939,0],
![4695440404596,0,0,0],
![39362061586350,0,0,0],
![0,1071103976763,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253134326720,106648461434,26906909885,473265450]
  | some i => match i.val with
    | 1 => ![448875070560,127707484786,17814081185,401976795]
    | 3 => ![414177923490,117945593758,20022957936,437366520]
    | 4 => ![414177923490,127707484786,17814081185,437366520]
    | 5 => ![1000409411010,98074617521,17933654285,600726564]
    | 7 => ![1080879674700,100361252442,18627934985,552504571]
    | 9 => ![982779510570,97573301350,18639871908,611291394]
    | 10 => ![1081006476600,100364851066,18630121085,552428371]
    | 12 => ![948615112200,97573301350,18042786485,635436036]
    | 13 => ![1112524087000,101463003874,20130705485,537029946]
    | 15 => ![1818479277238,98729582066,17814081185,586910671]
    | 16 => ![3912524387220,137816860676,44385767028,361332198]
    | 17 => ![2397759740460,99041368858,17827551760,586340971]
    | 18 => ![1897896263000,111932185584,25847734395,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127706704783,17813002766,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 140003027, 140003027, 116909744, 63859711, 63859711, 63859711, 140003027, 63859711, 63859711, 63859711, 140003027, 63859711, 52230518, 99609600, 99609600, 137460021, 165603660],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 2774449, 2774449, 3355424, 6311592, 6311592, 6311592, 2774449, 6311592, 6311592, 6311592, 2774449, 6311592, 7757443, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,117944813755,20021879517,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153638069, 153638069, 128295707, 62812913, 62812913, 62812913, 153638069, 62812913, 62812913, 62812913, 153638069, 62812913, 51374348, 99609600, 102063907, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2510530, 2510530, 3036614, 6419064, 6419064, 6419064, 2510530, 6419064, 6419064, 6419064, 2510530, 6419064, 7892350, 3977689, 3873933, 2832564, 2311258]⟩,
⟨67524,127706704783,17813002766,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 140003027, 140003027, 116909744, 62812913, 62812913, 62812913, 140003027, 62812913, 62812913, 62812913, 140003027, 62812913, 51374348, 99609600, 99609600, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2774449, 2774449, 3355424, 6419064, 6419064, 6419064, 2774449, 6419064, 6419064, 6419064, 2774449, 6419064, 7892350, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,98073837518,17932632331,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140741131, 140741131, 117526099, 73625259, 73625259, 73625259, 140741131, 73625259, 73625259, 73625259, 140741131, 69938771, 60217708, 99742459, 99742459, 138423639, 165736519],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 2758240, 2758240, 3338166, 5446967, 5446967, 5446967, 2758240, 5446967, 5446967, 5446967, 2758240, 5740443, 6704978, 3972072, 3972072, 2809134, 2309046]⟩,
⟨53724,100360472439,18626908853,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 145026814, 145026814, 121104865, 76053011, 76053011, 76053011, 145026814, 76053011, 76053011, 76053011, 145026814, 72068466, 62203353, 100513882, 100513882, 138663198, 166497461],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 2664122, 2664122, 3237960, 5267168, 5267168, 5267168, 2664122, 5267168, 5267168, 5267168, 2664122, 5570901, 6481646, 3939460, 3939460, 2803873, 2296373]⟩,
⟨51492,97572521347,18638852924,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 145100501, 145100501, 121166397, 73093374, 73093374, 73093374, 145100501, 73093374, 73093374, 73093374, 145100501, 72105083, 59782682, 99609600, 99609600, 138371155, 166297664],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 2662503, 2662503, 3236237, 5489309, 5489309, 5489309, 2662503, 5489309, 5489309, 5489309, 2662503, 5567986, 6755135, 3977689, 3977689, 2810287, 2299701]⟩,
⟨54930,100364071063,18629097667,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 145040310, 145040310, 121116135, 76056838, 76056838, 76056838, 145040310, 76056838, 76056838, 76056838, 145040310, 72075173, 62206483, 100516311, 100516311, 138663575, 166497719],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 2663825, 2663825, 3237644, 5266903, 5266903, 5266903, 2663825, 5266903, 5266903, 5266903, 2663825, 5570367, 6481325, 3939358, 3939358, 2803865, 2296369]⟩,
⟨51440,97572521347,18041760153,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 141414787, 141414787, 118088636, 72062649, 72062649, 72062649, 141414787, 72062649, 72062649, 72062649, 141414787, 70273532, 58939657, 99609600, 99609600, 138269448, 165857777],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 2743445, 2743445, 3322415, 5571364, 5571364, 5571364, 2743445, 5571364, 5571364, 5571364, 2743445, 5713793, 6852331, 3977689, 3977689, 2812520, 2307026]⟩,
⟨59598,101462223871,20129643497,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 154303175, 154303175, 128851104, 77007709, 77007709, 77007709, 154303175, 77007709, 77007709, 77007709, 154303175, 76678191, 62984196, 102183627, 102183627, 138757403, 166561910],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2499454, 2499454, 3021063, 5201125, 5201125, 5201125, 2499454, 5201125, 5201125, 5201125, 2499454, 5223920, 6401479, 3868872, 3868872, 2801804, 2295300]⟩,
⟨49350,98728802063,17813071161,0,0,0,0,[108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 140003027, 140003027, 116909744, 74362185, 74362185, 74362185, 140003027, 74362185, 74362185, 74362185, 140003027, 69571983, 80404006, 99609600, 99609600, 140859023, 165603660],[3622897, 3622897, 3622897, 3622897, 3622897, 3622897, 3622897, 3622897, 2774449, 2774449, 3355424, 5388301, 5388301, 5388301, 2774449, 5388301, 5388301, 5388301, 2774449, 5772849, 4966179, 3977689, 3977689, 2755651, 2311258]⟩,
⟨29424,137816080673,44384842798,0,0,0,0,[202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 161482466, 161482466, 161482466, 170456466, 161482466, 161482466, 161482466, 202924353, 151080222, 132075651, 129133695, 129133695, 147092970, 172264558],[1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 1838276, 1838276, 2230441, 1838276, 2379892, 2379892, 2379892, 2230441, 2379892, 2379892, 2379892, 1838276, 2553128, 2948542, 3013150, 3013150, 2619531, 2208602]⟩,
⟨50208,99040588855,17826534414,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 140086178, 140086178, 116979180, 74406351, 74406351, 74406351, 140086178, 74406351, 74406351, 74406351, 140086178, 69613304, 94698049, 99624567, 99624567, 142583534, 165618627],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 2772623, 2772623, 3353480, 5384785, 5384785, 5384785, 2772623, 5384785, 5384785, 5384785, 2772623, 5769098, 4185324, 3977056, 3977056, 2717779, 2311009]⟩,
⟨47855,111931405581,25846726590,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 170456466, 189593478, 158320327, 100702032, 100702032, 100702032, 189593478, 100702032, 100702032, 100702032, 146945235, 94215091, 82363656, 108535881, 108535881, 141095446, 168161446],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2230441, 1999294, 2432553, 3931506, 3931506, 3931506, 1999294, 3931506, 3931506, 3931506, 2621991, 4209718, 4849623, 3634839, 3634839, 2750458, 2268662]⟩,
⟨67749,106647681431,26905782314,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 146945235, 196131597, 163779993, 81249858, 81249858, 81249858, 196131597, 81249858, 81249858, 81249858, 196131597, 81249858, 66453827, 108591243, 109712743, 139175998, 166848285],[2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2621991, 1920323, 2341629, 4915869, 4915869, 4915869, 1920323, 4915869, 4915869, 4915869, 1920323, 4915869, 6055890, 3632914, 3593917, 2792611, 2290531]⟩]
private theorem success : checkAll pk2_20_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_4_0 lg mn ≤ 107070731694393752 := by decide +kernel
theorem cert : Cert pk2_20_20_4_0 ![5000000000000,1490000000000,0,0] 107070731694393752 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_4_0 107070731694393752 ≤ 109546393766643564 := by decide +kernel
end pk2_20_20_4_0_v

namespace pk2_20_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309083972708,152936506789,1871714145,159717302],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1210728285],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7048532539,770888134,0],
![0,0,0,0],
![0,384280385985,71627170906,1501360825],
![6284412674982,0,0,0],
![39101504130282,0,0,0],
![0,994462627830,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741231963008,118010609730,24692159947,435669624]
  | some i => match i.val with
    | 1 => ![448875075582,118814116914,19826432433,401976920]
    | 3 => ![414177910286,118814141383,19826432433,437366520]
    | 4 => ![414177910286,118814141383,19826432433,437366520]
    | 5 => ![1414063684848,110035766342,20184135065,543871206]
    | 7 => ![1541862389670,112729650366,20639716913,495969991]
    | 9 => ![1387899990858,109523873623,22462048973,554215068]
    | 10 => ![1541110221408,112713796908,20629647247,496319994]
    | 12 => ![1327238383878,108655803312,22005231393,582450696]
    | 13 => ![1561969560588,113153564028,20908874459,488433510]
    | 15 => ![2903062109700,111364485642,19941620647,520244063]
    | 16 => ![4593734214878,145713037771,52444359601,361332198]
    | 17 => ![2839347292128,111364485642,19941620647,520244063]
    | 18 => ![2528649343128,118945588740,23769990639,425535228]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,118813336911,19825354014,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 133939100, 133939100, 111846053, 68306938, 68306938, 68306938, 133939100, 68306938, 68306938, 68306938, 138697669, 68306938, 55867881, 104551248, 104551248, 141853527, 169960505],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 2907619, 2907619, 3519739, 5887680, 5887680, 5887680, 2907619, 5887680, 5887680, 5887680, 2803116, 5887680, 7239993, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,118813361380,19825354014,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 133939100, 133939100, 111846053, 67260140, 67260140, 67260140, 133939100, 67260140, 67260140, 67260140, 138697669, 67260140, 55011711, 104551248, 104551248, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 2907619, 2907619, 3519739, 5982700, 5982700, 5982700, 2907619, 5982700, 5982700, 5982700, 2803116, 5982700, 7354812, 3773391, 3773391, 2736079, 2238701]⟩,
⟨67524,118813361380,19825354014,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 133939100, 133939100, 111846053, 67260140, 67260140, 67260140, 133939100, 67260140, 67260140, 67260140, 138697669, 67260140, 55011711, 104551248, 104551248, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 2907619, 2907619, 3519739, 5982700, 5982700, 5982700, 2907619, 5982700, 5982700, 5982700, 2803116, 5982700, 7354812, 3773391, 3773391, 2736079, 2238701]⟩,
⟨52162,110034986339,20183113111,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 136147141, 136147141, 113689881, 72314150, 72314150, 72314150, 136147141, 72314150, 72314150, 72314150, 140905710, 70020564, 67195071, 104948695, 104948695, 143220101, 170357952],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 2859128, 2859128, 3455626, 5551342, 5551342, 5551342, 2859128, 5551342, 5551342, 5551342, 2754625, 5733931, 5988606, 3759571, 3759571, 2703799, 2232082]⟩,
⟨53724,112728870363,20638690781,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 138959375, 138959375, 116038241, 73807861, 73807861, 73807861, 138959375, 73807861, 73807861, 73807861, 143717944, 71418054, 70348574, 105454897, 105454897, 143600556, 170864154],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2797369, 2797369, 3379827, 5432430, 5432430, 5432430, 2797369, 5432430, 5432430, 5432430, 2692866, 5622679, 5707819, 3741969, 3741969, 2695444, 2225517]⟩,
⟨51492,109523093620,22461029989,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 150208338, 150208338, 125431705, 79782720, 79782720, 79782720, 150208338, 79782720, 79782720, 79782720, 154966907, 77008030, 66549468, 106380915, 106380915, 143142212, 170912805],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2567648, 2567648, 3116807, 5009157, 5009157, 5009157, 2567648, 5009157, 5009157, 5009157, 2488400, 5201102, 6047209, 3709770, 3709770, 2705509, 2224929]⟩,
⟨54930,112713016905,20628623829,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 138897215, 138897215, 115986334, 73774845, 73774845, 73774845, 138897215, 73774845, 73774845, 73774845, 143655784, 71387165, 70330012, 105443709, 105443709, 143598317, 170852966],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 2798734, 2798734, 3381280, 5435058, 5435058, 5435058, 2798734, 5435058, 5435058, 5435058, 2694231, 5625138, 5709297, 3742358, 3742358, 2695493, 2225652]⟩,
⟨51440,108655023309,22004205061,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 147388477, 147388477, 123076975, 78284957, 78284957, 78284957, 147388477, 78284957, 78284957, 78284957, 152147045, 75606749, 65052611, 104551248, 104551248, 142961622, 170789258],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2614610, 2614610, 3182740, 5112768, 5112768, 5112768, 2614610, 5112768, 5112768, 5112768, 2535362, 5298039, 6189120, 3773391, 3773391, 2709475, 2226421]⟩,
⟨59598,113152784025,20907812471,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 140620841, 140620841, 117425651, 74690344, 74690344, 74690344, 140620841, 74690344, 74690344, 74690344, 145379410, 72243691, 70844726, 105753961, 105753961, 143660415, 171163218],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2760881, 2760881, 3340979, 5362177, 5362177, 5362177, 2760881, 5362177, 5362177, 5362177, 2656378, 5556951, 5668321, 3731571, 3731571, 2694129, 2221904]⟩,
⟨49350,111363705639,19940610623,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 134650138, 134650138, 112439806, 71519020, 71519020, 71519020, 134650138, 71519020, 71519020, 71519020, 139408707, 69276654, 103936881, 104679235, 104679235, 147652831, 170088492],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 2892004, 2892004, 3499093, 5614641, 5614641, 5614641, 2892004, 5614641, 5614641, 5614641, 2787501, 5799657, 3794753, 3768940, 3768940, 2610207, 2236569]⟩,
⟨29424,145712257768,52443435371,0,0,0,0,[208849720, 170456466, 202924353, 170456466, 202924353, 208849720, 170456466, 202924353, 250671240, 170456466, 250671240, 178085378, 178085378, 178085378, 202924353, 178085378, 146945235, 178085378, 202924353, 168978308, 145655084, 140793389, 140793389, 152685941, 177441999],[1789478, 2230441, 1838276, 2230441, 1838276, 1789478, 2230441, 1838276, 1445062, 2230441, 1445062, 2138295, 2138295, 2138295, 1838276, 2138295, 2621991, 2138295, 1838276, 2255058, 2650324, 2757092, 2757092, 2526387, 2146066]⟩,
⟨50208,111363705639,19940603301,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 134650138, 134650138, 112439806, 71519020, 71519020, 71519020, 134650138, 71519020, 71519020, 71519020, 139408707, 69276654, 102364685, 104679235, 104679235, 147463153, 170088492],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 2892004, 2892004, 3499093, 5614641, 5614641, 5614641, 2892004, 5614641, 5614641, 5614641, 2787501, 5799657, 3861218, 3768940, 3768940, 2613366, 2236569]⟩,
⟨47855,118944808737,23768982834,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 158282052, 158282052, 132173672, 84071053, 84071053, 84071053, 158282052, 84071053, 84071053, 84071053, 163040621, 81020121, 94698049, 108932979, 108932979, 146538209, 173236123],[2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2433191, 2433191, 2946390, 4748071, 4748071, 4748071, 2433191, 4748071, 4748071, 4748071, 2353943, 4929534, 4185324, 3621031, 3621031, 2630930, 2196867]⟩,
⟨67749,118009829727,24691032376,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 163974455, 163974455, 136927122, 87094559, 87094559, 87094559, 163974455, 87094559, 87094559, 87094559, 168733024, 83848861, 75268121, 109957612, 109957612, 144194077, 171632422],[2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2338391, 2338391, 2841999, 4569379, 4569379, 4569379, 2338391, 4569379, 4569379, 4569379, 2259143, 4761287, 5321464, 3585403, 3585403, 2682409, 2216237]⟩]
private theorem success : checkAll pk2_20_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_0_0 lg mn ≤ 113468388141046865 := by decide +kernel
theorem cert : Cert pk2_20_4_0_0 ![5000000000000,1490000000000,0,0] 113468388141046865 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_0_0 113468388141046865 ≤ 115944050213296677 := by decide +kernel
end pk2_20_4_0_0_v

namespace pk2_20_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439973510444,172066068072,5032030752,71038241],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2738388908],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,384039747835,71417614393,0],
![6431820461124,0,0,0],
![39101504130282,0,0,0],
![0,995874865812,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253134341192,106648461434,26906909687,473265450]
  | some i => match i.val with
    | 1 => ![448875070560,128447824796,17646560412,401976795]
    | 3 => ![414177923490,118630941010,19867880987,437366520]
    | 4 => ![414177923490,128447824796,17646560412,437366520]
    | 5 => ![1000409411010,98074588166,17768570698,600726564]
    | 7 => ![1080879674700,100361252442,18627934787,552504557]
    | 9 => ![982779510570,97573249946,18639872016,611291394]
    | 10 => ![1081006476600,100364851066,18630121030,552428957]
    | 12 => ![948615112200,96815389199,18042786287,635436036]
    | 13 => ![1112524087000,101463003874,20130705287,537029946]
    | 15 => ![2084475366104,98743351251,17646560448,586628957]
    | 16 => ![4209976544738,137816860676,46957224887,361668168]
    | 17 => ![1818479277238,99041368858,17827551736,580335257]
    | 18 => ![2084475366104,111932185584,25847734298,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,128447044793,17645481993,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 139991244, 139991244, 116899905, 63859711, 63859711, 63859711, 139991244, 63859711, 63859711, 63859711, 139991244, 63859711, 52230518, 104551248, 104551248, 141853527, 169960505],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 2774708, 2774708, 3355700, 6311592, 6311592, 6311592, 2774708, 6311592, 6311592, 6311592, 2774708, 6311592, 7757443, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,118630161007,19866802568,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153703097, 153703097, 128350009, 62812913, 62812913, 62812913, 153703097, 62812913, 62812913, 62812913, 153703097, 62812913, 51374348, 104551248, 107019382, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2509448, 2509448, 3035094, 6419064, 6419064, 6419064, 2509448, 6419064, 6419064, 6419064, 2509448, 6419064, 7892350, 3773391, 3687570, 2736079, 2238701]⟩,
⟨67524,128447044793,17645481993,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139991244, 139991244, 116899905, 62812913, 62812913, 62812913, 139991244, 62812913, 62812913, 62812913, 139991244, 62812913, 51374348, 104551248, 104551248, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2774708, 2774708, 3355700, 6419064, 6419064, 6419064, 2774708, 6419064, 6419064, 6419064, 2774708, 6419064, 7892350, 3773391, 3773391, 2736079, 2238701]⟩,
⟨52162,98073808163,17767548744,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140744394, 140744394, 117528824, 73625259, 73625259, 73625259, 140744394, 73625259, 73625259, 73625259, 140744394, 69940392, 60217708, 104686815, 104686815, 142817145, 170096072],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 2758168, 2758168, 3338090, 5446967, 5446967, 5446967, 2758168, 5446967, 5446967, 5446967, 2758168, 5740314, 6704978, 3768677, 3768677, 2712648, 2236443]⟩,
⟨53724,100360472439,18626908655,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 146049110, 146049110, 121958535, 76053011, 76053011, 76053011, 146049110, 76053011, 76053011, 76053011, 146049110, 72576478, 62203353, 105641664, 105641664, 143056704, 170854306],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 2641671, 2641671, 3214057, 5267168, 5267168, 5267168, 2641671, 5267168, 5267168, 5267168, 2641671, 5530459, 6481646, 3735475, 3735475, 2707387, 2225636]⟩,
⟨51492,97572469943,18638853032,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 146122797, 146122797, 122020067, 73093374, 73093374, 73093374, 146122797, 73093374, 73093374, 73093374, 146122797, 72613096, 59782682, 104551248, 105654927, 142764661, 170654509],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 2640053, 2640053, 3212334, 5489309, 5489309, 5489309, 2640053, 5489309, 5489309, 5489309, 2640053, 5527544, 6755135, 3773391, 3735014, 2713801, 2228049]⟩,
⟨54930,100364071063,18629097612,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 146062606, 146062606, 121969805, 76056838, 76056838, 76056838, 146062606, 76056838, 76056838, 76056838, 146062606, 72583185, 62206483, 105644093, 105644093, 143057081, 170854564],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 2641375, 2641375, 3213741, 5266903, 5266903, 5266903, 2641375, 5266903, 5266903, 5266903, 2641375, 5529925, 6481325, 3735391, 3735391, 2707379, 2225633]⟩,
⟨51440,96814609196,18041759955,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 142437083, 142437083, 118942306, 72062649, 72062649, 72062649, 142437083, 72062649, 72062649, 72062649, 142437083, 70781544, 58939657, 104551248, 104551248, 142662954, 170400756],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 2720995, 2720995, 3298512, 5571364, 5571364, 5571364, 2720995, 5571364, 5571364, 5571364, 2720995, 5673351, 6852331, 3773391, 3773391, 2716034, 2231369]⟩,
⟨59598,101462223871,20129643299,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 155325471, 146945235, 129704774, 77007709, 77007709, 77007709, 155325471, 77007709, 77007709, 77007709, 155325471, 77007709, 62984196, 107311409, 107311409, 143150909, 170918755],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2482429, 2621991, 3000609, 5201125, 5201125, 5201125, 2482429, 5201125, 5201125, 5201125, 2482429, 5201125, 6401479, 3677416, 3677416, 2705318, 2224857]⟩,
⟨49350,98742571248,17645550424,0,0,0,0,[108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 139991244, 139991244, 116899905, 74355927, 74355927, 74355927, 139991244, 74355927, 74355927, 74355927, 139991244, 69566128, 86967597, 104551248, 104551248, 146044396, 169960505],[3621158, 3621158, 3621158, 3621158, 3621158, 3621158, 3621158, 3621158, 2774708, 2774708, 3355700, 5388799, 5388799, 5388799, 2774708, 5388799, 5388799, 5388799, 2774708, 5773380, 4575791, 3773391, 3773391, 2641775, 2238701]⟩,
⟨29424,137816080673,46956300657,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 159476141, 139415437, 137118653, 137118653, 152371987, 177227212],[2230441, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 1445062, 2230441, 2230441, 2230441, 1838276, 2413305, 2787353, 2837793, 2837793, 2531615, 2148660]⟩,
⟨50208,99040588855,17826534390,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 141108474, 141108474, 117832849, 74949341, 74949341, 74949341, 141108474, 74949341, 74949341, 74949341, 141108474, 70121316, 80404006, 104752349, 104752349, 145252529, 170161606],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 2750172, 2750172, 3329577, 5343517, 5343517, 5343517, 2750172, 5343517, 5343517, 5343517, 2750172, 5725911, 4966179, 3766398, 3766398, 2659165, 2235351]⟩,
⟨47855,111931405581,25846726493,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 190615774, 190615774, 159173997, 101245021, 101245021, 101245021, 170456466, 101245021, 101245021, 101245021, 170456466, 94723103, 86967597, 113663663, 113663663, 146044396, 172898289],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 1986946, 1986946, 2418336, 3908551, 3908551, 3908551, 2230441, 3908551, 3908551, 3908551, 2230441, 4184265, 4575791, 3456538, 3456538, 2641775, 2200947]⟩,
⟨67749,106647681431,26905782116,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 197153893, 197153893, 164633663, 81249858, 81249858, 81249858, 197153893, 81249858, 81249858, 81249858, 197153893, 81249858, 66453827, 112055804, 114840525, 143569504, 171205130],[2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 1907975, 1907975, 2327413, 4915869, 4915869, 4915869, 1907975, 4915869, 4915869, 4915869, 1907975, 4915869, 6055890, 3512446, 3415616, 2696126, 2221398]⟩]
private theorem success : checkAll pk2_20_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_4_0 lg mn ≤ 108803750828083904 := by decide +kernel
theorem cert : Cert pk2_20_4_4_0 ![5000000000000,1490000000000,0,0] 108803750828083904 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_4_0 108803750828083904 ≤ 111279412900333716 := by decide +kernel
end pk2_20_4_4_0_v

namespace pk2_21_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157100913348,145289783460,2023071104,151953323],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1001487864],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5577140036,1056057691,153400367],
![0,0,0,0],
![0,382659297591,71322066620,1551020088],
![6153599533178,0,0,0],
![39101504130282,0,0,0],
![0,997802438996,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067104695374,124095708210,23085011317,440578224]
  | some i => match i.val with
    | 1 => ![448875069630,119395372887,19695010141,401976846]
    | 3 => ![414177914414,119395372887,19695010214,437366520]
    | 4 => ![414177914414,119395372887,19695010214,437366520]
    | 5 => ![1829428111152,119847224912,20430687508,512613764]
    | 7 => ![2008419219042,122981401440,22429622427,454971114]
    | 9 => ![1804720995042,119829280363,26051233658,509549264]
    | 10 => ![2006541144042,122945750136,22408647882,455431842]
    | 12 => ![1703874014042,120107093983,25590891115,541083834]
    | 13 => ![2010515848512,123021217344,22453038517,454456926]
    | 15 => ![2680632260952,119729051317,20328747817,516157965]
    | 16 => ![3713545957512,147203097932,42795259027,361332198]
    | 17 => ![2189753548116,121406823404,21503509142,475309664]
    | 18 => ![2101351958892,122734101564,22284165217,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119394592884,19693931722,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 104551248, 104551248, 141853527, 169960505],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6834333, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,119394592884,19693931795,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 3773391, 3773391, 2736079, 2238701]⟩,
⟨67524,119394592884,19693931795,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 3773391, 3773391, 2736079, 2238701]⟩,
⟨52162,119846444909,20429665554,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138603357, 138603357, 115740948, 73618771, 73618771, 73618771, 138603357, 73618771, 73618771, 73618771, 145122232, 72115898, 73694145, 105368667, 105368667, 143614755, 170777924],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2805187, 2805187, 3388151, 5447483, 5447483, 5447483, 2805187, 5447483, 5447483, 5447483, 2662026, 5567125, 5441483, 3744968, 3744968, 2695132, 2226558]⟩,
⟨53724,122980621437,22428596295,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150942461, 150942461, 126044736, 80172656, 80172656, 80172656, 150942461, 80172656, 80172656, 80172656, 157461336, 78247600, 78110841, 107589706, 107589706, 144147609, 171600632],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2555422, 2555422, 3099642, 4982183, 4982183, 4982183, 2555422, 4982183, 4982183, 4982183, 2446859, 5115353, 5124813, 3667739, 3667739, 2683430, 2216621]⟩,
⟨51492,119828500360,26050214674,0,0,0,0,[124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 146945235, 173298087, 144712835, 89356837, 89356837, 89356837, 146945235, 89356837, 89356837, 89356837, 170456466, 89356837, 73084482, 105466588, 105466588, 143541202, 171185768],[3145359, 3145359, 3145359, 3145359, 3145359, 3145359, 3145359, 3145359, 2621991, 2196118, 2671017, 4455110, 4455110, 4455110, 2621991, 4455110, 4455110, 4455110, 2230441, 4455110, 5490017, 3741563, 3741563, 2696747, 2221632]⟩,
⟨54930,122944970133,22407624464,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150812989, 150812989, 125936620, 80103887, 80103887, 80103887, 150812989, 80103887, 80103887, 80103887, 157331864, 78183261, 78064498, 107566401, 107566401, 144142018, 171596807],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2557579, 2557579, 3102669, 4986940, 4986940, 4986940, 2557579, 4986940, 4986940, 4986940, 2449015, 5119803, 5128019, 3668549, 3668549, 2683553, 2216667]⟩,
⟨51440,120106313980,25589864783,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 170456466, 170456466, 142339935, 86314328, 86314328, 86314328, 170456466, 86314328, 86314328, 86314328, 176975341, 86314328, 70596030, 106052194, 106052194, 143240981, 170980377],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2230441, 2230441, 2723128, 4614646, 4614646, 4614646, 2230441, 4614646, 4614646, 4614646, 2151702, 4614646, 5688119, 3721200, 3721200, 2703340, 2224113]⟩,
⟨59598,123020437341,22451976529,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 151087003, 151087003, 126165436, 80249429, 80249429, 80249429, 151087003, 80249429, 80249429, 80249429, 157605878, 78319428, 78162579, 107615724, 107615724, 144153851, 171604902],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2553015, 2553015, 3096263, 4976872, 4976872, 4976872, 2553015, 4976872, 4976872, 4976872, 2444452, 5110384, 5121234, 3666834, 3666834, 2683293, 2216570]⟩,
⟨49350,119728271314,20327737793,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 137974099, 137974099, 115215485, 73284542, 73284542, 73284542, 137974099, 73284542, 73284542, 73284542, 144492974, 71803199, 94698049, 105255401, 105255401, 146148779, 170664658],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2819006, 2819006, 3402864, 5474091, 5474091, 5474091, 2819006, 5474091, 5474091, 5474091, 2675845, 5592018, 4185324, 3748906, 3748906, 2639482, 2227926]⟩,
⟨29424,147202317929,42794334797,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 250671240, 170456466, 170456466, 146945235, 146945235, 146945235, 250671240, 146945235, 146945235, 146945235, 202924353, 140718878, 120185727, 130218191, 130218191, 149223751, 175073395],[2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 1838276, 1838276, 1445062, 2230441, 2230441, 2621991, 2621991, 2621991, 1445062, 2621991, 2621991, 2621991, 1838276, 2758728, 3263696, 2989334, 2989334, 2584045, 2174675]⟩,
⟨50208,121406043401,21502491796,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 145225713, 145225713, 121270956, 77136219, 77136219, 77136219, 145225713, 77136219, 77136219, 77136219, 151744588, 75406762, 82585363, 106560691, 106560691, 144687439, 171969948],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2659754, 2659754, 3233309, 5192235, 5192235, 5192235, 2659754, 5192235, 5192235, 5192235, 2542064, 5311874, 4836437, 3703519, 3703519, 2671575, 2212160]⟩,
⟨47855,122733321561,22283157412,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 150044576, 150044576, 125294955, 79695746, 79695746, 79695746, 150044576, 79695746, 79695746, 79695746, 156563451, 77801412, 80404006, 107428087, 107428087, 144424269, 171789904],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2570376, 2570376, 3120636, 5015174, 5015174, 5015174, 2570376, 5015174, 5015174, 5015174, 2461812, 5146219, 4966179, 3673359, 3673359, 2677354, 2214335]⟩,
⟨60285,124094928207,23083922932,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 154988071, 154988071, 129423028, 82321471, 82321471, 82321471, 154988071, 82321471, 82321471, 82321471, 161506946, 80257995, 79558939, 108317916, 108317916, 144322315, 171720154],[2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2488048, 2488048, 3006796, 4852132, 4852132, 4852132, 2488048, 4852132, 4852132, 4852132, 2379484, 4976279, 5024638, 3642418, 3642418, 2679593, 2215177]⟩]
private theorem success : checkAll pk2_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_0_0_0 lg mn ≤ 115457215925693678 := by decide +kernel
theorem cert : Cert pk2_21_0_0_0 ![5000000000000,1490000000000,0,0] 115457215925693678 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_0_0_0 115457215925693678 ≤ 117849359550113508 := by decide +kernel
end pk2_21_0_0_0_v

namespace pk2_21_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157100913348,145261270547,2029522877,151772672],
![0,0,0,0],
![0,0,0,0],
![0,0,0,992340266],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5577140036,1056057691,153400367],
![0,0,0,0],
![0,329689398574,66874570028,1730373952],
![4417219476650,0,0,0],
![39362061586350,0,0,0],
![0,1072260274515,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067104695374,124095708210,23085011199,440578224]
  | some i => match i.val with
    | 1 => ![448875069630,119423491309,19688558441,401976846]
    | 3 => ![414177914414,119423491309,19688558441,437366520]
    | 4 => ![414177914414,119423491309,19688558441,437366520]
    | 5 => ![1829428111152,119847224912,20430687544,520663049]
    | 7 => ![2008419219042,122981401440,22429622644,454971114]
    | 9 => ![1804984718681,119862333721,26047377145,513169649]
    | 10 => ![2006541144042,122945750136,22408648144,455431842]
    | 12 => ![1703874014042,120107160145,25924650682,541083834]
    | 13 => ![2010515848512,123021217344,22453038148,454456926]
    | 15 => ![1820300092812,119729087695,20328747700,524973149]
    | 16 => ![4076171447042,151193346475,46125582279,361332198]
    | 17 => ![1925491988862,121406823404,21503509182,475310249]
    | 18 => ![2570874940042,122734101564,22284164951,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119422711306,19687480022,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 99609600, 99609600, 137460021, 165603660],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6834333, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,119422711306,19687480022,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 99609600, 99609600, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 3977689, 3977689, 2832564, 2311258]⟩,
⟨67524,119422711306,19687480022,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 99609600, 99609600, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,119846444909,20429665590,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138643183, 138643183, 115774204, 73639924, 73639924, 73639924, 138643183, 73639924, 73639924, 73639924, 145162058, 72135689, 73694145, 100434188, 100434188, 139221249, 166428248],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2804313, 2804313, 3387220, 5445799, 5445799, 5445799, 2804313, 5445799, 5445799, 5445799, 2661152, 5565549, 5441483, 3942829, 3942829, 2791618, 2297526]⟩,
⟨53724,122980621437,22428596512,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150982287, 150982287, 126077992, 80193809, 80193809, 80193809, 150982287, 80193809, 80193809, 80193809, 157501162, 78267391, 78110841, 102655227, 102655227, 139754103, 167243787],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2554759, 2554759, 3098711, 4980719, 4980719, 4980719, 2554759, 4980719, 4980719, 4980719, 2446195, 5113983, 5124813, 3848935, 3848935, 2779916, 2283944]⟩,
⟨51492,119861553718,26046358161,0,0,0,0,[124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 173314107, 146945235, 144726213, 89364798, 89364798, 89364798, 173314107, 89364798, 89364798, 89364798, 170456466, 89364798, 73090993, 100631142, 100631142, 139148481, 166829460],[3144849, 3144849, 3144849, 3144849, 3144849, 3144849, 3144849, 3144849, 2195925, 2621991, 2670723, 4454708, 4454708, 4454708, 2195925, 4454708, 4454708, 4454708, 2230441, 4454708, 5489499, 3934503, 3934503, 2793216, 2290844]⟩,
⟨54930,122944970133,22407624726,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150852815, 150852815, 125969876, 80125040, 80125040, 80125040, 146945235, 80125040, 80125040, 80125040, 157371690, 78203052, 78064498, 102631922, 102631922, 139748512, 167239962],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2556915, 2556915, 3101738, 4985477, 4985477, 4985477, 2621991, 4985477, 4985477, 4985477, 2448352, 5118434, 5128019, 3849920, 3849920, 2780039, 2284008]⟩,
⟨51440,120106380142,25923624350,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 170456466, 172556536, 144093602, 86314328, 86314328, 86314328, 172556536, 86314328, 86314328, 86314328, 179075411, 86314328, 70596030, 101200926, 101200926, 138847475, 166623532],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2230441, 2205075, 2684616, 4614646, 4614646, 4614646, 2205075, 4614646, 4614646, 4614646, 2126337, 4614646, 5688119, 3910416, 3910416, 2799826, 2294274]⟩,
⟨59598,123020437341,22451976160,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 151126829, 151126829, 126198692, 80270582, 80270582, 80270582, 151126829, 80270582, 80270582, 80270582, 157645704, 78339218, 78162579, 102681244, 102681244, 139760345, 167248057],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2552352, 2552352, 3095331, 4975409, 4975409, 4975409, 2552352, 4975409, 4975409, 4975409, 2443788, 5109015, 5121234, 3847835, 3847835, 2779779, 2283873]⟩,
⟨49350,119728307692,20327737676,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 138013925, 138013925, 115248741, 73305695, 73305695, 73305695, 138013925, 73305695, 73305695, 73305695, 144532800, 71822990, 73468906, 100320921, 100320921, 139194075, 166314981],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2818132, 2818132, 3401933, 5472407, 5472407, 5472407, 2818132, 5472407, 5472407, 5472407, 2674971, 5590443, 5459414, 3947618, 3947618, 2792214, 2299412]⟩,
⟨29424,151192566472,46124658049,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 250671240, 248222115, 157885481, 157885481, 157885481, 202924353, 157885481, 157885481, 157885481, 170456466, 150954384, 129133695, 128984071, 128984071, 145909776, 171455095],[2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 1445062, 1465232, 2439795, 2439795, 2439795, 1838276, 2439795, 2439795, 2439795, 2230441, 2555224, 3013150, 3017340, 3017340, 2644731, 2218379]⟩,
⟨50208,121406043401,21502491836,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 145265539, 145265539, 121304213, 77157372, 77157372, 77157372, 145265539, 77157372, 77157372, 77157372, 151784414, 75426553, 76064571, 101626212, 101626212, 139507230, 167074892],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2658879, 2658879, 3232378, 5190771, 5190771, 5190771, 2658879, 5190771, 5190771, 5190771, 2541401, 5310505, 5266368, 3892437, 3892437, 2785337, 2286757]⟩,
⟨47855,122733321561,22283157146,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 150084402, 146945235, 125328212, 79716899, 79716899, 79716899, 150084402, 79716899, 79716899, 79716899, 156603276, 77821202, 91989727, 102493607, 102493607, 141428527, 168389318],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2569712, 2621991, 3119705, 5013711, 5013711, 5013711, 2569712, 5013711, 5013711, 5013711, 2461149, 5144850, 4322122, 3855768, 3855768, 2743144, 2264867]⟩,
⟨60285,124094928207,23083922814,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 155027897, 155027897, 129456285, 82342625, 82342625, 82342625, 155027897, 82342625, 82342625, 82342625, 161546772, 80277786, 79558939, 103383436, 103383436, 139928809, 167363309],[2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2487385, 2487385, 3006066, 4850874, 4850874, 4850874, 2487385, 4850874, 4850874, 4850874, 2378821, 4974910, 5024638, 3818150, 3818150, 2776079, 2281954]⟩]
private theorem success : checkAll pk2_21_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_16_0_0 lg mn ≤ 113733058833778256 := by decide +kernel
theorem cert : Cert pk2_21_16_0_0 ![5000000000000,1490000000000,0,0] 113733058833778256 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_16_0_0 113733058833778256 ≤ 116125202458198086 := by decide +kernel
end pk2_21_16_0_0_v

namespace pk2_21_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157100913348,145261270547,2029522877,151772672],
![0,0,0,0],
![0,0,0,0],
![0,0,0,992340266],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5577140036,1056057691,153400367],
![0,0,0,0],
![0,329689398574,66874570028,1730373952],
![4417219476650,0,0,0],
![39362061586350,0,0,0],
![0,1072260274515,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941213594042,121705329980,21679085092,471453642]
  | some i => match i.val with
    | 1 => ![448875069630,119423491309,19688558441,401976846]
    | 3 => ![414177914414,119423491309,19688558368,437366520]
    | 4 => ![414177914414,119423491309,19688558368,437366520]
    | 5 => ![1829428111152,119847224912,20430687544,520663049]
    | 7 => ![2008419219042,122981401440,22429622644,454971114]
    | 9 => ![1804984718681,119862333721,26047377145,513169649]
    | 10 => ![2006541144042,122945750136,22408648144,455431842]
    | 12 => ![1703874014042,120107160145,25584439283,541083834]
    | 13 => ![2010515848512,123021217344,22453038148,454456926]
    | 15 => ![2563320595076,119729087695,20328747700,524973149]
    | 16 => ![3739667052042,147203097932,43029166444,297801468]
    | 17 => ![2134816367042,121406823404,21503509182,475310249]
    | 18 => ![2100932470760,122734101564,22284164951,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119422711306,19687480022,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 129133695, 69859219, 59095763, 99609600, 99609600, 137460021, 165603660],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 3013150, 5746776, 6834333, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,119422711306,19687479949,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 99609600, 99609600, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 3977689, 3977689, 2832564, 2311258]⟩,
⟨67524,119422711306,19687479949,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 99609600, 99609600, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,119846444909,20429665590,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138643183, 138643183, 115774204, 73639924, 73639924, 73639924, 138643183, 73639924, 73639924, 73639924, 145162058, 72135689, 73694145, 100434188, 100434188, 139221249, 166428248],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2804313, 2804313, 3387220, 5445799, 5445799, 5445799, 2804313, 5445799, 5445799, 5445799, 2661152, 5565549, 5441483, 3942829, 3942829, 2791618, 2297526]⟩,
⟨53724,122980621437,22428596512,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150982287, 150982287, 126077992, 80193809, 80193809, 80193809, 150982287, 80193809, 80193809, 80193809, 157501162, 78267391, 78110841, 102655227, 102655227, 139754103, 167243787],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2554759, 2554759, 3098711, 4980719, 4980719, 4980719, 2554759, 4980719, 4980719, 4980719, 2446195, 5113983, 5124813, 3848935, 3848935, 2779916, 2283944]⟩,
⟨51492,119861553718,26046358161,0,0,0,0,[124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 173314107, 170456466, 144726213, 89364798, 89364798, 89364798, 170456466, 89364798, 89364798, 89364798, 170456466, 89364798, 73090993, 100631142, 100631142, 139148481, 166829460],[3144849, 3144849, 3144849, 3144849, 3144849, 3144849, 3144849, 3144849, 2195925, 2230441, 2670723, 4454708, 4454708, 4454708, 2230441, 4454708, 4454708, 4454708, 2230441, 4454708, 5489499, 3934503, 3934503, 2793216, 2290844]⟩,
⟨54930,122944970133,22407624726,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150852815, 150852815, 125969876, 80125040, 80125040, 80125040, 150852815, 80125040, 80125040, 80125040, 157371690, 78203052, 78064498, 102631922, 102631922, 139748512, 167239962],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2556915, 2556915, 3101738, 4985477, 4985477, 4985477, 2556915, 4985477, 4985477, 4985477, 2448352, 5118434, 5128019, 3849920, 3849920, 2780039, 2284008]⟩,
⟨51440,120106380142,25583412951,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 170456466, 170456466, 142339935, 86314328, 86314328, 86314328, 170456466, 86314328, 86314328, 86314328, 170456466, 86314328, 70596030, 101200926, 101200926, 138847475, 166623532],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2230441, 2230441, 2723128, 4614646, 4614646, 4614646, 2230441, 4614646, 4614646, 4614646, 2230441, 4614646, 5688119, 3910416, 3910416, 2799826, 2294274]⟩,
⟨59598,123020437341,22451976160,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 151126829, 151126829, 126198692, 80270582, 80270582, 80270582, 151126829, 80270582, 80270582, 80270582, 157645704, 78339218, 78162579, 102681244, 102681244, 139760345, 167248057],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2552352, 2552352, 3095331, 4975409, 4975409, 4975409, 2552352, 4975409, 4975409, 4975409, 2443788, 5109015, 5121234, 3847835, 3847835, 2779779, 2283873]⟩,
⟨49350,119728307692,20327737676,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 138013925, 138013925, 115248741, 73305695, 73305695, 73305695, 138013925, 73305695, 73305695, 73305695, 144532800, 71822990, 91803323, 100320921, 100320921, 141406038, 166314981],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2818132, 2818132, 3401933, 5472407, 5472407, 5472407, 2818132, 5472407, 5472407, 5472407, 2674971, 5590443, 4331538, 3947618, 3947618, 2743638, 2299412]⟩,
⟨29424,147202317929,43028242214,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 147733297, 147733297, 147733297, 202924353, 147733297, 147733297, 147733297, 170456466, 141456176, 120830278, 125543609, 125543609, 144908007, 170769750],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2608867, 2608867, 2608867, 1838276, 2608867, 2608867, 2608867, 2230441, 2742537, 3245648, 3113674, 3113674, 2666731, 2226657]⟩,
⟨50208,121406043401,21502491836,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 145265539, 145265539, 121304213, 77157372, 77157372, 77157372, 145265539, 77157372, 77157372, 77157372, 151784414, 75426553, 81229754, 101626212, 101626212, 140130385, 167501215],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2658879, 2658879, 3232378, 5190771, 5190771, 5190771, 2658879, 5190771, 5190771, 5190771, 2541401, 5310505, 4917065, 3892437, 3892437, 2771652, 2279657]⟩,
⟨47855,122733321561,22283157146,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 150084402, 150084402, 125328212, 79716899, 79716899, 79716899, 150084402, 79716899, 79716899, 79716899, 156603276, 77821202, 80393657, 102493607, 102493607, 140029514, 167432205],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2569712, 2569712, 3119705, 5013711, 5013711, 5013711, 2569712, 5013711, 5013711, 5013711, 2461149, 5144850, 4966895, 3855768, 3855768, 2773867, 2280806]⟩,
⟨54277,121704549977,21678028249,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 146349341, 146349341, 122209243, 77733031, 77733031, 77733031, 146349341, 77733031, 77733031, 77733031, 152868216, 75965129, 76452510, 101821296, 101821296, 139554033, 167106912],[2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2635078, 2635078, 3207037, 5150949, 5150949, 5150949, 2635078, 5150949, 5150949, 5150949, 2523351, 5273247, 5239532, 3884189, 3884189, 2784309, 2286224]⟩]
private theorem success : checkAll pk2_21_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_0_0 lg mn ≤ 111470473789029557 := by decide +kernel
theorem cert : Cert pk2_21_17_0_0 ![5000000000000,1490000000000,0,0] 111470473789029557 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_0_0 111470473789029557 ≤ 113795390881487633 := by decide +kernel
end pk2_21_17_0_0_v

namespace pk2_21_17_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157100913348,145531889500,1968288441,153487252],
![0,0,0,0],
![0,0,0,0],
![0,0,0,995500473],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5577140036,1056057691,153400367],
![0,0,0,0],
![0,282187013871,63212824402,1882887356],
![3086957197708,0,0,0],
![38993232636952,0,0,0],
![0,1144505268350,58541743086,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941213594042,121705329980,21679085368,471453642]
  | some i => match i.val with
    | 1 => ![448875069630,119152944213,19749793168,401976846]
    | 3 => ![414177914414,119152944213,19749793168,437366520]
    | 4 => ![414177914414,119152944213,19749793168,437366520]
    | 5 => ![1829428111152,119847224912,20430687780,520663258]
    | 7 => ![2008419219042,122981401440,22429622368,454971114]
    | 9 => ![1832469860042,119886611294,25645673778,518279158]
    | 10 => ![2006541144042,122945750136,22408647970,455431842]
    | 12 => ![1725527117232,119152837367,25665718168,549447958]
    | 13 => ![2010515848512,123021217344,22453038198,454456926]
    | 15 => ![2563320595076,119729041380,20328747868,524972622]
    | 16 => ![3736866576058,152269529770,43064632080,297801468]
    | 17 => ![2134816367042,121406823404,21503509380,475309566]
    | 18 => ![2100932470760,122734101564,22284165268,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119152164210,19748714749,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 95541006, 95541011, 132401847, 160586905],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6834333, 4149688, 4149688, 2941379, 2394806]⟩,
⟨67524,119152164210,19748714749,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 95541006, 95541011, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 4149688, 4149688, 2943647, 2394806]⟩,
⟨67524,119152164210,19748714749,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 95541006, 95541011, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 4149688, 4149688, 2943647, 2394806]⟩,
⟨52162,119846444909,20429665826,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138265193, 138265193, 115458563, 73439155, 73439155, 73439155, 138265193, 73439155, 73439155, 73439155, 144784067, 71947853, 73694145, 96297556, 96297560, 134163075, 161343455],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2812614, 2812614, 3396058, 5461782, 5461782, 5461782, 2812614, 5461782, 5461782, 5461782, 2669453, 5580503, 5441483, 4117705, 4117705, 2902700, 2382207]⟩,
⟨53724,122980621437,22428596236,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150604297, 150604297, 125762351, 79993040, 79993040, 79993040, 150604297, 79993040, 79993040, 79993040, 157123171, 78079555, 78110841, 98518594, 98518599, 134695929, 162227032],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2561054, 2561054, 3107549, 4994608, 4994608, 4994608, 2561054, 4994608, 4994608, 4994608, 2452490, 5126977, 5124813, 4023811, 4023811, 2890998, 2367492]⟩,
⟨51492,119885831291,25644654794,0,0,0,0,[126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 170456466, 170456466, 142339935, 90194007, 90194007, 90194007, 170456466, 90194007, 90194007, 90194007, 176975341, 87944743, 73769199, 96360207, 102091989, 134172130, 161868683],[3091796, 3091796, 3091796, 3091796, 3091796, 3091796, 3091796, 3091796, 2230441, 2230441, 2723128, 4412825, 4412825, 4412825, 2230441, 4412825, 4412825, 4412825, 2151702, 4526435, 5435508, 4115056, 3872746, 2902501, 2373460]⟩,
⟨54930,122944970133,22407624552,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150474825, 150474825, 125654235, 79924272, 79924272, 79924272, 150474825, 79924272, 79924272, 79924272, 156993699, 78015216, 78064498, 98495289, 98495294, 134690338, 162223207],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2563210, 2563210, 3110576, 4999365, 4999365, 4999365, 2563210, 4999365, 4999365, 4999365, 2454647, 5131428, 5128019, 4024796, 4024796, 2891121, 2367556]⟩,
⟨51440,119152057364,25664691836,0,0,0,0,[118952645, 118952645, 118952645, 118952645, 118952645, 118952645, 118952645, 118952645, 170580196, 170580196, 142443257, 86967597, 86967597, 86967597, 170580196, 86967597, 86967597, 86967597, 146945235, 86967597, 71130335, 95541006, 102114261, 133853763, 161650877],[3298223, 3298223, 3298223, 3298223, 3298223, 3298223, 3298223, 3298223, 2228946, 2228946, 2720859, 4575791, 4575791, 4575791, 2228946, 4575791, 4575791, 4575791, 2621991, 4575791, 5645584, 4149688, 3871804, 2909493, 2377087]⟩,
⟨59598,123020437341,22451976210,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 146945235, 150748839, 125883051, 80069813, 80069813, 80069813, 150748839, 80069813, 80069813, 80069813, 157267713, 78151383, 78162579, 98544612, 98544616, 134702171, 162231302],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2621991, 2558647, 3104169, 4989297, 4989297, 4989297, 2558647, 4989297, 4989297, 4989297, 2450083, 5122009, 5121234, 4022711, 4022711, 2890861, 2367421]⟩,
⟨49350,119728261377,20327737844,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 137635935, 137635935, 114933100, 73104927, 73104927, 73104927, 137635935, 73104927, 73104927, 73104927, 144154809, 71635154, 91803323, 96184289, 96184294, 136347864, 161230188],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2826433, 2826433, 3412397, 5488390, 5488390, 5488390, 2826433, 5488390, 5488390, 5488390, 2683272, 5605396, 4331538, 4122493, 4122493, 2854720, 2384093]⟩,
⟨29424,152268749767,43063707850,0,0,0,0,[213600905, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 147648810, 147648810, 147648810, 202924353, 147648810, 147648810, 147648810, 170456466, 141377131, 120761176, 121446383, 121446387, 139841496, 165747291],[1750351, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2610274, 2610274, 2610274, 1838276, 2610274, 2610274, 2610274, 2230441, 2744272, 3247583, 3228397, 3228397, 2777996, 2308866]⟩,
⟨50208,121406043401,21502492034,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 144887549, 144887549, 120988571, 76956604, 76956604, 76956604, 144887549, 76956604, 76956604, 76956604, 151406423, 75238717, 81229754, 97489580, 97489584, 135072211, 162484460],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2667180, 2667180, 3241216, 5204660, 5204660, 5204660, 2667180, 5204660, 5204660, 5204660, 2547696, 5323498, 4917065, 4067312, 4067312, 2882735, 2363205]⟩,
⟨47855,122733321561,22283157463,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 149706411, 149706411, 125012570, 79516131, 79516131, 79516131, 149706411, 79516131, 79516131, 79516131, 156225286, 77633367, 80393657, 98356975, 98356980, 134971340, 162415450],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2576007, 2576007, 3128543, 5027599, 5027599, 5027599, 2576007, 5027599, 5027599, 5027599, 2467444, 5157843, 4966895, 4030643, 4030643, 2884950, 2364354]⟩,
⟨54277,121704549977,21678028525,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 145971351, 145971351, 121893602, 77532262, 77532262, 77532262, 145971351, 77532262, 77532262, 77532262, 152490225, 75777294, 76452510, 97684664, 97684669, 134495859, 162090157],[2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2643379, 2643379, 3215875, 5164838, 5164838, 5164838, 2643379, 5164838, 5164838, 5164838, 2529646, 5286241, 5239532, 4059065, 4059065, 2895392, 2369771]⟩]
private theorem success : checkAll pk2_21_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_16_0 lg mn ≤ 109524176759188066 := by decide +kernel
theorem cert : Cert pk2_21_17_16_0 ![5000000000000,1490000000000,0,0] 109524176759188066 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_16_0 109524176759188066 ≤ 111849093851646142 := by decide +kernel
end pk2_21_17_16_0_v

namespace pk2_21_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157100913348,145289783460,2023071104,151953323],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1001487864],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5577140036,1056057691,153400367],
![0,0,0,0],
![0,382659297591,71322066620,1551020088],
![6153599533178,0,0,0],
![39101504130282,0,0,0],
![0,997802438996,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941213594042,121705329980,21679085317,471453642]
  | some i => match i.val with
    | 1 => ![448875069630,119395372887,19695010141,401976846]
    | 3 => ![414177914414,119395372887,19695010141,437366520]
    | 4 => ![414177914414,119395372887,19695010141,437366520]
    | 5 => ![1829428111152,119847224912,20430687508,512613764]
    | 7 => ![2008419219042,122981401440,22429622427,454971114]
    | 9 => ![1804720995042,119829280363,26051233717,509549264]
    | 10 => ![2006541144042,122945750136,22408647882,455431842]
    | 12 => ![1703874014042,120107093983,25059375800,541083834]
    | 13 => ![2010515848512,123021217344,22453038517,454456926]
    | 15 => ![2563320595076,119729051317,20328747817,516157965]
    | 16 => ![3739372061952,147203097932,43032902962,361332198]
    | 17 => ![1925491988862,121406823404,21503509142,475309664]
    | 18 => ![2100932470760,122734101564,22284165217,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119394592884,19693931722,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 104551248, 104551248, 141853527, 169960505],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6834333, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,119394592884,19693931722,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 3773391, 3773391, 2736079, 2238701]⟩,
⟨67524,119394592884,19693931722,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 3773391, 3773391, 2736079, 2238701]⟩,
⟨52162,119846444909,20429665554,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138603357, 138603357, 115740948, 73618771, 73618771, 73618771, 138603357, 73618771, 73618771, 73618771, 145122232, 72115898, 73694145, 105368667, 105368667, 143614755, 170777924],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2805187, 2805187, 3388151, 5447483, 5447483, 5447483, 2805187, 5447483, 5447483, 5447483, 2662026, 5567125, 5441483, 3744968, 3744968, 2695132, 2226558]⟩,
⟨53724,122980621437,22428596295,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150942461, 129133695, 126044736, 80172656, 80172656, 80172656, 150942461, 80172656, 80172656, 80172656, 157461336, 78247600, 78110841, 107589706, 107589706, 144147609, 171600632],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2555422, 3013150, 3099642, 4982183, 4982183, 4982183, 2555422, 4982183, 4982183, 4982183, 2446859, 5115353, 5124813, 3667739, 3667739, 2683430, 2216621]⟩,
⟨51492,119828500360,26050214733,0,0,0,0,[124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 173298087, 173298087, 144712835, 89356837, 89356837, 89356837, 173298087, 89356837, 89356837, 89356837, 179816962, 89356837, 73084482, 105466588, 105466588, 143541202, 171185768],[3145359, 3145359, 3145359, 3145359, 3145359, 3145359, 3145359, 3145359, 2196118, 2196118, 2671017, 4455110, 4455110, 4455110, 2196118, 4455110, 4455110, 4455110, 2117380, 4455110, 5490017, 3741563, 3741563, 2696747, 2221632]⟩,
⟨54930,122944970133,22407624464,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150812989, 150812989, 125936620, 80103887, 80103887, 80103887, 150812989, 80103887, 80103887, 80103887, 157331864, 78183261, 78064498, 107566401, 107566401, 144142018, 171596807],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2557579, 2557579, 3102669, 4986940, 4986940, 4986940, 2557579, 4986940, 4986940, 4986940, 2449015, 5119803, 5128019, 3668549, 3668549, 2683553, 2216667]⟩,
⟨51440,120106313980,25058349468,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 167175507, 167175507, 139600166, 86314328, 86314328, 86314328, 167175507, 86314328, 86314328, 86314328, 173694382, 86314328, 70596030, 106052194, 106052194, 143240981, 170980377],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2285081, 2285081, 2783296, 4614646, 4614646, 4614646, 2285081, 4614646, 4614646, 4614646, 2191332, 4614646, 5688119, 3721200, 3721200, 2703340, 2224113]⟩,
⟨59598,123020437341,22451976529,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 151087003, 151087003, 126165436, 80249429, 80249429, 80249429, 151087003, 80249429, 80249429, 80249429, 157605878, 78319428, 78162579, 107615724, 107615724, 144153851, 171604902],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2553015, 2553015, 3096263, 4976872, 4976872, 4976872, 2553015, 4976872, 4976872, 4976872, 2444452, 5110384, 5121234, 3666834, 3666834, 2683293, 2216570]⟩,
⟨49350,119728271314,20327737793,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 137974099, 137974099, 115215485, 73284542, 73284542, 73284542, 137974099, 73284542, 73284542, 73284542, 144492974, 71803199, 91803323, 105255401, 105255401, 145799544, 170664658],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2819006, 2819006, 3402864, 5474091, 5474091, 5474091, 2819006, 5474091, 5474091, 5474091, 2675845, 5592018, 4331538, 3748906, 3748906, 2647152, 2227926]⟩,
⟨29424,147202317929,43031978732,0,0,0,0,[170456466, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 147724395, 147724395, 147724395, 170456466, 147724395, 147724395, 147724395, 202924353, 141447847, 120822998, 130482240, 130482240, 149300635, 175125994],[2230441, 2230441, 2230441, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2609015, 2609015, 2609015, 2230441, 2609015, 2609015, 2609015, 1838276, 2742719, 3245852, 2983535, 2983535, 2582765, 2174040]⟩,
⟨50208,121406043401,21502491796,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 145225713, 145225713, 121270956, 77136219, 77136219, 77136219, 145225713, 77136219, 77136219, 77136219, 151744588, 75406762, 76064571, 106560691, 106560691, 143900736, 171431737],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2659754, 2659754, 3233309, 5192235, 5192235, 5192235, 2659754, 5192235, 5192235, 5192235, 2542064, 5311874, 5266368, 3703519, 3703519, 2688852, 2218661]⟩,
⟨47855,122733321561,22283157412,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 150044576, 150044576, 125294955, 79695746, 79695746, 79695746, 150044576, 79695746, 79695746, 79695746, 156563451, 77801412, 80393657, 107428087, 107428087, 144423020, 171789050],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2570376, 2570376, 3120636, 5015174, 5015174, 5015174, 2570376, 5015174, 5015174, 5015174, 2461812, 5146219, 4966895, 3673359, 3673359, 2677382, 2214345]⟩,
⟨54277,121704549977,21678028474,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 146309515, 146309515, 122175987, 77711878, 77711878, 77711878, 146309515, 77711878, 77711878, 77711878, 152828390, 75945339, 76452510, 106755776, 106755776, 143947539, 171463757],[2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2635952, 2635952, 3207968, 5152412, 5152412, 5152412, 2635952, 5152412, 5152412, 5152412, 2524015, 5274616, 5239532, 3696736, 3696736, 2687824, 2218274]⟩]
private theorem success : checkAll pk2_21_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_1_0_0 lg mn ≤ 113194630736191349 := by decide +kernel
theorem cert : Cert pk2_21_1_0_0 ![5000000000000,1490000000000,0,0] 113194630736191349 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_1_0_0 113194630736191349 ≤ 115519547828649425 := by decide +kernel
end pk2_21_1_0_0_v

namespace pk2_21_20_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309083972708,151587519695,2306545890,149331461],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1221114126],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8397519633,504877053,0],
![0,0,0,0],
![0,331310486968,67316096364,1678597442],
![4548032618454,0,0,0],
![39362061586350,0,0,0],
![0,1068172871313,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1610751228310,114471738774,21561877638,474027660]
  | some i => match i.val with
    | 1 => ![448875075582,120163104010,19521189633,401976920]
    | 3 => ![414177910286,120163128477,19521189633,437366520]
    | 4 => ![414177910286,120163128477,19521189633,437366520]
    | 5 => ![1414063684848,110035539951,20015314393,543871206]
    | 7 => ![1541862389670,112729650366,20639716956,495969912]
    | 9 => ![1387899990858,109523907366,22462049039,554215068]
    | 10 => ![1541110221408,112713796908,20629647076,496251954]
    | 12 => ![1327238383878,108656172821,22005231433,582450696]
    | 13 => ![1561969560588,113153564028,20908874525,488433510]
    | 15 => ![1949368853118,111364750251,19772799933,520244177]
    | 16 => ![3634726271878,142783882428,43185012933,297801468]
    | 17 => ![2158731561458,111364750251,19772799933,520244177]
    | 18 => ![1949368853118,112507892136,20498912046,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120162324007,19520111214,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 134739032, 134739032, 112514037, 68306938, 68306938, 68306938, 134739032, 68306938, 68306938, 68306938, 137855557, 68306938, 55867881, 99609600, 99609600, 137460021, 165603660],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 2890052, 2890052, 3496512, 5887680, 5887680, 5887680, 2890052, 5887680, 5887680, 5887680, 2821610, 5887680, 7239993, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,120162348474,19520111214,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134739032, 134739032, 112514037, 67260140, 67260140, 67260140, 134739032, 67260140, 67260140, 67260140, 137855557, 67260140, 55011711, 99609600, 99609600, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 2890052, 2890052, 3496512, 5982700, 5982700, 5982700, 2890052, 5982700, 5982700, 5982700, 2821610, 5982700, 7354812, 3977689, 3977689, 2832564, 2311258]⟩,
⟨67524,120162348474,19520111214,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134739032, 134739032, 112514037, 67260140, 67260140, 67260140, 134739032, 67260140, 67260140, 67260140, 137855557, 67260140, 55011711, 99609600, 99609600, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 2890052, 2890052, 3496512, 5982700, 5982700, 5982700, 2890052, 5982700, 5982700, 5982700, 2821610, 5982700, 7354812, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,110034759948,20014292439,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 137789185, 137789185, 115061072, 73186317, 73186317, 73186317, 137789185, 73186317, 73186317, 73186317, 140905710, 70020564, 67195071, 100158627, 100158627, 138826595, 166152687],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 2823067, 2823067, 3407948, 5481910, 5481910, 5481910, 2823067, 5481910, 5481910, 5481910, 2754625, 5733931, 5988606, 3954479, 3954479, 2800285, 2302115]⟩,
⟨53724,112728870363,20638690824,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 141643522, 141643522, 118279642, 75233539, 75233539, 75233539, 141643522, 75233539, 75233539, 75233539, 144760047, 71935909, 70348574, 100852408, 100852408, 139207050, 166846468],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2738422, 2738422, 3317067, 5323857, 5323857, 5323857, 2738422, 5323857, 5323857, 5323857, 2669980, 5581454, 5707819, 3925149, 3925149, 2791930, 2290561]⟩,
⟨51492,109523127363,22461030055,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 152892485, 152892485, 127673106, 81208398, 81208398, 81208398, 152892485, 81208398, 81208398, 81208398, 156009010, 77525885, 66549468, 101630346, 101630346, 138748706, 166555960],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2522947, 2522947, 3054047, 4918335, 4918335, 4918335, 2522947, 4918335, 4918335, 4918335, 2471045, 5165279, 6047209, 3892262, 3892262, 2801995, 2295399]⟩,
⟨54930,112713016905,20628623658,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 141581362, 141581362, 118227735, 75200523, 75200523, 75200523, 141581362, 75200523, 75200523, 75200523, 144697887, 71905020, 70330012, 100841219, 100841219, 139204811, 166835279],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 2739787, 2739787, 3318520, 5326141, 5326141, 5326141, 2739787, 5326141, 5326141, 5326141, 2671345, 5583913, 5709297, 3925622, 3925622, 2791979, 2290747]⟩,
⟨51440,108655392818,22004205101,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 150072623, 150072623, 125318376, 79536659, 79536659, 79536659, 150072623, 79536659, 79536659, 79536659, 153189148, 76124604, 65052611, 99609600, 99609600, 138568116, 166432413],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2569909, 2569909, 3119980, 5026179, 5026179, 5026179, 2569909, 5026179, 5026179, 5026179, 2518007, 5262215, 6189120, 3977689, 3977689, 2805961, 2297457]⟩,
⟨59598,113152784025,20907812537,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 143304988, 143304988, 119667051, 76116022, 76116022, 76116022, 143304988, 76116022, 76116022, 76116022, 146421513, 72761546, 70844726, 101151472, 101151472, 139266909, 166910480],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2701935, 2701935, 3278219, 5262809, 5262809, 5262809, 2701935, 5262809, 5262809, 5262809, 2633493, 5515726, 5668321, 3912506, 3912506, 2790615, 2289495]⟩,
⟨49350,111363970248,19771789909,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 136292182, 136292182, 113810997, 72391188, 72391188, 72391188, 136292182, 72391188, 72391188, 72391188, 139408707, 69276654, 80404006, 99889167, 99889167, 140420192, 165883227],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 2855943, 2855943, 3451415, 5545209, 5545209, 5545209, 2855943, 5545209, 5545209, 5545209, 2787501, 5799657, 4966179, 3965870, 3965870, 2765288, 2306603]⟩,
⟨29424,142783102425,43184088703,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 250671240, 202924353, 149152541, 149152541, 149152541, 170456466, 149152541, 149152541, 149152541, 202924353, 141093258, 121991070, 125902737, 125902737, 145437480, 171131981],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1445062, 1838276, 2585231, 2585231, 2585231, 2230441, 2585231, 2585231, 2585231, 1838276, 2750507, 3213146, 3103618, 3103618, 2655103, 2222282]⟩,
⟨50208,111363970248,19771782587,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 136292182, 136292182, 113810997, 72391188, 72391188, 72391188, 136292182, 72391188, 72391188, 72391188, 139408707, 69276654, 85570140, 99889167, 99889167, 141043462, 165883227],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 2855943, 2855943, 3451415, 5545209, 5545209, 5545209, 2855943, 5545209, 5545209, 5545209, 2787501, 5799657, 4658909, 3965870, 3965870, 2751600, 2306603]⟩,
⟨47855,112507112133,20497904241,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 140774356, 140774356, 117553843, 74771883, 74771883, 74771883, 140774356, 74771883, 74771883, 74771883, 143890881, 71503992, 80404006, 100695958, 100695958, 140420192, 166690018],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 2757510, 2757510, 3337389, 5355793, 5355793, 5355793, 2757510, 5355793, 5355793, 5355793, 2689068, 5615838, 4966179, 3931763, 3931763, 2765288, 2293166]⟩,
⟨60285,114470958771,21560789253,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 147335872, 147335872, 123033047, 78257016, 78257016, 78257016, 146945235, 78257016, 78257016, 78257016, 150452397, 74764623, 72048442, 101877031, 101877031, 139412131, 167009832],[2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2615486, 2615486, 3183970, 5114701, 5114701, 5114701, 2621991, 5114701, 5114701, 5114701, 2563584, 5356295, 5572495, 3881833, 3881833, 2787426, 2287840]⟩]
private theorem success : checkAll pk2_21_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_0_0 lg mn ≤ 108151972499770433 := by decide +kernel
theorem cert : Cert pk2_21_20_0_0 ![5000000000000,1490000000000,0,0] 108151972499770433 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_0_0 108151972499770433 ≤ 110544116124190263 := by decide +kernel
end pk2_21_20_0_0_v

namespace pk2_21_20_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309083972708,151587519695,2306545890,149331461],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1221114126],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8397519633,504877053,0],
![0,0,0,0],
![0,283808102265,63654350738,1833396953],
![3217770339512,0,0,0],
![38993232636952,0,0,0],
![0,1140417865148,58541743086,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1610751228310,114471738774,21561877921,474027660]
  | some i => match i.val with
    | 1 => ![448875075582,120163104008,19521190021,401976920]
    | 3 => ![414177910286,120163128477,19521190021,437366520]
    | 4 => ![414177910286,120163128477,19521190021,437366520]
    | 5 => ![1414063684848,110035628844,20015314393,543871206]
    | 7 => ![1541862389670,112729650366,20639717221,495969912]
    | 9 => ![1387899990858,109523910325,22462049039,554215068]
    | 10 => ![1541110221408,112713796908,20629647121,496251954]
    | 12 => ![1327238383878,108655770714,22005231433,582450696]
    | 13 => ![1561969560588,113153564028,20908874525,488433510]
    | 15 => ![1949368853118,111364348144,19772799933,520244063]
    | 16 => ![3634726271878,142783882428,43185012933,297801468]
    | 17 => ![2158731561458,111364348144,19772799933,520244063]
    | 18 => ![1949368853118,112507892136,20498912221,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120162324005,19520111602,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 134739032, 134739032, 112514037, 68306938, 68306938, 68306938, 134739032, 68306938, 68306938, 68306938, 137855557, 68306938, 55867881, 95541006, 95541011, 132401847, 160586905],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 2890052, 2890052, 3496512, 5887680, 5887680, 5887680, 2890052, 5887680, 5887680, 5887680, 2821610, 5887680, 7239993, 4149688, 4149688, 2941379, 2394806]⟩,
⟨67524,120162348474,19520111602,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134739032, 134739032, 112514037, 67260140, 67260140, 67260140, 134739032, 67260140, 67260140, 67260140, 137855557, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 2890052, 2890052, 3496512, 5982700, 5982700, 5982700, 2890052, 5982700, 5982700, 5982700, 2821610, 5982700, 7354812, 4149688, 4149688, 2943647, 2394806]⟩,
⟨67524,120162348474,19520111602,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134739032, 134739032, 112514037, 67260140, 67260140, 67260140, 134739032, 67260140, 67260140, 67260140, 137855557, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 2890052, 2890052, 3496512, 5982700, 5982700, 5982700, 2890052, 5982700, 5982700, 5982700, 2821610, 5982700, 7354812, 4149688, 4149688, 2943647, 2394806]⟩,
⟨52162,110034848841,20014292439,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 137789185, 137789185, 115061072, 73186317, 73186317, 73186317, 137789185, 73186317, 73186317, 73186317, 140905710, 70020564, 67195071, 96090033, 96090038, 133768421, 161135932],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 2823067, 2823067, 3407948, 5481910, 5481910, 5481910, 2823067, 5481910, 5481910, 5481910, 2754625, 5733931, 5988606, 4126478, 4126478, 2911367, 2385663]⟩,
⟨53724,112728870363,20638691089,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 141643522, 141643522, 118279642, 75233539, 75233539, 75233539, 141643522, 75233539, 75233539, 75233539, 144760047, 71935909, 70348574, 96783814, 96783819, 134148876, 161829713],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2738422, 2738422, 3317067, 5323857, 5323857, 5323857, 2738422, 5323857, 5323857, 5323857, 2669980, 5581454, 5707819, 4097149, 4097148, 2903012, 2374109]⟩,
⟨51492,109523130322,22461030055,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 152892485, 152892485, 127673106, 81208398, 81208398, 81208398, 152892485, 81208398, 81208398, 81208398, 156009010, 77525885, 66549468, 96510198, 98808632, 133690532, 161539205],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2522947, 2522947, 3054047, 4918335, 4918335, 4918335, 2522947, 4918335, 4918335, 4918335, 2471045, 5165279, 6047209, 4108716, 4011550, 2913078, 2378947]⟩,
⟨54930,112713016905,20628623703,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 141581362, 141581362, 118227735, 75200523, 75200523, 75200523, 141581362, 75200523, 75200523, 75200523, 129133695, 71905020, 70330012, 96772625, 96772630, 134146637, 161818524],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 2739787, 2739787, 3318520, 5326141, 5326141, 5326141, 2739787, 5326141, 5326141, 5326141, 3013150, 5583913, 5709297, 4097622, 4097621, 2903061, 2374295]⟩,
⟨51440,108654990711,22004205101,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 150072623, 150072623, 125318376, 79536659, 79536659, 79536659, 150072623, 79536659, 79536659, 79536659, 146945235, 76124604, 65052611, 95541006, 98301057, 133509942, 161415658],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2569909, 2569909, 3119980, 5026179, 5026179, 5026179, 2569909, 5026179, 5026179, 5026179, 2621991, 5262215, 6189120, 4149688, 4033007, 2917044, 2381004]⟩,
⟨59598,113152784025,20907812537,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 143304988, 143304988, 119667051, 76116022, 76116022, 76116022, 143304988, 76116022, 76116022, 76116022, 146421513, 72761546, 70844726, 97082878, 97082882, 134208735, 161893725],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2701935, 2701935, 3278219, 5262809, 5262809, 5262809, 2701935, 5262809, 5262809, 5262809, 2633493, 5515726, 5668321, 4084506, 4084505, 2901698, 2373043]⟩,
⟨49350,111363568141,19771789909,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 136292182, 136292182, 113810997, 72391188, 72391188, 72391188, 136292182, 72391188, 72391188, 72391188, 139408707, 69276654, 80404006, 95820573, 95820577, 135362018, 160866472],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 2855943, 2855943, 3451415, 5545209, 5545209, 5545209, 2855943, 5545209, 5545209, 5545209, 2787501, 5799657, 4966179, 4137869, 4137869, 2876370, 2390150]⟩,
⟨29424,142783102425,43184088703,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 250671240, 202924353, 149152541, 149152541, 149152541, 170456466, 149152541, 149152541, 149152541, 202924353, 141093258, 121991070, 121834143, 121834147, 140379306, 166115226],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1445062, 1838276, 2585231, 2585231, 2585231, 2230441, 2585231, 2585231, 2585231, 1838276, 2750507, 3213146, 3217540, 3217540, 2766186, 2302739]⟩,
⟨50208,111363568141,19771782587,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 136292182, 136292182, 113810997, 72391188, 72391188, 72391188, 136292182, 72391188, 72391188, 72391188, 139408707, 69276654, 85570140, 95820573, 95820577, 135985288, 160866472],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 2855943, 2855943, 3451415, 5545209, 5545209, 5545209, 2855943, 5545209, 5545209, 5545209, 2787501, 5799657, 4658909, 4137869, 4137869, 2862683, 2390150]⟩,
⟨47855,112507112133,20497904416,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 140774356, 140774356, 117553843, 74771883, 74771883, 74771883, 140774356, 74771883, 74771883, 74771883, 143890881, 71503992, 80404006, 96627364, 96627369, 135362018, 161673263],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 2757510, 2757510, 3337389, 5355793, 5355793, 5355793, 2757510, 5355793, 5355793, 5355793, 2689068, 5615838, 4966179, 4103762, 4103762, 2876370, 2376714]⟩,
⟨60285,114470958771,21560789536,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 147335872, 147335872, 123033047, 78257016, 78257016, 78257016, 146945235, 78257016, 78257016, 78257016, 150452397, 74764623, 72048442, 97808437, 97808442, 134353957, 161993077],[2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2615486, 2615486, 3183970, 5114701, 5114701, 5114701, 2621991, 5114701, 5114701, 5114701, 2563584, 5356295, 5572495, 4053833, 4053832, 2898508, 2371388]⟩]
private theorem success : checkAll pk2_21_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_16_0 lg mn ≤ 106207401155099110 := by decide +kernel
theorem cert : Cert pk2_21_20_16_0 ![5000000000000,1490000000000,0,0] 106207401155099110 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_16_0 106207401155099110 ≤ 108599544779518940 := by decide +kernel
end pk2_21_20_16_0_v
end
end Band78A1.Early80
