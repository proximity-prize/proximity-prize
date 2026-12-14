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

section Prof_pk1_30_30_14_0
def pk1_30_30_14_0 : Profile := ⟨HS220, ML436, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_30_14_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML276).getD i (fun _ => 0)
private theorem pk1_30_30_14_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 0) i k = pk1_30_30_14_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_seedLimit_eq : pk1_30_30_14_0.seedLimit = (438011845735489264518059 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0.history pk1_30_30_14_0_seedTab pk1_30_30_14_0_seedRun]; decide +kernel
private def pk1_30_30_14_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML277).getD i (fun _ => 0)
private theorem pk1_30_30_14_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 2) i k = pk1_30_30_14_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 2) pk1_30_30_14_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_pointLimit_eq : pk1_30_30_14_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 2) (fun _ => pk1_30_30_14_0.initialMass) pk1_30_30_14_0_pointTab pk1_30_30_14_0_pointRun]; decide +kernel
theorem pk1_30_30_14_0_valid : pk1_30_30_14_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_14_0 W97 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_14_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_14_0

section Prof_pk1_30_30_16_0
def pk1_30_30_16_0 : Profile := ⟨HS221, ML437, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_30_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML279).getD i (fun _ => 0)
private theorem pk1_30_30_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 0) i k = pk1_30_30_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_seedLimit_eq : pk1_30_30_16_0.seedLimit = (122983232879751091009924 / 103978961070075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0.history pk1_30_30_16_0_seedTab pk1_30_30_16_0_seedRun]; decide +kernel
private def pk1_30_30_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML280).getD i (fun _ => 0)
private theorem pk1_30_30_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 2) i k = pk1_30_30_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 2) pk1_30_30_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_pointLimit_eq : pk1_30_30_16_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 2) (fun _ => pk1_30_30_16_0.initialMass) pk1_30_30_16_0_pointTab pk1_30_30_16_0_pointRun]; decide +kernel
theorem pk1_30_30_16_0_valid : pk1_30_30_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_16_0 W98 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_16_0

section Prof_pk1_30_30_24_0
def pk1_30_30_24_0 : Profile := ⟨HS222, ML440, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_30_24_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML438).getD i (fun _ => 0)
private theorem pk1_30_30_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 0) i k = pk1_30_30_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_seedLimit_eq : pk1_30_30_24_0.seedLimit = (191480686196540709171271 / 166366337712120 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0.history pk1_30_30_24_0_seedTab pk1_30_30_24_0_seedRun]; decide +kernel
private def pk1_30_30_24_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML439).getD i (fun _ => 0)
private theorem pk1_30_30_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 2) i k = pk1_30_30_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 2) pk1_30_30_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_pointLimit_eq : pk1_30_30_24_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 2) (fun _ => pk1_30_30_24_0.initialMass) pk1_30_30_24_0_pointTab pk1_30_30_24_0_pointRun]; decide +kernel
theorem pk1_30_30_24_0_valid : pk1_30_30_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_24_0 W147 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_24_0

section Prof_pk1_30_30_26_0
def pk1_30_30_26_0 : Profile := ⟨HS223, ML441, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_30_26_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML286).getD i (fun _ => 0)
private theorem pk1_30_30_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 0) i k = pk1_30_30_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_seedLimit_eq : pk1_30_30_26_0.seedLimit = (177119493378026135295271 / 166366337712120 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0.history pk1_30_30_26_0_seedTab pk1_30_30_26_0_seedRun]; decide +kernel
private def pk1_30_30_26_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML287).getD i (fun _ => 0)
private theorem pk1_30_30_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 2) i k = pk1_30_30_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 2) pk1_30_30_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_pointLimit_eq : pk1_30_30_26_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 2) (fun _ => pk1_30_30_26_0.initialMass) pk1_30_30_26_0_pointTab pk1_30_30_26_0_pointRun]; decide +kernel
theorem pk1_30_30_26_0_valid : pk1_30_30_26_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_26_0 W100 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_26_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_26_0

section Prof_pk1_30_30_28_0
def pk1_30_30_28_0 : Profile := ⟨HS224, ML444, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_30_28_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML442).getD i (fun _ => 0)
private theorem pk1_30_30_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 0) i k = pk1_30_30_28_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_seedLimit_eq : pk1_30_30_28_0.seedLimit = (744122721784250929607 / 652929111900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0.history pk1_30_30_28_0_seedTab pk1_30_30_28_0_seedRun]; decide +kernel
private def pk1_30_30_28_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML443).getD i (fun _ => 0)
private theorem pk1_30_30_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 2) i k = pk1_30_30_28_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 2) pk1_30_30_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_pointLimit_eq : pk1_30_30_28_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 2) (fun _ => pk1_30_30_28_0.initialMass) pk1_30_30_28_0_pointTab pk1_30_30_28_0_pointRun]; decide +kernel
theorem pk1_30_30_28_0_valid : pk1_30_30_28_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_28_0 W148 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_28_0

section Prof_pk1_30_30_2_0
def pk1_30_30_2_0 : Profile := ⟨HS225, ML447, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_30_2_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML445).getD i (fun _ => 0)
private theorem pk1_30_30_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 0) i k = pk1_30_30_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_seedLimit_eq : pk1_30_30_2_0.seedLimit = (114007487368179482337424 / 103978961070075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0.history pk1_30_30_2_0_seedTab pk1_30_30_2_0_seedRun]; decide +kernel
private def pk1_30_30_2_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML446).getD i (fun _ => 0)
private theorem pk1_30_30_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 2) i k = pk1_30_30_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 2) pk1_30_30_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_pointLimit_eq : pk1_30_30_2_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 2) (fun _ => pk1_30_30_2_0.initialMass) pk1_30_30_2_0_pointTab pk1_30_30_2_0_pointRun]; decide +kernel
theorem pk1_30_30_2_0_valid : pk1_30_30_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_2_0 W149 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_2_0

section Prof_pk1_30_30_30_0
def pk1_30_30_30_0 : Profile := ⟨HS226, ML448, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_30_30_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML289).getD i (fun _ => 0)
private theorem pk1_30_30_30_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 0) i k = pk1_30_30_30_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_seedLimit_eq : pk1_30_30_30_0.seedLimit = (438011845735489264518059 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0.history pk1_30_30_30_0_seedTab pk1_30_30_30_0_seedRun]; decide +kernel
private def pk1_30_30_30_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML290).getD i (fun _ => 0)
private theorem pk1_30_30_30_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 2) i k = pk1_30_30_30_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 2) pk1_30_30_30_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_pointLimit_eq : pk1_30_30_30_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 2) (fun _ => pk1_30_30_30_0.initialMass) pk1_30_30_30_0_pointTab pk1_30_30_30_0_pointRun]; decide +kernel
theorem pk1_30_30_30_0_valid : pk1_30_30_30_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_30_0 W101 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_30_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_30_0

section Prof_pk1_30_30_4_0
def pk1_30_30_4_0 : Profile := ⟨HS227, ML451, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_30_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML449).getD i (fun _ => 0)
private theorem pk1_30_30_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 0) i k = pk1_30_30_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_seedLimit_eq : pk1_30_30_4_0.seedLimit = (487470929231361438107711 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0.history pk1_30_30_4_0_seedTab pk1_30_30_4_0_seedRun]; decide +kernel
private def pk1_30_30_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML450).getD i (fun _ => 0)
private theorem pk1_30_30_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 2) i k = pk1_30_30_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 2) pk1_30_30_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_pointLimit_eq : pk1_30_30_4_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 2) (fun _ => pk1_30_30_4_0.initialMass) pk1_30_30_4_0_pointTab pk1_30_30_4_0_pointRun]; decide +kernel
theorem pk1_30_30_4_0_valid : pk1_30_30_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_4_0 W150 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_4_0

section Prof_pk1_30_30_8_0
def pk1_30_30_8_0 : Profile := ⟨HS228, ML454, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_30_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML452).getD i (fun _ => 0)
private theorem pk1_30_30_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 0) i k = pk1_30_30_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_seedLimit_eq : pk1_30_30_8_0.seedLimit = (191480686196540709171271 / 166366337712120 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0.history pk1_30_30_8_0_seedTab pk1_30_30_8_0_seedRun]; decide +kernel
private def pk1_30_30_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML453).getD i (fun _ => 0)
private theorem pk1_30_30_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 2) i k = pk1_30_30_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 2) pk1_30_30_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_pointLimit_eq : pk1_30_30_8_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 2) (fun _ => pk1_30_30_8_0.initialMass) pk1_30_30_8_0_pointTab pk1_30_30_8_0_pointRun]; decide +kernel
theorem pk1_30_30_8_0_valid : pk1_30_30_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_8_0 W151 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_8_0

section Prof_pk2_0_0_0_0
def pk2_0_0_0_0 : Profile := ⟨HS229, ML457, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_0_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML455).getD i (fun _ => 0)
private theorem pk2_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 0) i k = pk2_0_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_seedLimit_eq : pk2_0_0_0_0.seedLimit = (469392592773452812643553 / 295938427189496 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0.history pk2_0_0_0_0_seedTab pk2_0_0_0_0_seedRun]; decide +kernel
private def pk2_0_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML456).getD i (fun _ => 0)
private theorem pk2_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 2) i k = pk2_0_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 2) pk2_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_pointLimit_eq : pk2_0_0_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 2) (fun _ => pk2_0_0_0_0.initialMass) pk2_0_0_0_0_pointTab pk2_0_0_0_0_pointRun]; decide +kernel
theorem pk2_0_0_0_0_valid : pk2_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_0_0_0_0 W152 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_0_0_0_0

section Prof_pk2_12_0_0_0
def pk2_12_0_0_0 : Profile := ⟨HS230, ML460, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_12_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML458).getD i (fun _ => 0)
private theorem pk2_12_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 0) i k = pk2_12_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_seedLimit_eq : pk2_12_0_0_0.seedLimit = (758722992774542514354093 / 528775850400200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0.history pk2_12_0_0_0_seedTab pk2_12_0_0_0_seedRun]; decide +kernel
private def pk2_12_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML459).getD i (fun _ => 0)
private theorem pk2_12_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 2) i k = pk2_12_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 2) pk2_12_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_pointLimit_eq : pk2_12_0_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 2) (fun _ => pk2_12_0_0_0.initialMass) pk2_12_0_0_0_pointTab pk2_12_0_0_0_pointRun]; decide +kernel
theorem pk2_12_0_0_0_valid : pk2_12_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_0_0_0 W153 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_0_0_0

section Prof_pk2_12_12_0_0
def pk2_12_12_0_0 : Profile := ⟨HS231, ML463, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_12_12_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML461).getD i (fun _ => 0)
private theorem pk2_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 0) i k = pk2_12_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_seedLimit_eq : pk2_12_12_0_0.seedLimit = (1089816587150952087506039 / 831831688560600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0.history pk2_12_12_0_0_seedTab pk2_12_12_0_0_seedRun]; decide +kernel
private def pk2_12_12_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML462).getD i (fun _ => 0)
private theorem pk2_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 2) i k = pk2_12_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 2) pk2_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_pointLimit_eq : pk2_12_12_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 2) (fun _ => pk2_12_12_0_0.initialMass) pk2_12_12_0_0_pointTab pk2_12_12_0_0_pointRun]; decide +kernel
theorem pk2_12_12_0_0_valid : pk2_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_0_0 W154 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_0_0

section Prof_pk2_12_12_12_0
def pk2_12_12_12_0 : Profile := ⟨HS232, ML466, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk2_12_12_12_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML464).getD i (fun _ => 0)
private theorem pk2_12_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 0) i k = pk2_12_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_seedLimit_eq : pk2_12_12_12_0.seedLimit = (3911450570112109674233 / 3395231381880 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0.history pk2_12_12_12_0_seedTab pk2_12_12_12_0_seedRun]; decide +kernel
private def pk2_12_12_12_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML465).getD i (fun _ => 0)
private theorem pk2_12_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 2) i k = pk2_12_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 2) pk2_12_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_pointLimit_eq : pk2_12_12_12_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 2) (fun _ => pk2_12_12_12_0.initialMass) pk2_12_12_12_0_pointTab pk2_12_12_12_0_pointRun]; decide +kernel
theorem pk2_12_12_12_0_valid : pk2_12_12_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_12_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_12_0

section Prof_pk2_12_4_4_0
def pk2_12_4_4_0 : Profile := ⟨HS233, ML469, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_12_4_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML467).getD i (fun _ => 0)
private theorem pk2_12_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 0) i k = pk2_12_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_seedLimit_eq : pk2_12_4_4_0.seedLimit = (17206909738358218421739901 / 14276947960805400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0.history pk2_12_4_4_0_seedTab pk2_12_4_4_0_seedRun]; decide +kernel
private def pk2_12_4_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML468).getD i (fun _ => 0)
private theorem pk2_12_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 2) i k = pk2_12_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 2) pk2_12_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_pointLimit_eq : pk2_12_4_4_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 2) (fun _ => pk2_12_4_4_0.initialMass) pk2_12_4_4_0_pointTab pk2_12_4_4_0_pointRun]; decide +kernel
theorem pk2_12_4_4_0_valid : pk2_12_4_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_4_4_0 W155 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_4_4_0

section Prof_pk2_12_8_8_0
def pk2_12_8_8_0 : Profile := ⟨HS234, ML472, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk2_12_8_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML470).getD i (fun _ => 0)
private theorem pk2_12_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 0) i k = pk2_12_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_seedLimit_eq : pk2_12_8_8_0.seedLimit = (43059773481863251270541 / 31122954333900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0.history pk2_12_8_8_0_seedTab pk2_12_8_8_0_seedRun]; decide +kernel
private def pk2_12_8_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML471).getD i (fun _ => 0)
private theorem pk2_12_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 2) i k = pk2_12_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 2) pk2_12_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_pointLimit_eq : pk2_12_8_8_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 2) (fun _ => pk2_12_8_8_0.initialMass) pk2_12_8_8_0_pointTab pk2_12_8_8_0_pointRun]; decide +kernel
theorem pk2_12_8_8_0_valid : pk2_12_8_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_8_8_0 W156 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_8_8_0

section Prof_pk2_13_0_0_0
def pk2_13_0_0_0 : Profile := ⟨HS235, ML473, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML458).getD i (fun _ => 0)
private theorem pk2_13_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 0) i k = pk2_13_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_seedLimit_eq : pk2_13_0_0_0.seedLimit = (753657721997354902506093 / 528775850400200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0.history pk2_13_0_0_0_seedTab pk2_13_0_0_0_seedRun]; decide +kernel
private def pk2_13_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML459).getD i (fun _ => 0)
private theorem pk2_13_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 2) i k = pk2_13_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 2) pk2_13_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_pointLimit_eq : pk2_13_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 2) (fun _ => pk2_13_0_0_0.initialMass) pk2_13_0_0_0_pointTab pk2_13_0_0_0_pointRun]; decide +kernel
theorem pk2_13_0_0_0_valid : pk2_13_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_0_0_0 W153 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_0_0_0

section Prof_pk2_13_12_8_0
def pk2_13_12_8_0 : Profile := ⟨HS236, ML476, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk2_13_12_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML474).getD i (fun _ => 0)
private theorem pk2_13_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 0) i k = pk2_13_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_seedLimit_eq : pk2_13_12_8_0.seedLimit = (10769243262360404727949 / 8488078454700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0.history pk2_13_12_8_0_seedTab pk2_13_12_8_0_seedRun]; decide +kernel
private def pk2_13_12_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML475).getD i (fun _ => 0)
private theorem pk2_13_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 2) i k = pk2_13_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 2) pk2_13_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_pointLimit_eq : pk2_13_12_8_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 2) (fun _ => pk2_13_12_8_0.initialMass) pk2_13_12_8_0_pointTab pk2_13_12_8_0_pointRun]; decide +kernel
theorem pk2_13_12_8_0_valid : pk2_13_12_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_12_8_0 W157 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_12_8_0

section Prof_pk2_13_13_0_0
def pk2_13_13_0_0 : Profile := ⟨HS237, ML477, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_13_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML461).getD i (fun _ => 0)
private theorem pk2_13_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 0) i k = pk2_13_13_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_seedLimit_eq : pk2_13_13_0_0.seedLimit = (1074951402179738215811639 / 831831688560600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0.history pk2_13_13_0_0_seedTab pk2_13_13_0_0_seedRun]; decide +kernel
private def pk2_13_13_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML462).getD i (fun _ => 0)
private theorem pk2_13_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 2) i k = pk2_13_13_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 2) pk2_13_13_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_pointLimit_eq : pk2_13_13_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 2) (fun _ => pk2_13_13_0_0.initialMass) pk2_13_13_0_0_pointTab pk2_13_13_0_0_pointRun]; decide +kernel
theorem pk2_13_13_0_0_valid : pk2_13_13_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_0_0 W158 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_0_0

section Prof_pk2_13_13_12_0
def pk2_13_13_12_0 : Profile := ⟨HS238, ML478, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk2_13_13_12_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML464).getD i (fun _ => 0)
private theorem pk2_13_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 0) i k = pk2_13_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_seedLimit_eq : pk2_13_13_12_0.seedLimit = (3850776345739808157113 / 3395231381880 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0.history pk2_13_13_12_0_seedTab pk2_13_13_12_0_seedRun]; decide +kernel
private def pk2_13_13_12_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML465).getD i (fun _ => 0)
private theorem pk2_13_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 2) i k = pk2_13_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 2) pk2_13_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_pointLimit_eq : pk2_13_13_12_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 2) (fun _ => pk2_13_13_12_0.initialMass) pk2_13_13_12_0_pointTab pk2_13_13_12_0_pointRun]; decide +kernel
theorem pk2_13_13_12_0_valid : pk2_13_13_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_12_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_12_0

section Prof_pk2_13_13_5_0
def pk2_13_13_5_0 : Profile := ⟨HS239, ML481, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_13_5_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML479).getD i (fun _ => 0)
private theorem pk2_13_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 0) i k = pk2_13_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_seedLimit_eq : pk2_13_13_5_0.seedLimit = (967623573025761310396789 / 831831688560600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0.history pk2_13_13_5_0_seedTab pk2_13_13_5_0_seedRun]; decide +kernel
private def pk2_13_13_5_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML480).getD i (fun _ => 0)
private theorem pk2_13_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 2) i k = pk2_13_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 2) pk2_13_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_pointLimit_eq : pk2_13_13_5_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 2) (fun _ => pk2_13_13_5_0.initialMass) pk2_13_13_5_0_pointTab pk2_13_13_5_0_pointRun]; decide +kernel
theorem pk2_13_13_5_0_valid : pk2_13_13_5_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_5_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_5_0

section Prof_pk2_13_13_9_0
def pk2_13_13_9_0 : Profile := ⟨HS240, ML482, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk2_13_13_9_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML474).getD i (fun _ => 0)
private theorem pk2_13_13_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 0) i k = pk2_13_13_9_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_seedLimit_eq : pk2_13_13_9_0.seedLimit = (10670845178921981159149 / 8488078454700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0.history pk2_13_13_9_0_seedTab pk2_13_13_9_0_seedRun]; decide +kernel
private def pk2_13_13_9_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML475).getD i (fun _ => 0)
private theorem pk2_13_13_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 2) i k = pk2_13_13_9_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 2) pk2_13_13_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_pointLimit_eq : pk2_13_13_9_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 2) (fun _ => pk2_13_13_9_0.initialMass) pk2_13_13_9_0_pointTab pk2_13_13_9_0_pointRun]; decide +kernel
theorem pk2_13_13_9_0_valid : pk2_13_13_9_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_9_0 W157 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_9_0

section Prof_pk2_13_1_0_0
def pk2_13_1_0_0 : Profile := ⟨HS241, ML483, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML458).getD i (fun _ => 0)
private theorem pk2_13_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 0) i k = pk2_13_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_seedLimit_eq : pk2_13_1_0_0.seedLimit = (749273544126930370669293 / 528775850400200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0.history pk2_13_1_0_0_seedTab pk2_13_1_0_0_seedRun]; decide +kernel
private def pk2_13_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML459).getD i (fun _ => 0)
private theorem pk2_13_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 2) i k = pk2_13_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 2) pk2_13_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_pointLimit_eq : pk2_13_1_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 2) (fun _ => pk2_13_1_0_0.initialMass) pk2_13_1_0_0_pointTab pk2_13_1_0_0_pointRun]; decide +kernel
theorem pk2_13_1_0_0_valid : pk2_13_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_1_0_0 W153 (by decide +kernel)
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
def pk2_13_4_4_0 : Profile := ⟨HS242, ML484, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_4_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML467).getD i (fun _ => 0)
private theorem pk2_13_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 0) i k = pk2_13_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_seedLimit_eq : pk2_13_4_4_0.seedLimit = (17070147427374152901843901 / 14276947960805400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0.history pk2_13_4_4_0_seedTab pk2_13_4_4_0_seedRun]; decide +kernel
private def pk2_13_4_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML468).getD i (fun _ => 0)
private theorem pk2_13_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 2) i k = pk2_13_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 2) pk2_13_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_pointLimit_eq : pk2_13_4_4_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 2) (fun _ => pk2_13_4_4_0.initialMass) pk2_13_4_4_0_pointTab pk2_13_4_4_0_pointRun]; decide +kernel
theorem pk2_13_4_4_0_valid : pk2_13_4_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_4_4_0 W155 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_4_4_0

section Prof_pk2_13_5_0_0
def pk2_13_5_0_0 : Profile := ⟨HS243, ML487, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_5_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML485).getD i (fun _ => 0)
private theorem pk2_13_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 0) i k = pk2_13_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_seedLimit_eq : pk2_13_5_0_0.seedLimit = (18746737857530613794915951 / 14276947960805400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0.history pk2_13_5_0_0_seedTab pk2_13_5_0_0_seedRun]; decide +kernel
private def pk2_13_5_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML486).getD i (fun _ => 0)
private theorem pk2_13_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 2) i k = pk2_13_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 2) pk2_13_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_pointLimit_eq : pk2_13_5_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 2) (fun _ => pk2_13_5_0_0.initialMass) pk2_13_5_0_0_pointTab pk2_13_5_0_0_pointRun]; decide +kernel
theorem pk2_13_5_0_0_valid : pk2_13_5_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_0_0 W159 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_0_0

section Prof_pk2_13_5_4_0
def pk2_13_5_4_0 : Profile := ⟨HS244, ML488, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_5_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML467).getD i (fun _ => 0)
private theorem pk2_13_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 0) i k = pk2_13_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_seedLimit_eq : pk2_13_5_4_0.seedLimit = (16951774624872690542250301 / 14276947960805400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0.history pk2_13_5_4_0_seedTab pk2_13_5_4_0_seedRun]; decide +kernel
private def pk2_13_5_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML468).getD i (fun _ => 0)
private theorem pk2_13_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 2) i k = pk2_13_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 2) pk2_13_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_pointLimit_eq : pk2_13_5_4_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 2) (fun _ => pk2_13_5_4_0.initialMass) pk2_13_5_4_0_pointTab pk2_13_5_4_0_pointRun]; decide +kernel
theorem pk2_13_5_4_0_valid : pk2_13_5_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_4_0 W155 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_4_0

section Prof_pk2_13_8_0_0
def pk2_13_8_0_0 : Profile := ⟨HS245, ML491, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML489).getD i (fun _ => 0)
private theorem pk2_13_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 0) i k = pk2_13_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_seedLimit_eq : pk2_13_8_0_0.seedLimit = (43270055067453221454277 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0.history pk2_13_8_0_0_seedTab pk2_13_8_0_0_seedRun]; decide +kernel
private def pk2_13_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML490).getD i (fun _ => 0)
private theorem pk2_13_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 2) i k = pk2_13_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 2) pk2_13_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_pointLimit_eq : pk2_13_8_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 2) (fun _ => pk2_13_8_0_0.initialMass) pk2_13_8_0_0_pointTab pk2_13_8_0_0_pointRun]; decide +kernel
theorem pk2_13_8_0_0_valid : pk2_13_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_0_0 W160 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_0_0

section Prof_pk2_13_8_8_0
def pk2_13_8_8_0 : Profile := ⟨HS246, ML492, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk2_13_8_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML470).getD i (fun _ => 0)
private theorem pk2_13_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 0) i k = pk2_13_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_seedLimit_eq : pk2_13_8_8_0.seedLimit = (42761639232789783034541 / 31122954333900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0.history pk2_13_8_8_0_seedTab pk2_13_8_8_0_seedRun]; decide +kernel
private def pk2_13_8_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML471).getD i (fun _ => 0)
private theorem pk2_13_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 2) i k = pk2_13_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 2) pk2_13_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_pointLimit_eq : pk2_13_8_8_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 2) (fun _ => pk2_13_8_8_0.initialMass) pk2_13_8_8_0_pointTab pk2_13_8_8_0_pointRun]; decide +kernel
theorem pk2_13_8_8_0_valid : pk2_13_8_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_8_0 W156 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_8_0

section Prof_pk2_13_9_0_0
def pk2_13_9_0_0 : Profile := ⟨HS247, ML493, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_9_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML489).getD i (fun _ => 0)
private theorem pk2_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 0) i k = pk2_13_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_seedLimit_eq : pk2_13_9_0_0.seedLimit = (43014615453124087019077 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0.history pk2_13_9_0_0_seedTab pk2_13_9_0_0_seedRun]; decide +kernel
private def pk2_13_9_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML490).getD i (fun _ => 0)
private theorem pk2_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 2) i k = pk2_13_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 2) pk2_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_pointLimit_eq : pk2_13_9_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 2) (fun _ => pk2_13_9_0_0.initialMass) pk2_13_9_0_0_pointTab pk2_13_9_0_0_pointRun]; decide +kernel
theorem pk2_13_9_0_0_valid : pk2_13_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_0_0 W160 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_0_0

section Prof_pk2_13_9_8_0
def pk2_13_9_8_0 : Profile := ⟨HS248, ML494, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk2_13_9_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML470).getD i (fun _ => 0)
private theorem pk2_13_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 0) i k = pk2_13_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_seedLimit_eq : pk2_13_9_8_0.seedLimit = (42503593091783820696941 / 31122954333900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0.history pk2_13_9_8_0_seedTab pk2_13_9_8_0_seedRun]; decide +kernel
private def pk2_13_9_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML471).getD i (fun _ => 0)
private theorem pk2_13_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 2) i k = pk2_13_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 2) pk2_13_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_pointLimit_eq : pk2_13_9_8_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 2) (fun _ => pk2_13_9_8_0.initialMass) pk2_13_9_8_0_pointTab pk2_13_9_8_0_pointRun]; decide +kernel
theorem pk2_13_9_8_0_valid : pk2_13_9_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_8_0 W156 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_8_0

section Prof_pk2_16_16_16_0
def pk2_16_16_16_0 : Profile := ⟨HS249, ML497, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_16_16_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML495).getD i (fun _ => 0)
private theorem pk2_16_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 0) i k = pk2_16_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_seedLimit_eq : pk2_16_16_16_0.seedLimit = (5856980163179601491664663 / 3699230339868700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0.history pk2_16_16_16_0_seedTab pk2_16_16_16_0_seedRun]; decide +kernel
private def pk2_16_16_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML496).getD i (fun _ => 0)
private theorem pk2_16_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 2) i k = pk2_16_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 2) pk2_16_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_pointLimit_eq : pk2_16_16_16_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 2) (fun _ => pk2_16_16_16_0.initialMass) pk2_16_16_16_0_pointTab pk2_16_16_16_0_pointRun]; decide +kernel
theorem pk2_16_16_16_0_valid : pk2_16_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_16_16_16_0 W161 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_16_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_16_16_16_0

section Prof_pk2_20_0_0_0
def pk2_20_0_0_0 : Profile := ⟨HS250, ML500, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_20_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML498).getD i (fun _ => 0)
private theorem pk2_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 0) i k = pk2_20_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_seedLimit_eq : pk2_20_0_0_0.seedLimit = (1351615245124267568632241 / 924807584967175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0.history pk2_20_0_0_0_seedTab pk2_20_0_0_0_seedRun]; decide +kernel
private def pk2_20_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML499).getD i (fun _ => 0)
private theorem pk2_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 2) i k = pk2_20_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 2) pk2_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_pointLimit_eq : pk2_20_0_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 2) (fun _ => pk2_20_0_0_0.initialMass) pk2_20_0_0_0_pointTab pk2_20_0_0_0_pointRun]; decide +kernel
theorem pk2_20_0_0_0_valid : pk2_20_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_0_0_0 W162 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_0_0_0

section Prof_pk2_20_16_16_0
def pk2_20_16_16_0 : Profile := ⟨HS251, ML503, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_20_16_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML501).getD i (fun _ => 0)
private theorem pk2_20_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 0) i k = pk2_20_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_seedLimit_eq : pk2_20_16_16_0.seedLimit = (2161062573896931256729409 / 1479692135947480 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0.history pk2_20_16_16_0_seedTab pk2_20_16_16_0_seedRun]; decide +kernel
private def pk2_20_16_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML502).getD i (fun _ => 0)
private theorem pk2_20_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 2) i k = pk2_20_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 2) pk2_20_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_pointLimit_eq : pk2_20_16_16_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 2) (fun _ => pk2_20_16_16_0.initialMass) pk2_20_16_16_0_pointTab pk2_20_16_16_0_pointRun]; decide +kernel
theorem pk2_20_16_16_0_valid : pk2_20_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_16_16_0 W163 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_16_16_0

section Prof_pk2_20_20_0_0
def pk2_20_20_0_0 : Profile := ⟨HS252, ML506, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_20_20_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML504).getD i (fun _ => 0)
private theorem pk2_20_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 0) i k = pk2_20_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_seedLimit_eq : pk2_20_20_0_0.seedLimit = (54196945366451344024394539 / 39951687670581960 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0.history pk2_20_20_0_0_seedTab pk2_20_20_0_0_seedRun]; decide +kernel
private def pk2_20_20_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML505).getD i (fun _ => 0)
private theorem pk2_20_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 2) i k = pk2_20_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 2) pk2_20_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_pointLimit_eq : pk2_20_20_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 2) (fun _ => pk2_20_20_0_0.initialMass) pk2_20_20_0_0_pointTab pk2_20_20_0_0_pointRun]; decide +kernel
theorem pk2_20_20_0_0_valid : pk2_20_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_0_0 W164 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_0_0

section Prof_pk2_20_20_16_0
def pk2_20_20_16_0 : Profile := ⟨HS253, ML509, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_20_20_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML507).getD i (fun _ => 0)
private theorem pk2_20_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 0) i k = pk2_20_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_seedLimit_eq : pk2_20_20_16_0.seedLimit = (54196945366451344024394539 / 39951687670581960 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0.history pk2_20_20_16_0_seedTab pk2_20_20_16_0_seedRun]; decide +kernel
private def pk2_20_20_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML508).getD i (fun _ => 0)
private theorem pk2_20_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 2) i k = pk2_20_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 2) pk2_20_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_pointLimit_eq : pk2_20_20_16_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 2) (fun _ => pk2_20_20_16_0.initialMass) pk2_20_20_16_0_pointTab pk2_20_20_16_0_pointRun]; decide +kernel
theorem pk2_20_20_16_0_valid : pk2_20_20_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_16_0 W165 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_16_0

section Prof_pk2_20_20_4_0
def pk2_20_20_4_0 : Profile := ⟨HS254, ML512, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_20_20_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML510).getD i (fun _ => 0)
private theorem pk2_20_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 0) i k = pk2_20_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_seedLimit_eq : pk2_20_20_4_0.seedLimit = (49261807846531236837129017 / 39951687670581960 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0.history pk2_20_20_4_0_seedTab pk2_20_20_4_0_seedRun]; decide +kernel
private def pk2_20_20_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML511).getD i (fun _ => 0)
private theorem pk2_20_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 2) i k = pk2_20_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 2) pk2_20_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_pointLimit_eq : pk2_20_20_4_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 2) (fun _ => pk2_20_20_4_0.initialMass) pk2_20_20_4_0_pointTab pk2_20_20_4_0_pointRun]; decide +kernel
theorem pk2_20_20_4_0_valid : pk2_20_20_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_4_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_4_0

section Prof_pk2_20_4_0_0
def pk2_20_4_0_0 : Profile := ⟨HS255, ML515, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_20_4_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML513).getD i (fun _ => 0)
private theorem pk2_20_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 0) i k = pk2_20_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_seedLimit_eq : pk2_20_4_0_0.seedLimit = (33898771537876599411008317 / 24969804794113725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0.history pk2_20_4_0_0_seedTab pk2_20_4_0_0_seedRun]; decide +kernel
private def pk2_20_4_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML514).getD i (fun _ => 0)
private theorem pk2_20_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 2) i k = pk2_20_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 2) pk2_20_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_pointLimit_eq : pk2_20_4_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 2) (fun _ => pk2_20_4_0_0.initialMass) pk2_20_4_0_0_pointTab pk2_20_4_0_0_pointRun]; decide +kernel
theorem pk2_20_4_0_0_valid : pk2_20_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_0_0 W166 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_0_0

section Prof_pk2_20_4_4_0
def pk2_20_4_4_0 : Profile := ⟨HS256, ML518, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_20_4_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML516).getD i (fun _ => 0)
private theorem pk2_20_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 0) i k = pk2_20_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_seedLimit_eq : pk2_20_4_4_0.seedLimit = (123257242351706129675869463 / 99879219176454900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0.history pk2_20_4_4_0_seedTab pk2_20_4_4_0_seedRun]; decide +kernel
private def pk2_20_4_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML517).getD i (fun _ => 0)
private theorem pk2_20_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 2) i k = pk2_20_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 2) pk2_20_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_pointLimit_eq : pk2_20_4_4_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 2) (fun _ => pk2_20_4_4_0.initialMass) pk2_20_4_4_0_pointTab pk2_20_4_4_0_pointRun]; decide +kernel
theorem pk2_20_4_4_0_valid : pk2_20_4_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_4_0 W167 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_4_0

section Prof_pk2_21_0_0_0
def pk2_21_0_0_0 : Profile := ⟨HS257, ML519, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_21_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML498).getD i (fun _ => 0)
private theorem pk2_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 0) i k = pk2_21_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_seedLimit_eq : pk2_21_0_0_0.seedLimit = (1342756291314046607185241 / 924807584967175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0.history pk2_21_0_0_0_seedTab pk2_21_0_0_0_seedRun]; decide +kernel
private def pk2_21_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML499).getD i (fun _ => 0)
private theorem pk2_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 2) i k = pk2_21_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 2) pk2_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_pointLimit_eq : pk2_21_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 2) (fun _ => pk2_21_0_0_0.initialMass) pk2_21_0_0_0_pointTab pk2_21_0_0_0_pointRun]; decide +kernel
theorem pk2_21_0_0_0_valid : pk2_21_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_0_0_0 W162 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_0_0_0

section Prof_pk2_21_16_0_0
def pk2_21_16_0_0 : Profile := ⟨HS258, ML522, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_21_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML520).getD i (fun _ => 0)
private theorem pk2_21_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 0) i k = pk2_21_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_seedLimit_eq : pk2_21_16_0_0.seedLimit = (2146888247800577718414209 / 1479692135947480 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0.history pk2_21_16_0_0_seedTab pk2_21_16_0_0_seedRun]; decide +kernel
private def pk2_21_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML521).getD i (fun _ => 0)
private theorem pk2_21_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 2) i k = pk2_21_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 2) pk2_21_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_pointLimit_eq : pk2_21_16_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 2) (fun _ => pk2_21_16_0_0.initialMass) pk2_21_16_0_0_pointTab pk2_21_16_0_0_pointRun]; decide +kernel
theorem pk2_21_16_0_0_valid : pk2_21_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_16_0_0 W168 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_16_0_0

section Prof_pk2_21_17_0_0
def pk2_21_17_0_0 : Profile := ⟨HS259, ML523, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_21_17_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML520).getD i (fun _ => 0)
private theorem pk2_21_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 0) i k = pk2_21_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_seedLimit_eq : pk2_21_17_0_0.seedLimit = (2134619848038084147397889 / 1479692135947480 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0.history pk2_21_17_0_0_seedTab pk2_21_17_0_0_seedRun]; decide +kernel
private def pk2_21_17_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML521).getD i (fun _ => 0)
private theorem pk2_21_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 2) i k = pk2_21_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 2) pk2_21_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_pointLimit_eq : pk2_21_17_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 2) (fun _ => pk2_21_17_0_0.initialMass) pk2_21_17_0_0_pointTab pk2_21_17_0_0_pointRun]; decide +kernel
theorem pk2_21_17_0_0_valid : pk2_21_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_0_0 W168 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_0_0

section Prof_pk2_21_17_16_0
def pk2_21_17_16_0 : Profile := ⟨HS260, ML524, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_21_17_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML501).getD i (fun _ => 0)
private theorem pk2_21_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 0) i k = pk2_21_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_seedLimit_eq : pk2_21_17_16_0.seedLimit = (2134619848038084147397889 / 1479692135947480 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0.history pk2_21_17_16_0_seedTab pk2_21_17_16_0_seedRun]; decide +kernel
private def pk2_21_17_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML502).getD i (fun _ => 0)
private theorem pk2_21_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 2) i k = pk2_21_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 2) pk2_21_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_pointLimit_eq : pk2_21_17_16_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 2) (fun _ => pk2_21_17_16_0.initialMass) pk2_21_17_16_0_pointTab pk2_21_17_16_0_pointRun]; decide +kernel
theorem pk2_21_17_16_0_valid : pk2_21_17_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_16_0 W163 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_16_0

section Prof_pk2_21_1_0_0
def pk2_21_1_0_0 : Profile := ⟨HS261, ML525, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_21_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML498).getD i (fun _ => 0)
private theorem pk2_21_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 0) i k = pk2_21_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_seedLimit_eq : pk2_21_1_0_0.seedLimit = (1335088541462488125300041 / 924807584967175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0.history pk2_21_1_0_0_seedTab pk2_21_1_0_0_seedRun]; decide +kernel
private def pk2_21_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML499).getD i (fun _ => 0)
private theorem pk2_21_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 2) i k = pk2_21_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 2) pk2_21_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_pointLimit_eq : pk2_21_1_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 2) (fun _ => pk2_21_1_0_0.initialMass) pk2_21_1_0_0_pointTab pk2_21_1_0_0_pointRun]; decide +kernel
theorem pk2_21_1_0_0_valid : pk2_21_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_1_0_0 W162 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_1_0_0

section Prof_pk2_21_20_0_0
def pk2_21_20_0_0 : Profile := ⟨HS262, ML526, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_21_20_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML504).getD i (fun _ => 0)
private theorem pk2_21_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 0) i k = pk2_21_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_seedLimit_eq : pk2_21_20_0_0.seedLimit = (53814238561849798489884139 / 39951687670581960 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0.history pk2_21_20_0_0_seedTab pk2_21_20_0_0_seedRun]; decide +kernel
private def pk2_21_20_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML505).getD i (fun _ => 0)
private theorem pk2_21_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 2) i k = pk2_21_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 2) pk2_21_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_pointLimit_eq : pk2_21_20_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 2) (fun _ => pk2_21_20_0_0.initialMass) pk2_21_20_0_0_pointTab pk2_21_20_0_0_pointRun]; decide +kernel
theorem pk2_21_20_0_0_valid : pk2_21_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_0_0 W169 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_0_0

section Prof_pk2_21_20_16_0
def pk2_21_20_16_0 : Profile := ⟨HS263, ML527, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_21_20_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML507).getD i (fun _ => 0)
private theorem pk2_21_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 0) i k = pk2_21_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_seedLimit_eq : pk2_21_20_16_0.seedLimit = (53814238561849798489884139 / 39951687670581960 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0.history pk2_21_20_16_0_seedTab pk2_21_20_16_0_seedRun]; decide +kernel
private def pk2_21_20_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML508).getD i (fun _ => 0)
private theorem pk2_21_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 2) i k = pk2_21_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 2) pk2_21_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_pointLimit_eq : pk2_21_20_16_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 2) (fun _ => pk2_21_20_16_0.initialMass) pk2_21_20_16_0_pointTab pk2_21_20_16_0_pointRun]; decide +kernel
theorem pk2_21_20_16_0_valid : pk2_21_20_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_16_0 W170 (by decide +kernel)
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![55746851608,0,0,519302301],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![135070348947,0,0,41903717],
![0,0,0,0],
![78472739839,22843986832,0,124697085],
![0,0,0,0],
![0,0,0,449419583],
![570619178338,51604961984,3485308277,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,304844918544,0,1876179484],
![3492077870854,113311788100,64169683073,0],
![43752279099431,0,0,58994450],
![0,908288370303,42868931418,0],
![21292518956819,0,27964558804,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746272829,93947900422,26445332379,461889058]
  | some i => match i.val with
    | 1 => ![440665661627,124047654368,18206944797,406538938]
    | 3 => ![415912303649,124047654368,18206944797,431395399]
    | 4 => ![415912303649,124047654368,18206944797,431395399]
    | 5 => ![757384665302,89978698493,18176924328,812988559]
    | 7 => ![984405245844,89853694246,18176924328,812988559]
    | 9 => ![731604019652,90075337608,18201177480,812988559]
    | 10 => ![829017112000,91996718861,20550181926,666693111]
    | 12 => ![689842504589,89970290663,20130394157,690043909]
    | 13 => ![1058353946655,89853694246,18176924328,812988559]
    | 15 => ![856620841572,89853694246,18176924328,812988559]
    | 16 => ![666332000848,92019717217,18176924328,812988559]
    | 17 => ![835597681907,90011115786,18176924328,812988559]
    | 18 => ![683501251989,90523085584,20689266412,660922419]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123991071781,18197678727,135946600,2863447,100334165,3946940,[61257872,61257872,61257872,61257872,61257872,67478977,67478977,53275960,75864421,75864421,62445033,75623200,136839670,136839670,136839670,136839670,75623200,75623200,75623200,75623200,60738826,103705392,101170876,154422962,174072210],[6584855,6584855,6584855,6584855,6584855,5962657,5962657,7602357,5280056,5280056,6456640,5296742,2843834,2843834,2843834,2843834,5296742,5296742,5296742,5296742,6644697,3804426,3911569,2497384,2186703]⟩,
⟨66736,123991071781,18197678727,128310011,3036123,94698049,4185199,[58203236,58203236,58203236,58203236,58203236,64833846,64833846,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,101170876,154348225,174072210],[6939331,6939331,6939331,6939331,6939331,6211394,6211394,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3911569,2498629,2186703]⟩,
⟨66736,123991071781,18197678727,128310011,3036123,94698049,4185199,[58203236,58203236,58203236,58203236,58203236,64833847,64833847,51418412,73219290,73219290,61237961,74161393,134194540,134194540,134194540,134194540,74161393,74161393,74161393,74161393,60353500,103358206,101170876,154348225,174072210],[6939331,6939331,6939331,6939331,6939331,6211394,6211394,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3911569,2498629,2186703]⟩,
⟨53888,89937441756,17419284519,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,91163937,91163937,72859649,103751393,103751393,75170896,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64801225,104117601,101170876,155210900,174072210],[4247622,4247622,4247622,4247622,4247622,4363702,4363702,5507751,3802481,3802481,5328031,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6214743,3788356,3911569,2484263,2186703]⟩,
⟨49888,89812493742,15239754978,0,0,0,0,[121476764,121476764,121476764,121476764,121476764,89292033,89292034,89895557,122759093,122759093,86241160,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,68335117,104082791,101170876,155896330,174072210],[3227450,3227450,3227450,3227450,3227450,4458250,4458250,4427767,3191545,3191545,4618860,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5884946,3789566,3911569,2472848,2186703]⟩,
⟨53272,90034037398,18191957015,0,0,0,0,[90280799,90280799,90280799,90280799,90280799,92611081,92611082,70925037,100996525,100996525,73913747,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64399913,104117601,101170876,155133062,174072210],[4408309,4408309,4408309,4408309,4408309,4290609,4290609,5661758,3918939,3918939,5423838,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6255943,3788356,3911569,2485559,2186703]⟩,
⟨58946,91954554322,20539891112,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,103020427,103020427,78235023,111405870,111405870,78663919,86322514,162146343,162146343,162146343,162146343,86322514,86322514,86322514,86322514,65916281,106964169,103936882,155427175,174072210],[3863766,3863766,3863766,3863766,3863766,3833381,3833381,5116069,3534939,3534939,5086401,4614021,2368765,2368765,2368765,2368765,4614021,4614021,4614021,4614021,6104502,3689379,3794640,2480661,2186703]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[85127338,85127338,85127338,85127338,85127338,88148495,88148496,67791176,96533939,96533939,71877303,84910107,157509189,157509189,157509189,157509189,84910107,84910107,84910107,84910107,63749832,103936882,103473852,155006973,174072210],[4685105,4685105,4685105,4685105,4685105,4516009,4516009,5934319,4107589,4107589,5585952,4698025,2445989,2445989,2445989,2445989,4698025,4698025,4698025,4698025,6322684,3794640,3814214,2487659,2186703]⟩,
⟨46746,89812493742,13168770468,0,0,0,0,[130602161,130602161,130602161,130602161,130602161,89292034,89292034,95444785,122759093,122759093,89847157,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,69486237,104082791,101170876,156119599,174072210],[2980812,2980812,2980812,2980812,2980812,4458250,4458250,4153632,3191545,3191545,4430211,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5780459,3789566,3911569,2469130,2186703]⟩,
⟨49416,89812493742,15047726493,0,0,0,0,[105708013,105708013,105708013,105708013,105708013,89292034,89292034,80306451,114355562,114355562,80009973,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66345974,104082791,101170876,155510518,174072210],[3733056,3733056,3733056,3733056,3733056,4458250,4458250,4972778,3432377,3432377,4993287,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6065499,3789566,3911569,2479273,2186703]⟩,
⟨48940,90661880330,15344307010,0,0,0,0,[82226155,82226155,82226155,82226155,82226155,85636245,85636245,66026943,94021689,94021689,70730870,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,63383863,104117601,101170876,154935990,174072210],[4857656,4857656,4857656,4857656,4857656,4654838,4654838,6094457,4219361,4219361,5677215,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6360256,3788356,3911569,2488841,2186703]⟩,
⟨54848,89969844467,17972730659,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,91649377,91649378,78728841,112109062,112109062,78984811,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,66018718,104117601,101170876,155447044,174072210],[3829438,3829438,3829438,3829438,3829438,4339183,4339183,5081910,3510489,3510489,5064203,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6095204,3788356,3911569,2480330,2186703]⟩,
⟨50132,89736163545,15266405801,0,0,0,0,[84344815,84344815,84344815,84344815,84344815,87470877,87470877,67315318,95856321,95856321,71568081,86671542,156831571,156831571,156831571,156831571,86671542,86671542,86671542,86671542,63651121,103936882,104132603,154987827,174072210],[4731647,4731647,4731647,4731647,4731647,4550234,4550234,5977512,4136234,4136234,5610568,4593263,2457273,2457273,2457273,2457273,4593263,4593263,4593263,4593263,6332818,3794640,3787834,2487977,2186703]⟩,
⟨63174,93904858148,26432328163,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,115173299,115173299,86769405,123558743,123558743,84209726,101981033,184533992,184533992,184533992,184533992,101981033,101981033,101981033,101981033,67686635,109965498,110882785,155770551,174072210],[3371389,3371389,3371389,3371389,3371389,3403943,3403943,4587442,3169156,3169156,4739681,3877320,2060343,2060343,2060343,2060343,3877320,3877320,3877320,3877320,5943808,3585021,3553127,2474943,2186703]⟩]
private theorem success : checkAll pk1_30_30_14_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_14_0 lg mn ≤ 105073084964108359 := by decide +kernel
theorem cert : Cert pk1_30_30_14_0 ![5000000000000,1490000000000,0,0] 105073084964108359 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_14_0 105073084964108359 ≤ 107545728518538774 := by decide +kernel
end pk1_30_30_14_0_v

namespace pk1_30_30_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,39971203],
![228790756897,0,0,0],
![0,0,0,0],
![0,0,0,2898047],
![0,0,0,0],
![0,0,0,0],
![961047699770,25364264746,0,0],
![1875556269,59625682711,8167645578,500553686],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2273326796462,255095254202,0,530586268],
![4094530840597,145719464627,68965396787,1195433372],
![40800751580979,0,0,78871824],
![0,902115226520,51455748561,0],
![20480908256915,2636475509,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029074998,113676833909,29337606378,382307490]
  | some i => match i.val with
    | 1 => ![440665677613,124599244967,18082460676,406538938]
    | 3 => ![415912314698,125476238156,18082460676,432250768]
    | 4 => ![415912314698,125476238156,18082460676,432250768]
    | 5 => ![1072235787512,102751462655,18052440235,626045929]
    | 7 => ![1234465927128,102751462655,18052440235,626045929]
    | 9 => ![1068997225972,102876099305,18052440235,626045929]
    | 10 => ![1173516848109,103162628251,18079069658,626045929]
    | 12 => ![998784815438,102751462655,18781723301,605054556]
    | 13 => ![1370374225596,102751462655,18052440235,626045929]
    | 15 => ![1109179169877,102751462655,18052440235,626045929]
    | 16 => ![1122958126432,103366460719,18052440235,626045929]
    | 17 => ![1198454566871,102829275506,18052440235,626045929]
    | 18 => ![1138330789908,103506153648,22820415478,511422133]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,75466498,75466498,69653538,75466498,75466498,92126086,84348781,153603424,153603424,153603424,153603424,84348781,84348781,84348781,84348781,64796372,115463910,112196064,148117535,167105505],[5986083,5986083,5986083,5986083,5986083,5307582,5307582,5765273,5307582,5307582,4315105,4731411,2511032,2511032,2511032,2511032,4731411,4731411,4731411,4731411,6215241,3395806,3507463,2602390,2286179]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841801,64841801,64841801,64841801,64841801,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,104400062,104400062,97630684,104400062,104400062,110306180,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,70599892,115463911,112196064,149243179,167105505],[3831998,3831998,3831998,3831998,3831998,3778535,3778535,4061226,3778535,3778535,3573176,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5687642,3395806,3507463,2583645,2286179]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210,118645210,118645210,118645210,118645210,104400062,104400062,109804656,104400062,104400062,118217065,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,73125235,115463910,112196064,149732991,167105505],[3306732,3306732,3306732,3306732,3306732,3778535,3778535,3590614,3778535,3778535,3318720,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5486609,3395806,3507463,2575488,2286179]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905,102741905,102741905,102741905,102741905,105515182,105515183,97387662,105515183,105515183,110148260,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,70549480,115463911,112196064,149233401,167105505],[3845156,3845156,3845156,3845156,3845156,3739761,3739761,4071499,3739761,3739761,3578667,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5691655,3395806,3507463,2583807,2286179]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,108078747,108078748,105230963,108078748,108078748,115244990,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72176477,115463911,112196064,149548971,167105505],[3486904,3486904,3486904,3486904,3486904,3650625,3650625,3749644,3650625,3650625,3401936,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5562136,3395806,3507463,2578552,2286179]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731,95993731,95993731,95993731,95993731,99806624,99806624,92118817,99806624,99806624,106724462,95976096,177943551,177943551,177943551,177943551,95976096,95976096,95976096,95976096,69456522,115463910,113055681,149021412,167105505],[4130426,4130426,4130426,4130426,4130426,3969241,3969241,4315473,3969241,3969241,3697714,4131171,2139944,2139944,2139944,2139944,4131171,4131171,4131171,4131171,5783156,3395806,3477574,2587338,2286179]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428,131707428,131707428,131707428,131707428,104400062,104400062,120003385,104400062,104400062,124844398,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,75240837,115463910,112196064,150143331,167105505],[2956540,2956540,2956540,2956540,2956540,3778535,3778535,3268704,3778535,3778535,3133158,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5323192,3395806,3507463,2568654,2286179]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,104400062,104400062,100402980,104400062,104400062,112107673,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,71174971,115463910,112196064,149354720,167105505],[3701908,3701908,3701908,3701908,3701908,3778535,3778535,3944031,3778535,3778535,3510537,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5641862,3395806,3507463,2581787,2286179]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138,107928138,107928138,107928138,107928138,109902430,109902430,101436972,109902430,109902430,112779581,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,71389460,115463911,112196064,149396322,167105505],[3655861,3655861,3655861,3655861,3655861,3587214,3587214,3900320,3587214,3587214,3487174,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5624787,3395806,3507463,2581094,2286179]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105096251,105096252,107102304,105096252,105096252,116461024,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72564664,115463910,112196064,149624264,167105505],[3403640,3403640,3403640,3403640,3403640,3754328,3754328,3684576,3754328,3754328,3367888,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5531234,3395806,3507463,2577298,2286179]⟩,
⟨50132,103458811614,12273380846,0,0,0,0,[109405579,109405579,109405579,109405579,109405579,111152258,111152258,102590530,111152258,111152258,113529185,103945026,189289184,189289184,189289184,189289184,103945026,103945026,103945026,103945026,71628752,116214157,117816558,149442735,167105505],[3604490,3604490,3604490,3604490,3604490,3543757,3543757,3851555,3543757,3543757,3461110,3794356,2002909,2002909,2002909,2002909,3794356,3794356,3794356,3794356,5605738,3374800,3329934,2580321,2286179]⟩,
⟨72374,113624916614,29323250478,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,136413246,136413246,125905739,136413246,136413246,128679863,117816680,214550172,214550172,214550172,214550172,117816680,117816680,117816680,117816680,76465209,126324936,125458923,150380809,167105505],[2790530,2790530,2790530,2790530,2790530,2853199,2853199,3103441,2853199,2853199,3025767,3329930,1742481,1742481,1742481,1742481,3329930,3329930,3329930,3329930,5238496,3091704,3115952,2564699,2286179]⟩]
private theorem success : checkAll pk1_30_30_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_16_0 lg mn ≤ 114766434542606939 := by decide +kernel
theorem cert : Cert pk1_30_30_16_0 ![5000000000000,1490000000000,0,0] 114766434542606939 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_16_0 114766434542606939 ≤ 117373922218786460 := by decide +kernel
end pk1_30_30_16_0_v

namespace pk1_30_30_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,39971203],
![228790756897,0,0,0],
![0,0,0,0],
![0,0,0,2898047],
![0,0,0,0],
![0,0,0,0],
![399708851211,39435860772,0,554305264],
![0,21712455755,6419139180,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,418489774625,0,561690927],
![3492077870854,0,60734313793,1350733468],
![0,0,0,173328117],
![41663864952020,721448361638,38584650303,0],
![20482783813182,189469915525,26604827890,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029074999,114667288692,29148185332,382307470]
  | some i => match i.val with
    | 1 => ![440665677614,124599244967,18082460676,406538938]
    | 3 => ![415912314699,124599244967,18082460676,432250768]
    | 4 => ![415912314699,124599244967,18082460676,432250768]
    | 5 => ![1072235787513,102751462655,18052440234,660570096]
    | 7 => ![1234465927129,102751462655,18052440234,660570096]
    | 9 => ![1068997225973,102876099305,18052440234,660570096]
    | 10 => ![1173516848110,103162628251,18079069658,660570096]
    | 12 => ![998784815439,102751462655,19766578146,660567210]
    | 13 => ![1376946405659,102751462655,18052440234,660570096]
    | 15 => ![1109179169878,102751462655,18052440234,660570096]
    | 16 => ![1122958126433,103366460719,18052440234,660570096]
    | 17 => ![1198454566872,102829275506,18052440234,660570096]
    | 18 => ![1134024852892,103674521299,22867788884,566325436]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,75466498,75466498,69653538,75466498,75466498,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,103358206,100432974,148117535,167105505],[5986083,5986083,5986083,5986083,5986083,5307582,5307582,5765273,5307582,5307582,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3819102,3942763,2602390,2286179]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,100432974,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,100432974,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,104400062,104400062,97630684,104400062,104400062,82933445,87986220,138276375,138276375,138276375,138276375,87986220,87986220,87986220,87986220,66542346,103358207,100432974,149243179,167105505],[3831998,3831998,3831998,3831998,3831998,3778535,3778535,4061226,3778535,3778535,4815589,4524205,2812284,2812284,2812284,2812284,4524205,4524205,4524205,4524205,6047674,3819102,3942763,2583645,2286179]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210,118645210,118645210,118645210,118645210,104400063,104400063,109804656,104400063,104400063,90844330,87986220,151466330,151466330,151466330,151466330,87986220,87986220,87986220,87986220,69067689,103358207,100432974,149732991,167105505],[3306732,3306732,3306732,3306732,3306732,3778535,3778535,3590614,3778535,3778535,4379845,4524205,2546622,2546622,2546622,2546622,4524205,4524205,4524205,4524205,5818451,3819102,3942763,2575488,2286179]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905,102741905,102741905,102741905,102741905,105515182,105515183,97387662,105515183,105515183,82775524,87986220,138013071,138013071,138013071,138013071,87986220,87986220,87986220,87986220,66491934,103358207,100432974,149233401,167105505],[3845156,3845156,3845156,3845156,3845156,3739761,3739761,4071499,3739761,3739761,4824982,4524205,2818066,2818066,2818066,2818066,4524205,4524205,4524205,4524205,6052250,3819102,3942763,2583807,2286179]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,108078747,108078748,105230963,108078748,108078748,87872255,87986220,146510938,146510938,146510938,146510938,87986220,87986220,87986220,87986220,68118931,103358207,100432974,149548971,167105505],[3486904,3486904,3486904,3486904,3486904,3650625,3650625,3749644,3650625,3650625,4529961,4524205,2631450,2631450,2631450,2631450,4524205,4524205,4524205,4524205,5904569,3819102,3942763,2578552,2286179]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731,95993731,95993731,95993731,95993731,99806624,99806624,92118817,99806624,99806624,79351726,87986220,132304513,132304513,132304513,132304513,87986220,87986220,87986220,87986220,65398976,103949432,102453865,149021412,167105505],[4130426,4130426,4130426,4130426,4130426,3969241,3969241,4315473,3969241,3969241,5038821,4524205,2943428,2943428,2943428,2943428,4524205,4524205,4524205,4524205,6153375,3794203,3857332,2587338,2286179]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428,131707428,131707428,131707428,131707428,104400063,104400063,120496567,104400063,104400063,97792142,87986221,163050538,163050538,163050538,163050538,87986221,87986220,87986220,87986220,71285596,103358207,100432974,150163174,167105505],[2956540,2956540,2956540,2956540,2956540,3778535,3778535,3254895,3778535,3778535,4054400,4524205,2353707,2353707,2353707,2353707,4524205,4524205,4524205,4524205,5633055,3819102,3942763,2568324,2286179]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,104400062,104400062,100402980,104400062,104400062,84734937,87986220,141280034,141280034,141280034,141280034,87986220,87986220,87986220,87986220,67117425,103358207,100432974,149354720,167105505],[3701908,3701908,3701908,3701908,3701908,3778535,3778535,3944031,3778535,3778535,4708444,4524205,2746323,2746323,2746323,2746323,4524205,4524205,4524205,4524205,5995475,3819102,3942763,2581787,2286179]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138,107928138,107928138,107928138,107928138,109902430,109902430,101436972,109902430,109902430,85406846,87986220,142400318,142400318,142400318,142400318,87986220,87986220,87986220,87986220,67331914,103358207,100432974,149396322,167105505],[3655861,3655861,3655861,3655861,3655861,3587214,3587214,3900320,3587214,3587214,4668481,4524205,2721721,2721721,2721721,2721721,4524205,4524205,4524205,4524205,5976006,3819102,3942763,2581094,2286179]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105096251,105096252,107102304,105096252,105096252,89088288,87986220,148538452,148538452,148538452,148538452,87986220,87986220,87986220,87986220,68507118,103358207,100432974,149624264,167105505],[3403640,3403640,3403640,3403640,3403640,3754328,3754328,3684576,3754328,3754328,4468541,4524205,2595381,2595381,2595381,2595381,4524205,4524205,4524205,4524205,5869333,3819102,3942763,2577298,2286179]⟩,
⟨50132,103627103524,12236674965,0,0,0,0,[108991740,108991740,108991740,108991740,108991740,110802175,110802175,102267413,110802175,110802175,85946482,94698049,143300063,143300063,143300063,143300063,94698049,94698049,94698049,94698049,67504179,105713113,106109308,149429735,167105505],[3618879,3618879,3618879,3618879,3618879,3555930,3555930,3865214,3555930,3555930,4636386,4185199,2701962,2701962,2701962,2701962,4185199,4185199,4185199,4185199,5960369,3732879,3719103,2580538,2286179]⟩,
⟨72374,114614925844,29133914643,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,136413246,136413246,125905739,136413246,136413246,101307127,122686606,168911134,168911134,168911134,168911134,122686606,122686606,122686606,122686606,72407663,114219232,113472560,150380809,167105505],[2790530,2790530,2790530,2790530,2790530,2853199,2853199,3103441,2853199,2853199,3905809,3193575,2256109,2256109,2256109,2256109,3193575,3193575,3193575,3193575,5543732,3437117,3463079,2564699,2286179]⟩]
private theorem success : checkAll pk1_30_30_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_24_0 lg mn ≤ 112421847877544170 := by decide +kernel
theorem cert : Cert pk1_30_30_24_0 ![5000000000000,1490000000000,0,0] 112421847877544170 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_24_0 112421847877544170 ≤ 115025419720690362 := by decide +kernel
end pk1_30_30_24_0_v

namespace pk1_30_30_26_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,39898300],
![479784449328,0,0,0],
![0,0,0,4694114],
![0,591635448,0,0],
![0,0,0,0],
![0,0,0,0],
![352566163035,60673866197,6319598800,123718358],
![0,0,0,416122361],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,418489774625,60734313793,605741706],
![3492077870855,0,0,1301682996],
![0,0,0,178327810],
![41663864952020,722129187941,38307727864,0],
![20482783813183,188789089223,26881750329,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746304328,108517819740,23637683110,461888983]
  | some i => match i.val with
    | 1 => ![440665677613,124158180373,18182001057,406538938]
    | 3 => ![415912314698,124158180373,18182001057,431587658]
    | 4 => ![415912314698,124158180373,18182001057,431587658]
    | 5 => ![757384725949,102634277536,18151980614,673311478]
    | 7 => ![1016492171382,102634277536,18151980614,673311478]
    | 9 => ![775183897269,102662533887,18151980614,673311478]
    | 10 => ![829016951058,102712847446,18178610038,673311478]
    | 12 => ![714835962575,102634277536,18151980614,673311478]
    | 13 => ![1061835676243,102634277536,18151980614,673311478]
    | 15 => ![859358344552,102634277536,18151980614,673311478]
    | 16 => ![672401135095,103143566753,18151980614,673311478]
    | 17 => ![835597411345,102643756042,18151980614,673311478]
    | 18 => ![705163828339,102634277536,20585096517,673308594]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,79299382,79299382,73191187,79299382,79299382,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,103358206,100432974,148117535,167105505],[6596965,6596965,6596965,6596965,6596965,5042442,5042442,5481358,5042442,5042442,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3819102,3942763,2602390,2286179]⟩,
⟨66736,124101548067,18172746208,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,77286811,77286811,71333638,77286811,77286811,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,100432974,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,5181662,5181662,5629231,5181662,5181662,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,124101548067,18172746208,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,77286811,77286811,71333638,77286811,77286811,63546279,76956848,105951815,105951815,105951815,105951815,76956849,76956849,76956849,76956849,60353500,103358206,100432974,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,5181662,5181662,5629231,5181662,5181662,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,102587327713,14613105306,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,100586637,100586638,92838748,100586637,100586637,77520718,87986220,129251642,129251642,129251642,129251642,87986220,87986220,87986220,87986220,64814475,103358207,100432974,148908043,167105505],[4247622,4247622,4247622,4247622,4247622,3936267,3936267,4279110,3936267,3936267,5165482,4524205,3010470,3010470,3010470,3010470,4524205,4524205,4524205,4524205,6213383,3819102,3942763,2589226,2286179]⟩,
⟨49888,102587327713,12472110987,0,0,0,0,[125436334,125436334,125436334,125436334,125436334,100586637,100586637,112282502,108644954,108644954,90155649,87986220,150318081,150318081,150318081,150318081,87986220,87986220,87986220,87986220,68847845,103358207,100432974,149690351,167105505],[3116584,3116584,3116584,3116584,3116584,3936267,3936267,3504458,3630937,3630937,4414630,4524205,2565744,2565744,2565744,2565744,4524205,4524205,4524205,4524205,5838406,3819102,3942763,2576198,2286179]⟩,
⟨53272,102615571353,15539607266,0,0,0,0,[95658604,95658604,95658604,95658604,95658604,102033781,102033781,94174423,102033781,102033781,78388666,87986220,130698786,130698786,130698786,130698786,87986220,87986220,87986220,87986220,65091544,103358207,100432974,148961783,167105505],[4144593,4144593,4144593,4144593,4144593,3875091,3875091,4211646,3875091,3875091,5105441,4524205,2978690,2978690,2978690,2978690,4524205,4524205,4524205,4524205,6184937,3819102,3942763,2588331,2286179]⟩,
⟨58946,102665862278,18169386071,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,104054573,104054574,98214122,106410615,106410615,81013741,87986220,135075619,135075619,135075619,135075619,87986220,87986220,87986220,87986220,65929531,103358207,100432974,149124318,167105505],[3863766,3863766,3863766,3863766,3863766,3790547,3790547,4036562,3708627,3708627,4929765,4524205,2882574,2882574,2882574,2882574,4524205,4524205,4524205,4524205,6103299,3819102,3942763,2585624,2286179]⟩,
⟨51784,102587327713,12995997532,0,0,0,0,[88211587,88211587,88211587,88211587,88211587,97127255,97127255,89645832,97127255,97127255,75445899,87986220,125792260,125792260,125792260,125792260,87986220,87986220,87986220,87986220,64152143,103358207,100432974,148779578,167105505],[4512822,4512822,4512822,4512822,4512822,4082507,4082507,4440380,4082507,4082507,5309007,4524205,3106619,3106619,3106619,3106619,4524205,4524205,4524205,4524205,6281381,3819102,3942763,2591365,2286179]⟩,
⟨46746,102587327713,10414640979,0,0,0,0,[131031796,131031796,131031796,131031796,131031796,100586637,100586637,115685148,108644954,108644954,92366755,87986220,154004696,154004696,154004696,154004696,87986220,87986220,87986220,87986220,69553683,103358207,100432974,149827254,167105505],[2971377,2971377,2971377,2971377,2971377,3936267,3936267,3389612,3630937,3630937,4302950,4524205,2504350,2504350,2504350,2504350,4524205,4524205,4524205,4524205,5774337,3819102,3942763,2573918,2286179]⟩,
⟨49416,102587327713,12296038749,0,0,0,0,[106045839,106045839,106045839,106045839,106045839,100586637,100586637,100490985,108644954,108644954,82493291,87986220,137542498,137542498,137542498,137542498,87986220,87986220,87986220,87986220,66401838,103358207,100432974,149215926,167105505],[3721310,3721310,3721310,3721310,3721310,3936267,3936267,3940310,3630937,3630937,4841768,4524205,2828400,2828400,2828400,2828400,4524205,4524205,4524205,4524205,6060428,3819102,3942763,2584098,2286179]⟩,
⟨48940,103096387827,12757792461,0,0,0,0,[82975087,82975087,82975087,82975087,82975087,93677145,93677145,86461474,93677145,93677145,73376641,87986220,122342150,122342150,122342150,122342150,87986220,87986220,87986220,87986220,63491586,103358207,100432974,148651457,167105505],[4813113,4813113,4813113,4813113,4813113,4236763,4236763,4605757,4236763,4236763,5466595,4524205,3203220,3203220,3203220,3203220,4524205,4524205,4524205,4524205,6349196,3819102,3942763,2593499,2286179]⟩,
⟨54848,102596801955,15159719431,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,101072077,101072078,98707940,106945645,106945645,81334634,87986220,135610649,135610649,135610649,135610649,87986220,87986220,87986220,87986220,66031967,103358207,100432974,149144186,167105505],[3829438,3829438,3829438,3829438,3829438,3915745,3915745,4015686,3690023,3690023,4910680,4524205,2870824,2870824,2870824,2870824,4524205,4524205,4524205,4524205,6094001,3819102,3942763,2585293,2286179]⟩,
⟨50132,102587327713,12463458814,0,0,0,0,[87018010,87018010,87018010,87018010,87018010,96340857,96340857,88920008,96340857,96340857,74974245,87986220,125005862,125005862,125005862,125005862,87986220,87986220,87986220,87986220,64001579,103949432,103301335,148750375,167105505],[4573108,4573108,4573108,4573108,4573108,4115751,4115751,4477041,4115751,4115751,5341634,4524205,3128637,3128637,3128637,3128637,4524205,4524205,4524205,4524205,6296838,3794203,3821506,2591851,2286179]⟩,
⟨63174,108468223218,23625941909,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,115657237,115657237,106748504,115657237,115657237,86559549,104826754,144322241,144322241,144322241,144322241,104826754,104826754,104826754,104826754,67699885,109977436,106864867,149467694,167105505],[3371389,3371389,3371389,3371389,3371389,3390393,3390393,3696878,3390393,3390393,4599923,3763698,2679515,2679515,2679515,2679515,3763698,3763698,3763698,3763698,5942605,3584606,3692832,2579906,2286179]⟩]
private theorem success : checkAll pk1_30_30_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_26_0 lg mn ≤ 104363666225040426 := by decide +kernel
theorem cert : Cert pk1_30_30_26_0 ![5000000000000,1490000000000,0,0] 104363666225040426 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_26_0 104363666225040426 ≤ 106859601242708726 := by decide +kernel
end pk1_30_30_26_0_v

namespace pk1_30_30_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,228172272],
![10543246980,16435973876,0,0],
![0,0,0,0],
![0,0,0,424501803],
![570619178338,36921839146,1203329402,0],
![0,20184468962,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,418086910744,0,506191362],
![3492077870854,0,63543660575,1412657497],
![0,0,0,0],
![41663864952020,721148801989,38577488794,0],
![20482783813182,189769475172,26611989400,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029074998,104658632886,31062306076,382309951]
  | some i => match i.val with
    | 1 => ![440665677613,113936179166,20488923671,406538938]
    | 3 => ![415912314698,113936179166,20488923671,433499974]
    | 4 => ![415912314698,113936179166,20488923671,433499974]
    | 5 => ![1072235787512,90760361081,20458903229,776334869]
    | 7 => ![1241890970347,90760361081,20458903229,776334869]
    | 9 => ![1001984703907,91035649865,20458903229,776334869]
    | 10 => ![1173516848109,91555585943,20647808454,765117563]
    | 12 => ![985730291333,91561613381,21900053424,711064624]
    | 13 => ![1374069193130,90760361081,20458903229,776334869]
    | 15 => ![1109179169877,90760361081,20458903229,776334869]
    | 16 => ![1008780781248,92369251819,20458903229,776334869]
    | 17 => ![1198454566871,91864579596,20458903229,776334869]
    | 18 => ![1232807289967,92521690790,23381010086,648486297]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113884145205,20478631058,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,74737790,74737790,53275960,75864421,75864421,62445033,75623200,136839670,136839670,136839670,136839670,75623200,75623200,75623200,75623200,60738826,103358207,100432974,148117535,167105505],[5986083,5986083,5986083,5986083,5986083,5358239,5358239,7602357,5280056,5280056,6456640,5296742,2843834,2843834,2843834,2843834,5296742,5296742,5296742,5296742,6644697,3819102,3942763,2602390,2286179]⟩,
⟨66736,113884145205,20478631058,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,72092659,72092659,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,100432974,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,5568808,5568808,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,113884145205,20478631058,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,72092659,72092659,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,100432974,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,5568808,5568808,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,90718752715,17245962911,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,98492310,98492310,81253106,115703589,115703589,80625128,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66542346,103358206,100432974,149243179,167105505],[3831998,3831998,3831998,3831998,3831998,4024802,4024802,4915529,3389096,3389096,4952878,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6047674,3819102,3942763,2583645,2286179]⟩,
⟨49888,90718752715,15043415659,0,0,0,0,[106603833,106603833,106603833,106603833,106603833,98492310,98492310,93984264,133832628,133832628,88898082,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,69183270,103358207,100432974,149755409,167105505],[3701908,3701908,3701908,3701908,3701908,4024802,4024802,4221251,2909870,2909870,4478148,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5807959,3819102,3942763,2575114,2286179]⟩,
⟨53272,90993917661,17989601866,0,0,0,0,[96301306,96301306,96301306,96301306,96301306,100406547,100406547,75981388,108196717,108196717,77199463,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65448792,103358207,100432974,149031074,167105505],[4117423,4117423,4117423,4117423,4117423,3943880,3943880,5271965,3646523,3646523,5187704,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6148261,3819102,3942763,2587177,2286179]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,103994052,103994052,88853386,126526309,126526309,85563937,78468666,147393845,147393845,147393845,147393845,78468666,78468666,78468666,78468666,68118931,103555055,100624251,149548971,167105505],[3486904,3486904,3486904,3486904,3486904,3792652,3792652,4480406,3086066,3086066,4659138,5099907,2614442,2614442,2614442,2614442,5099907,5099907,5099907,5099907,5904569,3810781,3934677,2578552,2286179]⟩,
⟨51784,91519644574,15465433411,0,0,0,0,[94739065,94739065,94739065,94739065,94739065,104022218,104022218,74761620,106459780,106459780,76406834,83068047,156033224,156033224,156033224,156033224,83068047,83068047,83068047,83068047,65195766,105106788,102132067,148981998,167105505],[4183465,4183465,4183465,4183465,4183465,3791672,3791672,5356342,3706917,3706917,5242534,4807584,2470568,2470568,2470568,2470568,4807584,4807584,4807584,4807584,6174237,3753961,3870936,2587994,2286179]⟩,
⟨46746,90718752715,12973389881,0,0,0,0,[106603833,106603833,106603833,106603833,106603833,98492310,98492310,103903074,138170933,138170933,95343518,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,71240807,103358207,100432974,150154487,167105505],[3701908,3701908,3701908,3701908,3701908,4024802,4024802,3796069,2814599,2814599,4157912,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5636621,3819102,3942763,2568468,2286179]⟩,
⟨49416,90718752715,14852519126,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,98492310,98492310,84025403,119651311,119651311,82426620,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,67117425,103358207,100432974,149354720,167105505],[3701908,3701908,3701908,3701908,3701908,4024802,4024802,4750644,3278562,3278562,4845733,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5995475,3819102,3942763,2581787,2286179]⟩,
⟨48940,92326919697,14997960478,0,0,0,0,[96954479,96954479,96954479,96954479,96954479,107796299,107796299,76491373,108922930,108922930,77530861,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,65554582,103358207,100432974,149051593,167105505],[4089811,4089811,4089811,4089811,4089811,3660446,3660446,5236687,3621272,3621272,5164780,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6137400,3819102,3942763,2586835,2286179]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105437974,105437974,90724727,129191079,129191079,86779971,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,68507118,103358207,100432974,149624264,167105505],[3403640,3403640,3403640,3403640,3403640,3742446,3742446,4385886,3011800,3011800,4586814,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5869333,3819102,3942763,2577298,2286179]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792,118485792,118485792,118485792,118485792,108508644,108508644,93302609,132861957,132861957,88455129,88392833,166035186,166035186,166035186,166035186,88392833,88392833,88392833,88392833,69041869,106903257,103877693,149727983,167105505],[3311195,3311195,3311195,3311195,3311195,3635677,3635677,4255681,2931186,2931186,4500521,4503667,2304003,2304003,2304003,2304003,4503667,4503667,4503667,4503667,5820794,3691497,3797142,2575571,2286179]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,149274338,149274338,109528162,155966978,155966978,98998810,115890410,216942228,216942228,216942228,216942228,115890410,115890410,115890410,115890410,72407663,114219232,112892229,150380809,167105505],[2790530,2790530,2790530,2790530,2790530,2583126,2583126,3600228,2471671,2471671,4003390,3383865,1722782,1722782,1722782,1722782,3383865,3383865,3383865,3383865,5543732,3437117,3483257,2564699,2286179]⟩]
private theorem success : checkAll pk1_30_30_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_28_0 lg mn ≤ 111129079522849162 := by decide +kernel
theorem cert : Cert pk1_30_30_28_0 ![5000000000000,1490000000000,0,0] 111129079522849162 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_28_0 111129079522849162 ≤ 113732682830473957 := by decide +kernel
end pk1_30_30_28_0_v

namespace pk1_30_30_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,44718953],
![467103613125,0,0,0],
![0,0,0,0],
![0,591635448,0,4406446],
![0,0,0,0],
![0,0,0,0],
![926585847800,84515497126,0,0],
![1660393537,0,8068105198,540263241],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2273326796462,258345976496,68965396787,1628705364],
![4094530840596,142468742332,0,0],
![0,0,0,176186100],
![42889165728390,700027660451,57634298294,0],
![21290858563283,202087566071,3845625031,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746293282,109145199551,23516785909,461885794]
  | some i => match i.val with
    | 1 => ![440665661628,124158180373,18182001057,406538938]
    | 3 => ![415912303650,124158180373,18182001057,431587658]
    | 4 => ![415912303650,124158180373,18182001057,431587658]
    | 5 => ![770065377497,102634277536,18151980590,580080225]
    | 7 => ![1026002821651,102634277536,18151980590,580080225]
    | 9 => ![787864880027,102662533887,18151980590,580080225]
    | 10 => ![829016935074,102712847446,18178610038,580080225]
    | 12 => ![727516614124,102634277536,18151980590,607434591]
    | 13 => ![1093942397689,102634277536,18151980590,580080225]
    | 15 => ![884822338420,102634277536,18151980590,580080225]
    | 16 => ![717844317881,102634277536,18151980590,615693927]
    | 17 => ![835597395360,102643756042,18151980590,580080225]
    | 18 => ![717844721772,102634277536,20445597370,615693927]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,78268381,78268381,72239600,78268381,78268381,92126086,84348781,153603424,153603424,153603424,153603424,84348781,84348781,84348781,84348781,64796372,115463911,112196064,154422962,174072210],[6596965,6596965,6596965,6596965,6596965,5113762,5113762,5557111,5113762,5113762,4315105,4731411,2511032,2511032,2511032,2511032,4731411,4731411,4731411,4731411,6215241,3395806,3507463,2497384,2186703]⟩,
⟨66736,124101548067,18172746208,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,76255809,76255809,70382051,76255809,76255809,90919014,83243611,151590853,151590853,151590853,151590853,83243611,83243611,83243611,83243611,64411046,115463911,112196064,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,5252982,5252982,5704983,5252982,5252982,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,124101548067,18172746208,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,76255809,76255809,70382051,76255809,76255809,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,5252982,5252982,5704983,5252982,5252982,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,102587327713,14613105306,0,0,0,0,[95026992,95026992,95026992,95026992,95026992,100586637,100586637,92838748,100586637,100586637,105511813,94272982,175921681,175921681,175921681,175921681,94272982,94272982,94272982,94272982,69069416,115463910,112196064,155251756,174072210],[4171293,4171293,4171293,4171293,4171293,3936267,3936267,4279110,3936267,3936267,3739878,4206668,2164364,2164364,2164364,2164364,4206668,4206668,4206668,4206668,5818294,3395806,3507463,2483582,2186703]⟩,
⟨49888,102587327713,12472110987,0,0,0,0,[126609957,126609957,126609957,126609957,126609957,100586638,100586638,112044605,108644954,108644954,117992154,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,73053438,115463911,112196064,156024493,174072210],[3083723,3083723,3083723,3083723,3083723,3936267,3936267,3512730,3630937,3630937,3325017,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5492324,3395806,3507463,2470714,2186703]⟩,
⟨53272,102615571353,15539607266,0,0,0,0,[97223435,97223435,97223435,97223435,97223435,102033781,102033781,94174423,102033781,102033781,106379761,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,69346485,115463911,112196064,155305497,174072210],[4078441,4078441,4078441,4078441,4078441,3875091,3875091,4211646,3875091,3875091,3709699,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5793144,3395806,3507463,2482687,2186703]⟩,
⟨58946,102665862278,18169386071,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,104054573,104054574,97262535,105379614,105379614,108386477,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,69987077,115463911,112196064,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3790547,3790547,4076789,3744475,3744475,3639925,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5736426,3395806,3507463,2480618,2186703]⟩,
⟨51784,102587327713,12995997532,0,0,0,0,[89776418,89776418,89776418,89776418,89776418,97127255,97127255,89645832,97127255,97127255,103436994,94272982,172462299,172462299,172462299,172462299,94272982,94272982,94272982,94272982,68407084,115463911,112196064,155123291,174072210],[4433784,4433784,4433784,4433784,4433784,4082507,4082507,4440380,4082507,4082507,3815772,4206668,2206147,2206147,2206147,2206147,4206668,4206668,4206668,4206668,5878413,3395806,3507463,2485722,2186703]⟩,
⟨46746,102587327713,10414640979,0,0,0,0,[132433674,132433674,132433674,132433674,132433674,100586638,100586638,117142886,108644954,108644954,121305116,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,74111014,115463911,112196064,156229619,174072210],[2940592,2940592,2940592,2940592,2940592,3936267,3936267,3348796,3630937,3630937,3232256,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5408135,3395806,3507463,2467298,2186703]⟩,
⟨49416,102587327713,12296038749,0,0,0,0,[109188115,109188115,109188115,109188115,109188115,100586638,100586638,101450242,108644954,108644954,111107730,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,70855765,115463911,112196064,155598235,174072210],[3612051,3612051,3612051,3612051,3612051,3936267,3936267,3899759,3630937,3630937,3545305,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5667273,3395806,3507463,2477812,2186703]⟩,
⟨48940,102587327713,12863682573,0,0,0,0,[88582841,88582841,88582841,88582841,88582841,96340857,96340857,88920008,96340857,96340857,102965340,94272982,171675901,171675901,171675901,171675901,94272982,94272982,94272982,94272982,68256521,115463911,112196064,155094088,174072210],[4494070,4494070,4494070,4494070,4494070,4115751,4115751,4477041,4115751,4115751,3835710,4206668,2215646,2215646,2215646,2215646,4206668,4206668,4206668,4206668,5892080,3395806,3507463,2486208,2186703]⟩,
⟨54848,102596801955,15159719431,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,101072077,101072078,97756353,105914643,105914643,108707369,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,70089513,115463910,112196064,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3915745,3915745,4055913,3725872,3725872,3628767,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5728271,3395806,3507463,2480287,2186703]⟩,
⟨50132,102587327713,12463458814,0,0,0,0,[88582841,88582841,88582841,88582841,88582841,96340857,96340857,88920008,96340857,96340857,102965340,94272982,171675901,171675901,171675901,171675901,94272982,94272982,94272982,94272982,68256521,115463910,114899976,155094088,174072210],[4494070,4494070,4494070,4494070,4494070,4115751,4115751,4477041,4115751,4115751,3835710,4206668,2215646,2215646,2215646,2215646,4206668,4206668,4206668,4206668,5892080,3395806,3413447,2486208,2186703]⟩,
⟨63174,109095320803,23505099093,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,114626236,114626236,105796917,114626236,114626236,113932285,104314095,189961279,189961279,189961279,189961279,104314095,104314095,104314095,104314095,71757431,121936486,118485454,155773121,174072210],[3371389,3371389,3371389,3371389,3371389,3422965,3422965,3729965,3422965,3422965,3447094,3781524,1994791,1994791,1994791,1994791,3781524,3781524,3781524,3781524,5595494,3214578,3311205,2474900,2186703]⟩]
private theorem success : checkAll pk1_30_30_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_2_0 lg mn ≤ 108778546713246481 := by decide +kernel
theorem cert : Cert pk1_30_30_2_0 ![5000000000000,1490000000000,0,0] 108778546713246481 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_2_0 108778546713246481 ≤ 111255875274857552 := by decide +kernel
end pk1_30_30_2_0_v

namespace pk1_30_30_30_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![55746851608,0,0,519302301],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![135070348947,0,0,41903717],
![0,0,0,0],
![78472739839,22843986832,0,124697085],
![0,0,0,0],
![0,0,0,0],
![570619178338,37499664735,0,449419583],
![0,14105297251,3485308277,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,418156706641,63543660575,574488791],
![3492077870854,0,0,1301690695],
![41663864952020,0,0,80751993],
![0,722306503821,38296943713,0],
![20482783813182,188618341994,26892534480,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746283876,93947900422,26445332379,461889058]
  | some i => match i.val with
    | 1 => ![440665677612,124047654368,18206944797,406538938]
    | 3 => ![415912314697,124047654368,18206944797,431395399]
    | 4 => ![415912314697,124047654368,18206944797,431395399]
    | 5 => ![757384681286,89978698493,18176924355,812988559]
    | 7 => ![984405261827,89853694246,18176924355,812988559]
    | 9 => ![731604035636,90075337608,18201177480,812988559]
    | 10 => ![829017123046,90210284475,20945535298,654682624]
    | 12 => ![689842515635,89777329696,20434438833,675139650]
    | 13 => ![1058353962639,89853694246,18176924355,812988559]
    | 15 => ![856620857557,89853694246,18176924355,812988559]
    | 16 => ![666332016832,90703463101,18176924355,812988559]
    | 17 => ![835597366681,90011115786,18176924355,812988559]
    | 18 => ![683501263036,89777329696,20840015312,660919481]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123991071781,18197678727,135946600,2863447,100334165,3946940,[61257872,61257872,61257872,61257872,61257872,67478977,67478977,53275960,75864421,75864421,62445033,75623200,136839670,136839670,136839670,136839670,75623200,75623200,75623200,75623200,60738826,103358206,100432974,148117535,167105505],[6584855,6584855,6584855,6584855,6584855,5962657,5962657,7602357,5280056,5280056,6456640,5296742,2843834,2843834,2843834,2843834,5296742,5296742,5296742,5296742,6644697,3819102,3942763,2602390,2286179]⟩,
⟨66736,123991071781,18197678727,128310011,3036123,94698049,4185199,[58203236,58203236,58203236,58203236,58203236,64833846,64833846,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,100432974,148042798,167105505],[6939331,6939331,6939331,6939331,6939331,6211394,6211394,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,123991071781,18197678727,128310011,3036123,94698049,4185199,[58203236,58203236,58203236,58203236,58203236,64833846,64833846,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,100432974,148042798,167105505],[6939331,6939331,6939331,6939331,6939331,6211394,6211394,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,89937441756,17419284519,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,91163937,91163937,72859649,103751393,103751393,75170896,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64801225,103358206,100432974,148905473,167105505],[4247622,4247622,4247622,4247622,4247622,4363702,4363702,5507751,3802481,3802481,5328031,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6214743,3819102,3942763,2589268,2286179]⟩,
⟨49888,89812493742,15239754978,0,0,0,0,[121476764,121476764,121476764,121476764,121476764,89292033,89292034,89895557,122759093,122759093,86241160,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,68335117,103358206,100432974,149590903,167105505],[3227450,3227450,3227450,3227450,3227450,4458250,4458250,4427767,3191545,3191545,4618860,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5884946,3819102,3942763,2577854,2286179]⟩,
⟨53272,90034037398,18191957015,0,0,0,0,[90280799,90280799,90280799,90280799,90280799,92611081,92611082,70925037,100996525,100996525,73913747,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64399913,103358206,100432974,148827635,167105505],[4408309,4408309,4408309,4408309,4408309,4290609,4290609,5661758,3918939,3918939,5423838,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6255943,3819102,3942763,2590565,2286179]⟩,
⟨58946,90168923560,20935066635,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,94631873,94631874,78235023,111405870,111405870,78663919,87744008,164816448,164816448,164816448,164816448,87744008,87744008,87744008,87744008,65916281,104764125,103664988,149121748,167105505],[3863766,3863766,3863766,3863766,3863766,4188541,4188541,5116069,3534939,3534939,5086401,4536439,2324299,2324299,2324299,2324299,4536439,4536439,4536439,4536439,6104502,3765876,3806134,2585667,2286179]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[85127338,85127338,85127338,85127338,85127338,88148495,88148496,67791176,96533939,96533939,71877303,86003358,157509189,157509189,157509189,157509189,86003358,86003358,86003358,86003358,63749832,103936882,103094351,148701546,167105505],[4685105,4685105,4685105,4685105,4685105,4516009,4516009,5934319,4107589,4107589,5585952,4633003,2445989,2445989,2445989,2445989,4633003,4633003,4633003,4633003,6322684,3794640,3830256,2592664,2286179]⟩,
⟨46746,89812493742,13168770468,0,0,0,0,[130602161,130602161,130602161,130602161,130602161,89292034,89292034,95444785,122759093,122759093,89847157,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,69486237,103358206,100432974,149814172,167105505],[2980812,2980812,2980812,2980812,2980812,4458250,4458250,4153632,3191545,3191545,4430211,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5780459,3819102,3942763,2574136,2286179]⟩,
⟨49416,89812493742,15047726493,0,0,0,0,[105708013,105708013,105708013,105708013,105708013,89292034,89292034,80306451,114355562,114355562,80009973,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66345974,103358206,100432974,149205091,167105505],[3733056,3733056,3733056,3733056,3733056,4458250,4458250,4972778,3432377,3432377,4993287,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6065499,3819102,3942763,2584279,2286179]⟩,
⟨48940,90661880330,15344307010,0,0,0,0,[82226155,82226155,82226155,82226155,82226155,85636245,85636245,66026943,94021689,94021689,70730870,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,63383863,103358206,100432974,148630563,167105505],[4857656,4857656,4857656,4857656,4857656,4654838,4654838,6094457,4219361,4219361,5677215,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6360256,3819102,3942763,2593847,2286179]⟩,
⟨54848,89969844467,17972730659,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,91649377,91649378,78728841,112109062,112109062,78984811,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,66018718,103358207,100432974,149141616,167105505],[3829438,3829438,3829438,3829438,3829438,4339183,4339183,5081910,3510489,3510489,5064203,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6095204,3819102,3942763,2585336,2286179]⟩,
⟨50132,89736163545,15266405801,0,0,0,0,[84344815,84344815,84344815,84344815,84344815,87470877,87470877,67315318,95856321,95856321,71568081,86671542,156831571,156831571,156831571,156831571,86671542,86671542,86671542,86671542,63651121,103936882,103572410,148682400,167105505],[4731647,4731647,4731647,4731647,4731647,4550234,4550234,5977512,4136234,4136234,5610568,4593263,2457273,2457273,2457273,2457273,4593263,4593263,4593263,4593263,6332818,3794640,3810047,2592983,2286179]⟩,
⟨63174,93904858148,26432328163,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,115173299,115173299,86769405,123558743,123558743,84209726,101981033,184533992,184533992,184533992,184533992,101981033,101981033,101981033,101981033,67686635,109965498,110144883,149465124,167105505],[3371389,3371389,3371389,3371389,3371389,3403943,3403943,4587442,3169156,3169156,4739681,3877320,2060343,2060343,2060343,2060343,3877320,3877320,3877320,3877320,5943808,3585021,3578784,2579948,2286179]⟩]
private theorem success : checkAll pk1_30_30_30_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_30_0 lg mn ≤ 102914543140721866 := by decide +kernel
theorem cert : Cert pk1_30_30_30_0 ![5000000000000,1490000000000,0,0] 102914543140721866 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_30_0 102914543140721866 ≤ 105410507022228155 := by decide +kernel
end pk1_30_30_30_0_v

namespace pk1_30_30_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![10543246980,16711262660,0,228172272],
![0,0,0,0],
![0,0,0,398516180],
![1116682374505,21305609242,0,0],
![1831056652,60922942182,2806463335,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335939631647,398855953773,71774743570,1538592482],
![4094530840596,0,0,0],
![42889165728390,0,0,117913082],
![0,699418736242,33795476981,0],
![21290687900168,202696490279,27684446344,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029059013,104658632886,31062306076,382310429]
  | some i => match i.val with
    | 1 => ![440665661627,113292032065,20634296137,406538938]
    | 3 => ![415912303649,113526537149,20634296137,433499974]
    | 4 => ![415912303649,113526537149,20634296137,433499974]
    | 5 => ![1072235771527,90760361081,20604275670,691580527]
    | 7 => ![1245375604185,90760361081,20604275670,691580527]
    | 9 => ![1001984687922,90760361081,20604275670,691580527]
    | 10 => ![1173516832124,91555585943,20647808454,690578383]
    | 12 => ![986167528534,91543351749,21894761754,646303041]
    | 13 => ![1373895292423,90760361081,20604275670,691580527]
    | 15 => ![1109179153892,90760361081,20604275670,691580527]
    | 16 => ![1001883669178,92211528431,20604275670,691580527]
    | 17 => ![1198454550885,91864579596,20604275670,691580527]
    | 18 => ![1198342174862,93869357973,23856853854,583031586]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113240287873,20623938128,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,74737790,74737790,53275960,75864421,75864421,89072877,81553325,158106798,158106798,158106798,158106798,81553325,81553325,81553325,81553325,64796372,115463911,112196064,154422962,174072210],[5986083,5986083,5986083,5986083,5986083,5358239,5358239,7602357,5280056,5280056,4469319,4897673,2436036,2436036,2436036,2436036,4897673,4897673,4897673,4897673,6215241,3395806,3507463,2497384,2186703]⟩,
⟨66736,113240287873,20623938128,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,72092659,72092659,51418411,73219290,73219290,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463910,112196064,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,5568808,5568808,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,113240287873,20623938128,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,72092659,72092659,51418411,73219290,73219290,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463910,112196064,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,5568808,5568808,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,90718752715,17245962911,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,98492310,98492310,81253106,115703589,115703589,107252972,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,70599892,115463910,112196064,155548606,174072210],[3831998,3831998,3831998,3831998,3831998,4024802,4024802,4915529,3389096,3389096,3679337,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5687642,3395806,3507463,2478639,2186703]⟩,
⟨49888,90718752715,15043415659,0,0,0,0,[106603833,106603833,106603833,106603833,106603833,98492310,98492310,94245758,134204992,134204992,115695850,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,73295060,115463911,112196064,156071357,174072210],[3701908,3701908,3701908,3701908,3701908,4024802,4024802,4208043,2901693,2901693,3389312,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5473090,3395806,3507463,2469933,2186703]⟩,
⟨53272,90718752715,18047610188,0,0,0,0,[96301306,96301306,96301306,96301306,96301306,98492310,98492310,75981388,108196717,108196717,103827307,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,69506338,115463910,112196064,155336501,174072210],[4117423,4117423,4117423,4117423,4117423,4024802,4024802,5271965,3646523,3646523,3799272,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5778635,3395806,3507463,2482171,2186703]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,103994052,103994052,88853386,126526309,126526309,112191782,84232741,158220958,158220958,158220958,158220958,84232741,84232741,84232741,84232741,72176477,115484415,112215988,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,3792652,3792652,4480406,3086066,3086066,3507612,4738312,2434135,2434135,2434135,2434135,4738312,4738312,4738312,4738312,5562136,3395232,3506771,2473546,2186703]⟩,
⟨51784,91501391156,15469506137,0,0,0,0,[94781093,94781093,94781093,94781093,94781093,103936882,103936882,74794435,106506508,106506508,103056001,88813108,166824621,166824621,166824621,166824621,88813108,88813108,88813108,88813108,69260119,116242290,113717571,155288745,174072210],[4181688,4181688,4181688,4181688,4181688,3794640,3794640,5354072,3705292,3705292,3831878,4482440,2290856,2290856,2290856,2290856,4482440,4482440,4482440,4482440,5800984,3374012,3454560,2482966,2186703]⟩,
⟨46746,90718752715,12973389881,0,0,0,0,[106603833,106603833,106603833,106603833,106603833,98492310,98492310,103890031,139152738,139152738,121962887,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,75295647,115463910,112196064,156459389,174072210],[3701908,3701908,3701908,3701908,3701908,4024802,4024802,3796620,2793039,2793039,3213839,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5319401,3395806,3507463,2463471,2186703]⟩,
⟨49416,90718752715,14852519126,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,98492310,98492310,84025403,119651311,119651311,109054464,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,71174971,115463910,112196064,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,4024802,4024802,4750644,3278562,3278562,3616699,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5641862,3395806,3507463,2476781,2186703]⟩,
⟨48940,92169267260,15030753921,0,0,0,0,[96291570,96291570,96291570,96291570,96291570,107059260,107059260,75973786,108185891,108185891,103822367,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,69504761,115463910,112196064,155336196,174072210],[4117835,4117835,4117835,4117835,4117835,3686073,3686073,5272491,3646899,3646899,3799481,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5778778,3395806,3507463,2482176,2186703]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105437974,105437974,90724727,129191079,129191079,113407815,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,72564664,115463910,112196064,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3742446,3742446,4385886,3011800,3011800,3465330,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5531234,3395806,3507463,2472292,2186703]⟩,
⟨50132,93826351031,14374301511,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,114806271,114806271,90716277,129179048,129179048,113402325,95867818,180076036,180076036,180076036,180076036,95867818,95867818,95867818,95867818,72562912,118554597,116030318,155929351,174072210],[3403943,3403943,3403943,3403943,3403943,3416705,3416705,4386313,3012064,3012064,3465521,4135748,2114187,2114187,2114187,2114187,4135748,4135748,4135748,4135748,5531373,3309269,3379947,2472298,2186703]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,149274338,149274338,109528162,155966978,155966978,125626654,115021224,228513154,228513154,228513154,202924354,115021224,115021224,115021224,115021224,76465209,126324936,124483966,156686236,174072210],[2790530,2790530,2790530,2790530,2790530,2583126,2583126,3600228,2471671,2471671,3111255,3409231,1627494,1627494,1627494,1838221,3409231,3409231,3409231,3409231,5238496,3091704,3143250,2459693,2186703]⟩]
private theorem success : checkAll pk1_30_30_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_4_0 lg mn ≤ 115442650079959923 := by decide +kernel
theorem cert : Cert pk1_30_30_4_0 ![5000000000000,1490000000000,0,0] 115442650079959923 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_4_0 115442650079959923 ≤ 118027485341785106 := by decide +kernel
end pk1_30_30_4_0_v

namespace pk1_30_30_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,39971203],
![228790756897,0,0,0],
![0,0,0,0],
![0,0,0,2898047],
![0,0,0,0],
![0,0,0,0],
![399708851211,39435860772,6419139180,554305264],
![0,21712455755,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,418483205973,63706964438,1960143102],
![3492077870854,0,0,0],
![43752279099431,0,0,0],
![0,908288370303,64641237040,0],
![21292518956819,0,3845625032,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029059015,114667288692,29148185332,382306783]
  | some i => match i.val with
    | 1 => ![440665661629,124599244967,18082460676,406538938]
    | 3 => ![415912303651,124599244967,18082460676,432250768]
    | 4 => ![415912303651,124599244967,18082460676,432250768]
    | 5 => ![1072235771529,102751462655,18052440210,660569813]
    | 7 => ![1234465911144,102751462655,18052440210,660569813]
    | 9 => ![1068997209989,102876099305,18052440210,660569813]
    | 10 => ![1173516832126,103162628251,18079069658,660569813]
    | 12 => ![998784804391,102751462655,18781723276,660567210]
    | 13 => ![1376946389675,102751462655,18052440210,660569813]
    | 15 => ![1109179153894,102751462655,18052440210,660569813]
    | 16 => ![1122958441658,104335856095,18052440210,660569813]
    | 17 => ![1198454550887,102829275506,18052440210,660569813]
    | 18 => ![1134024841844,103674521299,20763775863,566325642]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,75466498,75466498,69653538,75466498,75466498,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,103705392,103936882,154422962,174072210],[5986083,5986083,5986083,5986083,5986083,5307582,5307582,5765273,5307582,5307582,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3804426,3794640,2497384,2186703]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,103936882,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,103936882,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,104400062,104400062,97630684,104400062,104400062,82933445,87986220,138276375,138276375,138276375,138276375,87986220,87986220,87986220,87986220,66542346,103936882,103936882,155548606,174072210],[3831998,3831998,3831998,3831998,3831998,3778535,3778535,4061226,3778535,3778535,4815589,4524205,2812284,2812284,2812284,2812284,4524205,4524205,4524205,4524205,6047674,3794640,3794640,2478639,2186703]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210,118645210,118645210,118645210,118645210,104400062,104400062,109804656,104400062,104400062,90844330,87986220,151466330,151466330,151466330,151466330,87986220,87986220,87986220,87986220,69067689,103936882,103936882,156038418,174072210],[3306732,3306732,3306732,3306732,3306732,3778535,3778535,3590614,3778535,3778535,4379845,4524205,2546622,2546622,2546622,2546622,4524205,4524205,4524205,4524205,5818451,3794640,3794640,2470482,2186703]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905,102741905,102741905,102741905,102741905,105515182,105515183,97387662,105515183,105515183,82775524,87986220,138013071,138013071,138013071,138013071,87986220,87986220,87986220,87986220,66491934,104175024,103936882,155538828,174072210],[3845156,3845156,3845156,3845156,3845156,3739761,3739761,4071499,3739761,3739761,4824982,4524205,2818066,2818066,2818066,2818066,4524205,4524205,4524205,4524205,6052250,3786359,3794640,2478801,2186703]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,108078747,108078748,105230963,108078748,108078748,87872255,87986220,146510938,146510938,146510938,146510938,87986220,87986220,87986220,87986220,68118931,104722492,103936882,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,3650625,3650625,3749644,3650625,3650625,4529961,4524205,2631450,2631450,2631450,2631450,4524205,4524205,4524205,4524205,5904569,3767324,3794640,2473546,2186703]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731,95993731,95993731,95993731,95993731,99806624,99806624,92118817,99806624,99806624,79351726,87986220,132304513,132304513,132304513,132304513,87986220,87986220,87986220,87986220,65398976,103936882,104796499,155326839,174072210],[4130426,4130426,4130426,4130426,4130426,3969241,3969241,4315473,3969241,3969241,5038821,4524205,2943428,2943428,2943428,2943428,4524205,4524205,4524205,4524205,6153375,3794640,3764750,2482332,2186703]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428,131707428,131707428,131707428,131707428,104400063,104400063,120496567,104400063,104400063,97792142,87986220,163050538,163050538,163050538,163050538,87986220,87986220,87986220,87986220,71285596,103936882,103936882,156468601,174072210],[2956540,2956540,2956540,2956540,2956540,3778535,3778535,3254895,3778535,3778535,4054400,4524205,2353707,2353707,2353707,2353707,4524205,4524205,4524205,4524205,5633055,3794640,3794640,2463318,2186703]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,104400062,104400062,100402980,104400062,104400062,84734937,87986220,141280034,141280034,141280034,141280034,87986220,87986220,87986220,87986220,67117425,103936882,103936882,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3778535,3778535,3944031,3778535,3778535,4708444,4524205,2746323,2746323,2746323,2746323,4524205,4524205,4524205,4524205,5995475,3794640,3794640,2476781,2186703]⟩,
⟨48940,104288140821,12509894709,0,0,0,0,[107928138,107928138,107928138,107928138,107928138,109902430,109902430,101436972,109902430,109902430,85406846,87986220,142400318,142400318,142400318,142400318,87986220,87986220,87986220,87986220,67331914,106964169,103936882,155701750,174072210],[3655861,3655861,3655861,3655861,3655861,3587214,3587214,3900320,3587214,3587214,4668481,4524205,2721721,2721721,2721721,2721721,4524205,4524205,4524205,4524205,5976006,3689379,3794640,2476088,2186703]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105096251,105096252,107102304,105096252,105096252,89088288,87986220,148538452,148538452,148538452,148538452,87986220,87986220,87986220,87986220,68507118,104085558,103936882,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3754328,3754328,3684576,3754328,3754328,4468541,4524205,2595381,2595381,2595381,2595381,4524205,4524205,4524205,4524205,5869333,3789470,3794640,2472292,2186703]⟩,
⟨50132,103627103524,12236674965,0,0,0,0,[108991740,108991740,108991740,108991740,108991740,110802175,110802175,102267413,110802175,110802175,85946482,94698049,143300063,143300063,143300063,143300063,94698049,94698049,94698049,94698049,67504179,105700562,107133165,155735162,174072210],[3618879,3618879,3618879,3618879,3618879,3555930,3555930,3865214,3555930,3555930,4636386,4185199,2701962,2701962,2701962,2701962,4185199,4185199,4185199,4185199,5960369,3733316,3683503,2475532,2186703]⟩,
⟨72374,114614925844,29133914643,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,136413246,136413246,125905739,136413246,136413246,101307127,122686606,168911134,168911134,168911134,168911134,122686606,122686606,122686606,122686606,72407663,114219232,116976467,156686236,174072210],[2790530,2790530,2790530,2790530,2790530,2853199,2853199,3103441,2853199,2853199,3905809,3193575,2256109,2256109,2256109,2256109,3193575,3193575,3193575,3193575,5543732,3437117,3353456,2459693,2186703]⟩]
private theorem success : checkAll pk1_30_30_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_8_0 lg mn ≤ 114565031132046509 := by decide +kernel
theorem cert : Cert pk1_30_30_8_0 ![5000000000000,1490000000000,0,0] 114565031132046509 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_8_0 114565031132046509 ≤ 117147467079455940 := by decide +kernel
end pk1_30_30_8_0_v

namespace pk2_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1185092592694,0,0,246358340],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1725591278588,25880163894,10848510597,0],
![12223708938,76307852329,0,519396405],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,19566936,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,206264064600,90449482523,1269534399],
![9823266005597,265162545450,0,0],
![0,0,0,73223962],
![40839404333521,558516304381,18662154480,0],
![22630721491215,233249250461,31119608926,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2742690765397,127723989223,22536084383,389073853]
  | some i => match i.val with
    | 1 => ![440665876803,128110065412,17290131374,406539242]
    | 3 => ![440665876803,128110065412,17290131374,406539242]
    | 4 => ![440665876803,128110065412,17290131374,406539242]
    | 5 => ![2524758559642,125483762770,20899601395,436797898]
    | 7 => ![2564479551247,125800489674,21071700489,430816539]
    | 9 => ![2301744160272,125483762770,22683227486,451746429]
    | 10 => ![2762639493090,127988882518,22699999352,384486458]
    | 12 => ![2740080176108,130699103780,26605711632,375448891]
    | 13 => ![2951398005719,125483762770,20899601395,436797898]
    | 15 => ![2682250130100,126921423106,22039458736,402972877]
    | 16 => ![3071644225835,136467389508,28668757857,330099051]
    | 17 => ![2892726012244,129716242531,23768884715,354574454]
    | 18 => ![3533303374654,140333389998,33258580615,284302641]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,143815982,139745719,166454040,187077190],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2690632,2780017,2297028,2029626]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,143815982,139745719,166454040,187077190],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2690632,2780017,2297028,2029626]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,143815982,139745719,166454040,187077190],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2690632,2780017,2297028,2029626]⟩,
⟨53888,125426534153,9546584819,0,0,0,0,[140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,170456466,114197338,170456466,170456466,170456466,214417546,114197338,114150348,114150348,114150348,84330942,143815982,143815982,169168339,187077190],[2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2230374,3437878,2230374,2230374,2230374,1743573,3437878,3439512,3439512,3439512,4732472,2690632,2690632,2251826,2029626]⟩,
⟨49888,125743118578,7455452015,0,0,0,0,[142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,209197981,114769131,170456466,215579854,215579854,215579854,114769131,114769131,114769131,114769131,84949252,144202230,144202230,169288266,187077190],[2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,1786557,3417997,2230374,1734001,1734001,1734001,3417997,3417997,3417997,3417997,4695697,2682150,2682150,2249829,2029626]⟩,
⟨53272,125426534153,10730761884,0,0,0,0,[127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,196386144,120563383,170456466,223491182,170456466,223491182,120563383,120563383,120563383,120563383,80859408,143815982,143815983,168495004,187077190],[3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,1917191,3253024,2230374,1668850,2230374,1668850,3253024,3253024,3253024,3253024,4938944,2690632,2690632,2263039,2029626]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,218860928,120623446,170456466,170456466,170456466,226576472,120623446,120623446,120623446,120623446,88033895,146870971,146158151,169886559,187077190],[2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,1706981,3251342,2230374,2230374,2230374,1643443,3251342,3251342,3251342,3251342,4521797,2623544,2639197,2239865,2029626]⟩,
⟨51784,130639529052,6736953829,0,0,0,0,[152056801,152056801,152056801,152056801,152056801,152056801,152056801,152056801,152056801,152056801,217760861,134666691,170456466,247816019,247816019,202924354,134666691,134666691,134666691,134666691,87682727,148911824,148911824,169818447,187077190],[2536789,2536789,2536789,2536789,2536789,2536789,2536789,2536789,2536789,2536789,1716040,2891554,2230374,1468532,1468532,1838221,2891554,2891554,2891554,2891554,4539534,2589163,2589163,2240999,2029626]⟩,
⟨46746,125426534153,5490731040,0,0,0,0,[140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,214417546,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,90972185,143815982,143815982,170456466,187077190],[2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,1743573,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4373388,2690632,2690632,2230374,2029626]⟩,
⟨49416,126863547761,7066962792,0,0,0,0,[148847592,148847592,148847592,148847592,148847593,148847593,148847593,148847592,148847592,148847592,214940866,118248468,222115366,222115366,222115366,222115366,118248468,118248468,118248468,118248468,86782518,145569206,145379562,169643844,187077190],[2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,1739263,3317840,1680180,1680180,1680180,1680180,3317840,3317840,3317840,3317840,4586662,2652131,2656295,2243907,2029626]⟩,
⟨48940,136405219930,5829188425,0,0,0,0,[170456466,170456466,170456466,170456466,170456466,170456466,170456466,170456466,170456466,170456466,233929013,142084140,170456466,266215684,266215684,266215684,142084140,142084140,142084140,142084140,92843986,153193615,153193615,170819519,187077190],[2230374,2230374,2230374,2230374,2230374,2230374,2230374,2230374,2230374,2230374,1582894,2728664,2230374,1365368,1365368,1365368,2728664,2728664,2728664,2728664,4278845,2517857,2517857,2225989,2029626]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648,160527648,160527649,160527648,160527648,160527649,160527649,160527649,160527649,160527649,225204363,124466628,170456466,233795422,233795422,233795422,124466628,124466628,124466628,124466628,90058870,148182248,147418062,170279321,187077190],[2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,1654742,3143735,2230374,1583994,1583994,1583994,3143735,3143735,3143735,3143735,4419518,2601312,2614039,2233324,2029626]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,250671240,158587109,291834794,291834794,291834794,170456466,158587109,158587109,158587109,158587109,100030360,156063341,156063341,172213379,187663543],[1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1445019,2428038,1234094,1234094,1234094,2230374,2428038,2428038,2428038,2428038,3959783,2470067,2470067,2209154,2022544]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661,152201661,152201661,152201661,152201661,152201662,152201661,152201662,152201662,152201662,170456466,120034088,225469435,170456466,170456466,225469435,120034088,120034088,120034088,120034088,87723362,146547934,145964942,169826329,187077190],[2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2230374,3267844,1652559,2230374,2230374,1652559,3267844,3267844,3267844,3267844,4537482,2630638,2643440,2240868,2029626]⟩]
private theorem success : checkAll pk2_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_0_0_0_0 lg mn ≤ 134681790455272841 := by decide +kernel
theorem cert : Cert pk2_0_0_0_0 ![5000000000000,1490000000000,0,0] 134681790455272841 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_0_0_0_0 134681790455272841 ≤ 137253022888803562 := by decide +kernel
end pk2_0_0_0_0_v

namespace pk2_12_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1270690248259,21069595613,3551055416,610688308],
![2712849382,71000944774,5396767015,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,243449195002,81555204531,370992544],
![9052274109747,241306065859,0,985596612],
![0,0,0,140374396],
![41829765473686,566591745290,30022772267,0],
![22635039692874,233345966918,28004632308,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077681551164,134006776874,20821210076,415342932]
  | some i => match i.val with
    | 1 => ![440665876803,116680954273,19869477084,406539132]
    | 3 => ![440665876803,116680954273,19869477084,406539280]
    | 4 => ![440665876803,116680954273,19869477084,406539280]
    | 5 => ![1874323865967,113957935175,19839456363,456138529]
    | 7 => ![1890443807689,114027033570,19839456363,451623830]
    | 9 => ![1726911116003,113957935175,21749071614,497423710]
    | 10 => ![2051106997555,116232945096,20525335404,424585308]
    | 12 => ![1987386692888,115309453772,23145110754,429103491]
    | 13 => ![2458730211801,114096391316,19839456363,449327596]
    | 15 => ![1968840645285,115040665483,19839456363,449327596]
    | 16 => ![2244569183421,119409533610,23084865301,376342325]
    | 17 => ![2125075570906,117304959858,21265518774,398863320]
    | 18 => ![2449103291191,123458822223,28583036866,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,133850054,130061845,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016967,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,133850054,130061845,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,133850054,130061845,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,113905891428,12102259096,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,153361249,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77574937,133850054,130061845,168504603,187077190],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,2515065,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5161731,2909487,2992678,2262879,2029626]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,154147314,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77825867,133850054,130061845,168553273,187077190],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,2501975,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5144373,2909487,2992678,2262069,2029626]⟩,
⟨53272,113905891428,13159462069,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,146172903,105235633,202586354,202586354,202586354,202586354,105235633,105235633,105235633,105235633,75280246,133850054,132313092,168059528,187077190],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2638873,3749481,1842303,1842303,1842303,1842303,3749481,3749481,3749481,3749481,5320466,2909487,2943240,2270291,2029626]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619601,138619601,138619601,138619601,138619601,161981780,105969418,170456466,199050663,199050663,199050663,105969418,105969418,105969418,105969418,80326816,134682058,130870301,169038354,187077190],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2371505,3723967,2230374,1885008,1885008,1885008,3723967,3723967,3723967,3723967,4971370,2891216,2974924,2253990,2029626]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,158874566,115389913,216745918,216745918,216745918,216745918,115389913,115389913,115389913,115389913,79334919,135498228,133958624,168845967,187077190],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2423251,3397878,1724399,1724399,1724399,1724399,3397878,3397878,3397878,3397878,5039984,2873293,2907103,2257194,2029626]⟩,
⟨46746,114044285285,7944632776,0,0,0,0,[128315826,128315826,128315826,128315826,128315826,128315826,128315826,128315826,128315826,128315826,157970190,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,86672045,133850054,130061845,170269067,187077190],[3035960,3035960,3035960,3035960,3035960,3035960,3035960,3035960,3035960,3035960,2438311,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4593233,2909487,2992678,2233495,2029626]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059793,133059792,133059793,133059793,133059792,133059793,157970190,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,79046221,133850054,130061845,168789972,187077190],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2438311,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5059955,2909487,2992678,2258127,2029626]⟩,
⟨48940,119355037472,9375814216,0,0,0,0,[151694312,151694312,151694312,151694312,151694312,151694312,151694312,151694312,151694312,151694312,170456466,115173299,216339034,216339034,216339034,216339034,115173299,115173299,115173299,115173299,83338324,137787251,133887611,169622463,187077190],[2542825,2542825,2542825,2542825,2542825,2542825,2542825,2542825,2542825,2542825,2230374,3403943,1727749,1727749,1727749,1727749,3403943,3403943,3403943,3403943,4791509,2823025,2908663,2244263,2029626]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618593,143618593,143618593,165588722,108630752,204049655,204049655,204049655,204049655,108630752,108630752,108630752,108630752,81478237,135579935,131742767,169261683,187077190],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2311438,3631431,1828954,1828954,1828954,1828954,3631431,3631431,3631431,3631431,4902139,2871499,2955764,2250271,2029626]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,170456466,134941997,251394156,251394156,250671240,251394156,134941997,134941997,134941997,134941997,86522185,144456787,140368388,170240001,187077190],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2230374,2885508,1441315,1441315,1445019,1441315,2885508,2885508,2885508,2885508,4602146,2676560,2766343,2233979,2029626]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,163277644,106925554,200846648,200846648,170456466,200846648,106925554,106925554,106925554,106925554,80740486,135004638,131183752,169118589,187077190],[2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2349925,3690722,1863316,1863316,2230374,1863316,3690722,3690722,3690722,3690722,4946017,2884132,2968040,2252654,2029626]⟩]
private theorem success : checkAll pk2_12_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_0_0_0 lg mn ≤ 124809373754475430 := by decide +kernel
theorem cert : Cert pk2_12_0_0_0 ![5000000000000,1490000000000,0,0] 124809373754475430 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_0_0_0 124809373754475430 ≤ 127389097642078880 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68152277],
![0,284197876,0,0],
![0,0,0,0],
![0,0,0,0],
![961047699770,81148381623,6894091859,582811858],
![1342842250,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2273326796463,498456968584,77733616097,1385371942],
![8446638488079,0,0,0],
![0,0,0,157027435],
![42599908295892,570513877511,35624311285,0],
![22638397692172,233959099253,28791874984,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614747617307,126679238504,22198543041,438948372]
  | some i => match i.val with
    | 1 => ![440665607420,118956113476,19356014395,406539159]
    | 3 => ![415912191066,118956113476,19356014395,431080132]
    | 4 => ![415912191066,118956113476,19356014395,431080132]
    | 5 => ![1429990644923,106308830613,19325993675,518504141]
    | 7 => ![1461082889205,106308830613,19325993675,518504141]
    | 9 => ![1330449425170,106406564157,19325993675,539825035]
    | 10 => ![1564997061302,106308830613,19325993675,518504141]
    | 12 => ![1393483682180,106667091075,21964762021,513451707]
    | 13 => ![1850729072901,106308830613,19325993675,518504141]
    | 15 => ![1486145473758,106308830613,19325993675,518504141]
    | 16 => ![1663976881811,108775790044,20032002172,498745332]
    | 17 => ![1605330367718,107051226947,19325993675,518504141]
    | 18 => ![1737176291594,109937575131,25003262932,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,92126086,84348781,153603424,153603424,153603424,153603424,84348781,84348781,84348781,84348781,64796372,126100166,122531294,166528777,187077190],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,4315105,4731411,2511032,2511032,2511032,2511032,4731411,4731411,4731411,4731411,6215241,3097997,3197924,2295783,2029626]⟩,
⟨66736,118901821309,19346231419,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,126100166,122531294,166454040,187077190],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,118901821309,19346231419,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411047,126100166,122531294,166454040,187077190],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3097997,3197924,2297028,2029626]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,103936882,116263772,116263772,116594897,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72607400,126100166,122531294,168043795,187077190],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3794640,3373411,3373411,3364139,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5527832,3097997,3197924,2270553,2029626]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706,118791706,118791706,118791706,118791706,118791706,118791706,103936882,118791706,118791706,118111065,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,73091397,126100166,122531294,168137670,187077190],[3302630,3302630,3302630,3302630,3302630,3302630,3302630,3794640,3302630,3302630,3321688,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5489302,3097997,3197924,2268990,2029626]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,111740941,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,71057901,126100167,122531294,167743256,187077190],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,3523288,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5651181,3097997,3197924,2275558,2029626]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,103936882,127240336,127240336,123178265,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,74708968,126100166,122531294,168451412,187077190],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3794640,3066073,3066073,3179809,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5360534,3097997,3197924,2263765,2029626]⟩,
⟨51784,106618327099,12096595698,0,0,0,0,[113295596,113295596,113295596,113295596,113295596,113295596,113295596,104568773,113295596,113295596,114814686,103761766,191432522,191432522,191432522,191432522,103761766,103761766,103761766,103761766,72039114,127727579,125642004,167933571,187077190],[3469232,3469232,3469232,3469232,3469232,3469232,3469232,3772668,3469232,3469232,3416413,3802042,1977021,1977021,1977021,1977021,3802042,3802042,3802042,3802042,5573071,3052431,3110826,2272389,2029626]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,103936882,128697654,128697654,137111487,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,79156784,126100166,122531294,169314106,187077190],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3794640,3025269,3025269,2837865,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5052307,3097997,3197924,2249398,2029626]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,103936882,120829392,120829392,119333200,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,73481531,126100166,122531294,168213340,187077190],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3794640,3245576,3245576,3287469,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5458245,3097997,3197924,2267730,2029626]⟩,
⟨48940,108726077475,11586754993,0,0,0,0,[135287768,135287768,135287768,135287768,135287768,135287768,135287768,124866953,135287768,135287768,128004839,96811440,181848515,181848515,181848515,181848515,96811440,96811440,96811440,96811440,76249725,126956588,123363477,168750256,187077190],[2877915,2877915,2877915,2877915,2877915,2877915,2877915,3132527,2877915,2877915,3044668,4095858,2092779,2092779,2092779,2092779,4095858,4095858,4095858,4095858,5253403,3074018,3174623,2258788,2029626]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519584,130519585,130519584,130519584,130519585,130519585,130519585,113693081,130519585,130519585,125145046,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,75336811,126100167,122531294,168573188,187077190],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3455411,2982626,2982626,3124740,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5316553,3097997,3197924,2261737,2029626]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,131574278,114686711,215425037,215425037,215425037,215425037,114686711,114686711,114686711,114686711,77389175,132744555,129223530,168971262,187077190],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,2959464,3420862,1735276,1735276,1735276,1735276,3420862,3420862,3420862,3420862,5174581,2933765,3011087,2255108,2029626]⟩,
⟨65075,126621472105,22187430862,0,0,0,0,[131285217,131285217,131285217,131285217,131285217,131285217,131285217,121172708,131285217,131285217,125604246,104493564,196278450,196278450,196278450,196278450,104493564,104493564,104493564,104493564,75483399,129548372,125881909,168601620,187077190],[2965812,2965812,2965812,2965812,2965812,2965812,2965812,3235963,2965812,2965812,3111883,3775283,1918491,1918491,1918491,1918491,3775283,3775283,3775283,3775283,5306413,3003954,3104108,2261263,2029626]⟩]
private theorem success : checkAll pk2_12_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_0_0 lg mn ≤ 118066157582727052 := by decide +kernel
theorem cert : Cert pk2_12_12_0_0 ![5000000000000,1490000000000,0,0] 118066157582727052 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_0_0 118066157582727052 ≤ 120653329140401588 := by decide +kernel
end pk2_12_12_0_0_v

namespace pk2_12_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190817200553,0,0,486936535],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192358046],
![112552665264,19877078938,0,0],
![0,0,0,0],
![0,0,0,0],
![536539252914,39353739521,0,675383024],
![0,13514115664,1507201614,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,1326368712395,79473170997,1361732184],
![7503120577843,0,0,0],
![43648849150788,0,0,0],
![0,0,37256799490,0],
![22585740467914,0,29525007734,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127952187037,95433686511,28071665313,481591974]
  | some i => match i.val with
    | 1 => ![440665622100,115282640511,20185051458,406538938]
    | 3 => ![415912114209,115282640511,20185051458,432358934]
    | 4 => ![415912114209,115282640511,20185051458,432358934]
    | 5 => ![973291497763,91557708941,20155030565,561270985]
    | 7 => ![1171740003255,91557708941,20155030565,561270985]
    | 9 => ![918162091973,91557708941,20155030565,598050304]
    | 10 => ![1065309967642,93661911323,20181660440,561270985]
    | 12 => ![849986743615,93104669910,21526987046,648346902]
    | 13 => ![1231643455480,91557708941,20155030565,561270985]
    | 15 => ![995932944571,92075455206,20155030565,561270985]
    | 16 => ![821097321865,94234413188,20155030565,671423823]
    | 17 => ![1077041058990,93930174174,20155030565,561270985]
    | 18 => ![1044552768799,93187253117,22885466635,522080584]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863447,100334165,3946940,[67478977,67478977,67478977,67478977,67478977,67478977,67478977,55833362,79506135,79506135,62445033,75623200,136839670,136839670,136839670,136839670,75623200,75623200,75623200,75623200,60738826,114243557,119209324,166063633,186574215],[5962657,5962657,5962657,5962657,5962657,5962657,5962657,7244217,5028140,5028140,6456640,5296742,2843834,2843834,2843834,2843834,5296742,5296742,5296742,5296742,6644697,3436271,3290937,2303529,2035701]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,113994462,119209324,165988896,186574215],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3444932,3290937,2304774,2035701]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,113994462,119209324,165988896,186574215],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3444932,3290937,2304774,2035701]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,116031130,116031130,79112747,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,66059558,117683150,119209324,167095636,186574215],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3379925,3379925,5055353,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6091497,3333669,3290937,2286343,2035701]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,96374955,136118666,136118666,88789750,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,69148688,119680122,119209324,167694800,186574215],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4114310,2859668,2859668,4483620,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5811098,3277755,3290937,2276365,2035701]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112946,98112947,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,76424453,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65201390,117128387,119209324,166929187,186574215],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,5241316,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6173660,3349202,3290937,2289115,2035701]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,83599867,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,67491953,118609124,119209324,167373462,186574215],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,4775953,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5961479,3307742,3290937,2281716,2035701]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,73099999,82819159,155565717,155565717,155565717,155565717,82819159,82819159,82819159,82819159,64140145,116442344,120826824,166723349,186574215],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,5488618,4822387,2478354,2478354,2478354,2478354,4822387,4822387,4822387,4822387,6282612,3368411,3245648,2292543,2035701]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003973,104003973,104003973,104003973,104003973,104003973,104003973,100870191,136118666,136118666,91710842,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,70081170,120282926,119209324,167875663,186574215],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,3924280,2859668,2859668,4336079,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5728935,3260877,3290937,2273353,2035701]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423393,83182166,118450550,118450550,80216818,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,66412004,117910989,119209324,167163996,186574215],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3312182,3312182,4978979,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6059505,3327290,3290937,2285205,2035701]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788,87740788,87740788,87740788,87740788,87740788,87740788,70062265,99767946,99767946,71691251,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,63690440,116151631,119209324,166636125,186574215],[4536601,4536601,4536601,4536601,4536601,4536601,4536601,5730440,3970876,3970876,5600763,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6328781,3376551,3290937,2293995,2035701]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,127117622,127117622,84171926,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67674568,118727176,119209324,167408881,186574215],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3069509,3069509,4741929,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5944903,3304437,3290937,2281126,2035701]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806,111618806,111618806,111618806,111618806,111618806,111618806,86830657,123645964,123645964,82587679,87703578,164740504,164740504,164740504,164740504,87703578,87703578,87703578,87703578,67168839,118400246,122428084,167310791,186574215],[3527535,3527535,3527535,3527535,3527535,3527535,3527535,4583799,3166714,3166714,4836154,4538481,2325564,2325564,2325564,2325564,4538481,4538481,4538481,4538481,5990808,3313591,3200814,2282760,2035701]⟩,
⟨65075,95389975859,28057911122,0,0,0,0,[120530697,120530697,120530697,120530697,120530697,120530697,120530697,93089053,132557855,132557855,86654507,104941751,189891391,189891391,189891391,189891391,104941751,104941751,104941751,104941751,68467067,119239488,128505477,167562594,186574215],[3253939,3253939,3253939,3253939,3253939,3253939,3253939,4266467,2937865,2937865,4594276,3759700,1995635,1995635,1995635,1995635,3759700,3759700,3759700,3759700,5872969,3290092,3030650,2278567,2035701]⟩]
private theorem success : checkAll pk2_12_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_12_0 lg mn ≤ 111031405943772851 := by decide +kernel
theorem cert : Cert pk2_12_12_12_0 ![5000000000000,1490000000000,0,0] 111031405943772851 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_12_0 111031405943772851 ≤ 113621929324423360 := by decide +kernel
end pk2_12_12_12_0_v

namespace pk2_12_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190817200553,0,0,486936535],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192358046],
![112552665264,19877078938,0,0],
![0,0,0,0],
![0,0,0,0],
![1606546206032,21277177035,4757720466,0],
![3132258026,76585371980,0,390640479],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,1469476,0,0],
![0,0,0,0],
![0,0,0,0],
![1978491067401,224436992612,0,1237942033],
![9054127385071,257053061535,85429732119,0],
![14253680288,0,0,64404411],
![41815573631234,566952821282,28433170705,0],
![22632705171067,232984890925,29594233871,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127952262654,95975787015,27969768488,481591920]
  | some i => match i.val with
    | 1 => ![440665607418,115282640511,20185051458,406538938]
    | 3 => ![415912191064,115282640511,20185051458,432358934]
    | 4 => ![415912191064,115282640511,20185051458,432358934]
    | 5 => ![973291483081,91557708941,20155030739,652472950]
    | 7 => ![1171739988574,91557708941,20155030739,652472950]
    | 9 => ![918162077291,91557708941,20155030739,652472950]
    | 10 => ![1065309952961,93661911323,20181660440,652472950]
    | 12 => ![849986820471,93104669910,21526986868,648346902]
    | 13 => ![1231643440799,91557708941,20155030739,652472950]
    | 15 => ![995932929889,92075455206,20155030739,652472950]
    | 16 => ![821097307184,94234413188,20155030739,671423823]
    | 17 => ![1077041044308,93930174174,20155030739,652472950]
    | 18 => ![1044552754118,93187253117,22885466257,592531393]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863447,100334165,3946940,[67478977,67478977,67478977,67478977,67478977,67478977,67478977,55833362,79506135,79506135,114622104,86762330,168250965,168250965,168250965,168250965,86762330,86762330,86762330,86762330,67388104,133850054,130061845,166528777,187077190],[5962657,5962657,5962657,5962657,5962657,5962657,5962657,7244217,5028140,5028140,3423109,4587863,2267103,2267103,2267103,2267103,4587863,4587863,4587863,4587863,5970905,2909487,2992678,2295783,2029626]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002778,133850054,130061845,166454040,187077190],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,133850054,130061845,166454040,187077190],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,116031130,116031130,131289819,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,72708836,133850054,130061845,167560780,187077190],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3379925,3379925,2965711,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5519757,2909487,2992678,2278597,2029626]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,96374955,136118666,136118666,140966821,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,75797966,133850054,130061845,168159944,187077190],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4114310,2859668,2859668,2753201,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5284653,2909487,2992678,2268619,2029626]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,128601524,89576311,168250965,168250965,168250965,168250965,89576311,89572457,89572457,89572457,71850668,133850054,130061845,167394331,187077190],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3027961,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5588072,2909487,2992678,2281369,2029626]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,135776939,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,74141231,133850054,130061845,167838606,187077190],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,2867172,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5405729,2909487,2992678,2273970,2029626]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,125277070,94506413,177518802,177518802,177518802,177518802,94506413,94506413,94506413,94506413,70789423,135514666,131679345,167188493,187077190],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3121044,4194878,2145074,2145074,2145074,2145074,4194878,4194878,4194878,4194878,5672554,2872932,2957157,2284797,2029626]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,100870191,136118666,136118666,143887914,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,76730448,133850054,130061845,168340807,187077190],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,3924280,2859668,2859668,2689053,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5220148,2909487,2992678,2265607,2029626]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423393,83182166,118450550,118450550,132393890,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,73061282,133850054,130061845,167629140,187077190],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3312182,3312182,2941465,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5491700,2909487,2992678,2277458,2029626]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788,87740788,87740788,87740788,87740788,87740788,87740788,70062265,99767946,99767946,123868323,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,70339718,133850054,130061845,167101269,187077190],[4536601,4536601,4536601,4536601,4536601,4536601,4536601,5730440,3970876,3970876,3160488,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5708353,2909487,2992678,2286249,2029626]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,127117622,127117622,136348997,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,74323846,133850054,130061845,167874025,187077190],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3069509,3069509,2854610,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5391192,2909487,2992678,2273380,2029626]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806,111618806,111618806,111618806,111618806,111618806,111618806,86830657,123645964,123645964,134764751,99390832,186693589,186693589,186693589,186693589,99390832,99390832,99390832,99390832,73818117,135837280,133280605,167775935,187077190],[3527535,3527535,3527535,3527535,3527535,3527535,3527535,4583799,3166714,3166714,2889400,3986818,2034259,2034259,2034259,2034259,3986818,3986818,3986818,3986818,5431451,2865847,2921993,2275014,2029626]⟩,
⟨65075,95931832500,27956060135,0,0,0,0,[120530697,120530697,120530697,120530697,120530697,120530697,120530697,93089053,132557855,132557855,138831578,105087507,220827226,220827226,220827226,202924354,105087507,105087507,105087507,105087507,75116345,139095080,139237891,168027738,187077190],[3253939,3253939,3253939,3253939,3253939,3253939,3253939,4266467,2937865,2937865,2800091,3754632,1690788,1690788,1690788,1838221,3754632,3754632,3754632,3754632,5331804,2794305,2791169,2270820,2029626]⟩]
private theorem success : checkAll pk2_12_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_4_4_0 lg mn ≤ 115339471440021829 := by decide +kernel
theorem cert : Cert pk2_12_4_4_0 ![5000000000000,1490000000000,0,0] 115339471440021829 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_4_4_0 115339471440021829 ≤ 117918726897474545 := by decide +kernel
end pk2_12_4_4_0_v

namespace pk2_12_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231651,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148180555613,48223887075,5072787899,177252895],
![0,0,0,587384194],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,521904415321,78913215924,1452678753],
![7505901973906,0,0,0],
![43648849150788,804340450964,2121227008,0],
![0,0,33408743007,0],
![22582959071854,0,28531759478,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077681565843,134006776874,20821210076,422803784]
  | some i => match i.val with
    | 1 => ![440665799946,116680954273,19869477084,406635238]
    | 3 => ![440665799946,116680954273,19869477084,406635238]
    | 4 => ![440665799946,116680954273,19869477084,406635238]
    | 5 => ![1874323880645,116202602097,20463971726,457079721]
    | 7 => ![1890443822368,116202602097,20463971726,453337077]
    | 9 => ![1726911039145,116202602097,22134741637,497422904]
    | 10 => ![2051107012234,116232945096,20525335231,436229438]
    | 12 => ![1910747337526,118510000334,24071965973,448623326]
    | 13 => ![2457983681407,116202602097,20463971726,439327475]
    | 15 => ![1968840659964,116202602097,20463971726,439327475]
    | 16 => ![2292536684680,120359177067,22940962106,368352206]
    | 17 => ![2125075585584,117304959858,21265519501,398862845]
    | 18 => ![2449103305869,123458822223,26796660696,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,113994462,124880455,165988896,186574215],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3132149,2304774,2035701]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353501,113994463,124880455,165988896,186574215],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3132149,2304774,2035701]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,113994462,124880455,165988896,186574215],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3132149,2304774,2035701]⟩,
⟨53888,116149548592,11604538870,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,98623971,91816082,136686555,136686555,136686555,136686555,91816082,91816082,91816082,91816082,70925659,120828847,125616581,168039459,186574215],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,4019236,4330763,2847197,2847197,2847197,2847197,4330763,4330763,4330763,4330763,5661709,3245591,3111537,2270625,2035701]⟩,
⟨49888,116149548592,9533881088,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,99410035,91816082,137775991,137775991,137775991,137775991,91816082,91816082,91816082,91816082,71176589,120991062,125616581,168088129,186574215],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3986006,4330763,2823272,2823272,2823272,2823272,4330763,4330763,4330763,4330763,5641733,3241049,3111537,2269815,2035701]⟩,
⟨53272,116149548592,12686470180,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,91435625,91816082,126723965,126723965,126723965,126723965,91816083,91816083,91816083,91816083,68630968,119345441,127586297,167594384,186574215],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,4349980,4330763,3080531,3080531,3080531,3080531,4330763,4330763,4330763,4330763,5858091,3287126,3056387,2278037,2035701]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619600,138619600,138619600,138619600,138619600,107244501,92036715,148634063,148634063,148634063,148634063,92036715,92036715,92036715,92036715,73677538,122607803,125688911,168573210,186574215],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,3679632,4319619,2593788,2593788,2593788,2593788,4319619,4319619,4319619,4319619,5442642,3195782,3109512,2261737,2035701]⟩,
⟨51784,118455908850,9455379039,0,0,0,0,[129133696,129133696,129133696,129133696,129133696,129133696,129133696,129133696,129133696,129133696,100400100,101599234,139148158,139148158,139148158,139148158,101599234,101599234,101599234,101599234,71492642,121195374,129869732,168149430,186574215],[3013060,3013060,3013060,3013060,3013060,3013060,3013060,3013060,3013060,3013060,3944152,3893460,2793139,2793139,2793139,2793139,3893460,3893460,3893460,3893460,5616573,3235329,2996897,2268794,2035701]⟩,
⟨46746,116149548592,7490758560,0,0,0,0,[138205169,138205169,138205169,138205169,138205169,138205169,138205169,138205169,138205169,138205169,127085146,91816082,172465344,172465344,172465344,172465344,91816082,91816082,91816082,91816082,80011144,126702170,125616581,169801669,186574215],[2813848,2813848,2813848,2813848,2813848,2813848,2813848,2813848,2813848,2813848,3070418,4330763,2206111,2206111,2206111,2206111,4330763,4330763,4330763,4330763,4993206,3081142,3111537,2241279,2035701]⟩,
⟨49416,116149548592,9374748573,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,103232912,91816082,143074255,143074255,143074255,143074255,91816082,91816082,91816083,91816083,72396943,121779960,125616581,168324828,186574215],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,3824399,4330763,2706921,2706921,2706921,2706921,4330763,4330763,4330763,4330763,5544585,3218961,3111537,2265873,2035701]⟩,
⟨48940,120304253734,9178366776,0,0,0,0,[154936095,154936095,154936095,154936095,154936095,154936095,154936095,154936095,154936095,154936095,119017404,100723194,164950557,164950557,164950557,164950557,100723194,100723194,100723194,100723194,77435728,125037290,128536601,169302144,186574215],[2488839,2488839,2488839,2488839,2488839,2488839,2488839,2488839,2488839,2488839,3296311,3930494,2322066,2322066,2322066,2322066,3930494,3930494,3930494,3930494,5171361,3127757,3029779,2249597,2035701]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618593,143618593,143618593,143618592,110851443,94698049,153633055,153633055,153633055,153633055,94698049,94698049,94698049,94698049,74828959,123352141,126561377,168796539,186574215],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,3554217,4185199,2510539,2510539,2510539,2510539,4185199,4185199,4185199,4185199,5351684,3174940,3085084,2258017,2035701]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,126652104,114586374,175531767,175531767,175531767,175531767,114586374,114586374,114586374,114586374,79872907,126612807,133081370,169774857,186574215],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,3082543,3424351,2169074,2169074,2169074,2169074,3424351,3424351,3424351,3424351,5002769,3083644,2926368,2241725,2035701]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,108540365,92992851,150430048,150430048,150430048,150430048,92992851,92992851,92992851,92992851,74091208,122875221,126002362,168653445,186574215],[2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,3634574,4271326,2563879,2563879,2563879,2563879,4271326,4271326,4271326,4271326,5409711,3188294,3100736,2260400,2035701]⟩]
private theorem success : checkAll pk2_12_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_8_8_0 lg mn ≤ 120147036167242827 := by decide +kernel
theorem cert : Cert pk2_12_8_8_0 ![5000000000000,1490000000000,0,0] 120147036167242827 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_8_8_0 120147036167242827 ≤ 122739311015326560 := by decide +kernel
end pk2_12_8_8_0_v

namespace pk2_13_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1270690248259,26882655514,7103894969,0],
![2712822261,65118785488,1859521731,610146326],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973598,243449195002,81555204531,1497163227],
![9052274136868,241306065859,0,0],
![41829765473686,0,0,0],
![0,566591745290,30022818676,0],
![22635039692874,233345966918,28004585901,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935940993524,114563855757,19823862092,449869578]
  | some i => match i.val with
    | 1 => ![440665876802,116750052667,19853882814,406539280]
    | 3 => ![440665876802,116750052667,19853882814,406539280]
    | 4 => ![440665876802,116750052667,19853882814,406539280]
    | 5 => ![1874323865966,114027033570,19823862092,456138529]
    | 7 => ![1890443807688,114027033570,19823862092,451623830]
    | 9 => ![1726911116002,114027033570,21032957592,497422904]
    | 10 => ![2051106997554,116232945096,20525335249,424585224]
    | 12 => ![1987386692887,115309453772,23145110587,429103491]
    | 13 => ![2458749090712,114080026097,19823862092,449869578]
    | 15 => ![1968840645284,115040665483,19823862092,449869578]
    | 16 => ![2275491154507,120021716373,22770392293,371191531]
    | 17 => ![2125075570905,117304959858,21265519519,398862879]
    | 18 => ![2449103291190,123458822223,28583036699,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,133850054,130061845,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,133850054,130061845,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,116696752892,19843875872,135946601,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772198,80772199,80772199,80772199,80772199,80772199,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,133850054,130061845,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,153361249,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77574937,133850054,130061845,168504603,187077190],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,2515065,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5161731,2909487,2992678,2262879,2029626]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,154147314,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77825867,133850054,130061845,168553273,187077190],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,2501975,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5144373,2909487,2992678,2262069,2029626]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,146172903,105235633,202586354,202586354,202586354,202586354,105235633,105235633,105235633,105235633,75280246,133850055,131487379,168059528,187077190],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2638873,3749481,1842303,1842303,1842303,1842303,3749481,3749481,3749481,3749481,5320466,2909487,2961373,2270291,2029626]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619601,138619600,138619600,138619600,138619600,161981780,106025487,199155982,199155982,199155982,199155982,106025487,106025487,106025487,106025487,80326816,134700974,130888683,169038354,187077190],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2371505,3722018,1883736,1883736,1883736,1883736,3722018,3722018,3722018,3722018,4971370,2890801,2974520,2253990,2029626]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,158874566,115445983,216851237,216851237,216851237,216851237,115445983,115445983,115445983,115445983,79334919,135413963,133977005,168845967,187077190],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2423251,3396308,1723531,1723531,1723531,1723531,3396308,3396308,3396308,3396308,5039984,2875143,2906700,2257194,2029626]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,181859745,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,86672336,133850054,130061845,170269124,187077190],[3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,2092643,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4593215,2909487,2992678,2233494,2029626]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059793,133059793,133059793,133059793,157970190,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,79046221,133850054,130061845,168789972,187077190],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2438311,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5059955,2909487,2992678,2258127,2029626]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,172923486,114098680,214320492,214320492,214320492,214320492,114098680,114098680,114098680,114098680,83819669,137424697,133535319,169715824,187077190],[2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2200577,3441308,1744372,1744372,1744372,1744372,3441308,3441308,3441308,3441308,4762880,2830987,2916399,2242708,2029626]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618593,165588722,108686821,204154974,204154974,204154974,204154974,108686821,108686821,108686821,108686821,81478237,135598852,131761148,169261683,187077190],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2311438,3629482,1828087,1828087,1828087,1828087,3629482,3629482,3629482,3629482,4902139,2871083,2955360,2250271,2029626]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,181389383,134998067,250671240,251394156,250671240,250671240,134998067,134998067,134998067,134998067,86522185,144475704,140386769,170240001,187077190],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2098324,2884277,1445019,1441315,1445019,1445019,2884277,2884277,2884277,2884277,4602146,2676145,2765939,2233979,2029626]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,156365898,103503336,170456466,194418429,194418429,194418429,103503336,103503336,103503336,103503336,78534092,133850054,130061845,168690640,187077190],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2465028,3812967,2230374,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5095381,2909487,2992678,2259781,2029626]⟩]
private theorem success : checkAll pk2_13_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_0_0_0 lg mn ≤ 121724754853816031 := by decide +kernel
theorem cert : Cert pk2_13_0_0_0 ![5000000000000,1490000000000,0,0] 121724754853816031 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_0_0_0 121724754853816031 ≤ 124221488131883663 := by decide +kernel
end pk2_13_0_0_0_v

namespace pk2_13_12_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68152277],
![0,691035378,0,0],
![0,0,0,0],
![0,0,0,0],
![399708851211,42038484709,0,92927720],
![0,14861428482,5631132586,630714234],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,310725655237,0,339547535],
![7504528859776,211007740147,80523936687,1096343030],
![970475395748,572345223583,0,0],
![42678471748122,0,34200490870,0],
![22584234192902,232692957312,28721203879,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496927003600,117192194180,18867165990,476717862]
  | some i => match i.val with
    | 1 => ![440665622100,121107578497,18870467269,406539159]
    | 3 => ![415912114209,121569265734,18870467269,431080132]
    | 4 => ![415912114209,121569265734,18870467269,431080132]
    | 5 => ![1429990659603,106308830613,18840446378,499270619]
    | 7 => ![1449444219847,106308830613,18840446378,492715719]
    | 9 => ![1330449439849,106308830613,18840446378,539825035]
    | 10 => ![1564997075982,106308830613,18840446378,465947494]
    | 12 => ![1379959121361,107231889256,21754895824,519110369]
    | 13 => ![1851309365737,106308830613,18840446378,465947494]
    | 15 => ![1486145488437,106308830613,18840446378,480350381]
    | 16 => ![1652244480308,108222550956,19890762560,430544857]
    | 17 => ![1605330382397,107051226947,19325993399,441437149]
    | 18 => ![1737176214736,109937575131,25003263447,410825906]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,114243557,123759296,166063633,186574215],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3436271,3163540,2303529,2035701]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956849,76956849,76956849,76956849,60353500,113994462,123759296,165988896,186574215],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3444932,3163540,2304774,2035701]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956849,105951815,105951815,105951815,105951815,76956849,76956849,76956849,76956849,60353500,113994462,123759296,165988896,186574215],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3444932,3163540,2304774,2035701]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,89222161,87986220,148761661,148761661,148761661,148761661,87986220,87986220,87986220,87986220,68549854,119293005,123759296,167578651,186574215],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,4461779,4524205,2591663,2591663,2591663,2591663,4524205,4524205,4524205,4524205,5865454,3288594,3163540,2278299,2035701]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422,117845422,117845422,117845422,117845422,117845422,117845422,108768140,117845422,117845422,90170781,87986220,150343311,150343311,150343311,150343311,87986220,87986220,87986220,87986220,68852676,119488765,123759296,167637386,186574215],[3329125,3329125,3329125,3329125,3329125,3329125,3329125,3626654,3329125,3329125,4413866,4524205,2565324,2565324,2565324,2565324,4524205,4524205,4524205,4524205,5837967,3283113,3163540,2277321,2035701]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,84368205,87986220,140668575,140668575,140668575,140668575,87986220,87986220,87986220,87986220,67000355,118291330,123759296,167278112,186574215],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,4730256,4524205,2759750,2759750,2759750,2759750,4524205,4524205,4524205,4524205,6006101,3316640,3163540,2283304,2035701]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,109283336,127240336,127240336,95805530,87986220,159738225,159738225,159738225,159738225,87986220,87986220,87986220,87986220,70651422,120651566,123759296,167986268,186574215],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3608741,3066073,3066073,4138381,4524205,2408868,2408868,2408868,2408868,4524205,4524205,4524205,4524205,5683540,3250555,3163540,2271511,2035701]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002,112196002,112196002,112196002,112196002,112196002,112196002,103553878,112196002,112196002,86782452,94698049,144693891,144693891,144693891,144693891,94698049,94698049,94698049,94698049,67771040,118789540,127194955,167427593,186574215],[3507466,3507466,3507466,3507466,3507466,3507466,3507466,3810831,3507466,3507466,4586666,4185199,2671353,2671353,2671353,2671353,4185199,4185199,4185199,4185199,5936147,3302691,3067344,2280815,2035701]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240337,127240337,127240337,127240337,127240337,127240337,127240337,109283336,127240337,127240337,109767061,87986220,165271414,165271414,165271414,165271414,87986220,87986220,87986220,87986220,75108275,123532705,123759296,168850714,186574215],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3608741,3066073,3066073,3591921,4524205,2316722,2316722,2316722,2316722,4524205,4524205,4524205,4524205,5332362,3169885,3163540,2257115,2035701]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,109283336,120829392,120829392,91960464,87986220,153327281,153327281,153327281,153327281,87986220,87986220,87986220,87986220,69423985,119858089,123759296,167748196,186574215],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3608741,3245576,3245576,4323471,4524205,2515631,2515631,2515631,2515631,4524205,4524205,4524205,4524205,5786110,3272772,3163540,2275476,2035701]⟩,
⟨48940,108173087259,11701783050,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,100059992,91762637,166831765,166831765,166831765,166831765,91762637,91762637,91762637,91762637,72009548,121529528,124997319,168249689,186574215],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3958530,4333463,2290737,2290737,2290737,2290737,4333463,4333463,4333463,4333463,5575424,3225973,3128876,2267124,2035701]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519584,130519585,130519585,116942536,130519585,130519585,97772310,89732007,163017473,163017473,163017473,163017473,89732007,89732007,89732007,89732007,71279265,121057436,124331617,168108044,186574215],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3354406,2982626,2982626,4055239,4436027,2354258,2354258,2354258,2354258,4436027,4436027,4436027,4436027,5633559,3239191,3147516,2269483,2035701]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,104201542,104301572,173737043,173737043,173737043,173737043,104301572,104301572,104301572,104301572,73331629,122384190,131023854,168506118,186574215],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,3785437,3781959,2190751,2190751,2190751,2190751,3781959,3781959,3781959,3781959,5470178,3202043,2971552,2262854,2035701]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977,121705977,121705977,121705977,121705977,121705977,121705977,112331328,121705977,121705977,92486210,87986220,154203866,154203866,154203866,154203866,87986220,87986220,87986220,87986220,69591816,119966583,123759296,167780748,186574215],[3221032,3221032,3221032,3221032,3221032,3221032,3221032,3502760,3221032,3221032,4296916,4524205,2501033,2501033,2501033,2501033,4524205,4524205,4524205,4524205,5770876,3269734,3163540,2274934,2035701]⟩]
private theorem success : checkAll pk2_13_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_12_8_0 lg mn ≤ 112151922308484460 := by decide +kernel
theorem cert : Cert pk2_13_12_8_0 ![5000000000000,1490000000000,0,0] 112151922308484460 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_12_8_0 112151922308484460 ≤ 114661213822656681 := by decide +kernel
end pk2_13_12_8_0_v

namespace pk2_13_13_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68152277],
![0,2833991865,0,0],
![0,0,0,0],
![0,0,0,0],
![961047699770,25786506889,1465779420,638389599],
![1342842250,55361874735,5913859566,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2273326796463,259594494640,77733616097,330939963],
![8446638587887,238862473944,0,1060269334],
![0,0,0,159090973],
![42599908295892,570513877511,35625756250,0],
![22638397592364,233959099253,28790430018,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394949395809,103759036623,18840446549,512838415]
  | some i => match i.val with
    | 1 => ![440665607420,121107578497,18870467269,406539159]
    | 3 => ![415912191066,121984571685,18870467269,431080132]
    | 4 => ![415912191066,121984571685,18870467269,431080132]
    | 5 => ![1429990644923,104168242352,18840446549,499270827]
    | 7 => ![1449444205168,104212280509,18840446549,498334255]
    | 9 => ![1330449425170,103856770169,18840446549,539825035]
    | 10 => ![1564997061302,106308830613,18840446549,462924048]
    | 12 => ![1446900188886,104436349511,20945328327,493572877]
    | 13 => ![1851309351058,103955584290,18840446549,503788880]
    | 15 => ![1486145473758,105058604088,18840446549,480350381]
    | 16 => ![1652244465628,108078261900,19890762731,429036269]
    | 17 => ![1605330367718,107051226947,19325993570,441436979]
    | 18 => ![1737176291594,109937575131,25003263284,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,92126086,84348781,153603424,153603424,153603424,153603424,84348781,84348781,84348781,84348781,64796372,126100166,122531294,166528777,187077190],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,4315105,4731411,2511032,2511032,2511032,2511032,4731411,4731411,4731411,4731411,6215241,3097997,3197924,2295783,2029626]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,126100166,122531294,166454040,187077190],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,126100167,122531294,166454040,187077190],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3097997,3197924,2297028,2029626]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,116594897,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72607400,126100166,122531294,168043795,187077190],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,3364139,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5527832,3097997,3197924,2270553,2029626]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592,116489592,116489592,116489592,116489592,116489592,116489592,108768140,117845422,117845422,117543516,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,72910222,126100166,122531294,168102530,187077190],[3367088,3367088,3367088,3367088,3367088,3367088,3367088,3626654,3329125,3329125,3337579,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5503725,3097997,3197924,2269575,2029626]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,111740941,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,71057901,126100166,122531294,167743256,187077190],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,3523288,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5651181,3097997,3197924,2275558,2029626]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,117439392,127240336,127240336,123178265,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,74708968,126100166,122531294,168451412,187077190],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3340494,3066073,3066073,3179809,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5360534,3097997,3197924,2263765,2029626]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579,117638579,117638579,117638579,117638579,117638579,117638579,108577229,117638579,117638579,117419459,101842175,191298138,191298138,191298138,191298138,101842175,101842175,101842175,101842175,72870620,128653850,125012704,168094849,187077190],[3334917,3334917,3334917,3334917,3334917,3334917,3334917,3633292,3334917,3334917,3341052,3883190,1978645,1978645,1978645,1978645,3883190,3883190,3883190,3883190,5506878,3026496,3128446,2269703,2029626]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,115173299,115173299,106519812,127240336,127240336,137139796,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,79165821,126100166,122531294,169315858,187077190],[3403943,3403943,3403943,3403943,3403943,3403943,3403943,3704830,3066073,3066073,2837244,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5051681,3097997,3197924,2249369,2029626]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,111522264,120829392,120829392,119333200,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,73481531,126100166,122531294,168213340,187077190],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3530892,3245576,3245576,3287469,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5458245,3097997,3197924,2267730,2029626]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,127432728,98049399,184173871,184173871,184173871,184173871,98049399,98049399,98049399,98049399,76067094,127374249,123769317,168714833,187077190],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3060686,4043525,2064693,2064693,2064693,2064693,4043525,4043525,4043525,4043525,5266036,3062324,3163260,2259378,2029626]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,120466049,130519585,130519585,125145046,96018769,180359580,180359580,180359580,180359580,96018769,96018769,96018769,96018769,75336811,126689158,123103615,168573188,187077190],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3255749,2982626,2982626,3124740,4129367,2110763,2110763,2110763,2110763,4129367,4129367,4129367,4129367,5316553,3081506,3181899,2261737,2029626]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,131574278,116432497,218704285,218704285,218704285,218704285,116432497,116432497,116432497,116432497,77389175,133576313,129795852,168971262,187077190],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,2959464,3368687,1708271,1708271,1708271,1708271,3368687,3368687,3368687,3368687,5174581,2915499,2998519,2255108,2029626]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793,113414793,113414793,113414793,113414793,113414793,113414793,103936882,113414793,113414793,114886177,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,72061936,126100166,122531294,167937997,187077190],[3465088,3465088,3465088,3465088,3465088,3465088,3465088,3794640,3465088,3465088,3413927,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5571254,3097997,3197924,2272315,2029626]⟩]
private theorem success : checkAll pk2_13_13_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_0_0 lg mn ≤ 113176320363545808 := by decide +kernel
theorem cert : Cert pk2_13_13_0_0 ![5000000000000,1490000000000,0,0] 113176320363545808 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_0_0 113176320363545808 ≤ 115608673276470395 := by decide +kernel
end pk2_13_13_0_0_v

namespace pk2_13_13_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514817,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,924793110],
![112552665264,15415056272,0,0],
![0,0,0,0],
![0,0,0,0],
![536539252914,38944368961,0,0],
![0,16013043657,4578250366,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,298055387202,0,223690570],
![7503136700538,223798797879,77526366698,1070182418],
![43648849150788,0,4371464930,0],
![0,804514527317,60668540496,0],
![22585724345219,0,3688606097,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960716817108,103010857127,17107905943,569599601]
  | some i => match i.val with
    | 1 => ![440665799945,128890493608,17114002705,407817864]
    | 3 => ![440665799945,128890493608,17114002705,407818012]
    | 4 => ![440665799945,128890493608,17114002705,407818012]
    | 5 => ![973291497763,93930174174,17083981813,561267301]
    | 7 => ![1058758659232,93930174174,18101047838,514268738]
    | 9 => ![918162091973,95259754943,17108235391,598050304]
    | 10 => ![1065310006343,99463637110,18897688372,510666278]
    | 12 => ![849986743615,98650625968,20539503056,648346902]
    | 13 => ![1235315238385,93930174174,17083981813,504218639]
    | 15 => ![995932944571,93930174174,17083981813,548816676]
    | 16 => ![966806756875,93941216364,17083981813,565528213]
    | 17 => ![1077041058990,93930174174,17108765073,504218959]
    | 18 => ![1020487443004,94128262368,21108350582,535314334]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975814,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353501,113994462,122067307,165988896,186574215],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3444932,3210915,2304774,2035701]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,113994462,122067307,165988896,186574215],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3444932,3210915,2304774,2035701]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,113994462,122067307,165988896,186574215],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3444932,3210915,2304774,2035701]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,79112747,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66059558,117683150,122067307,167095636,186574215],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,5055353,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6091497,3333669,3210915,2286343,2035701]⟩,
⟨49888,93887139874,14356990481,0,0,0,0,[113136829,113136829,113136829,113136829,113136829,113136829,113136829,87896692,122246649,122246649,83280409,81542068,153166858,153166858,153166858,153166858,81542068,81542068,81542068,81542068,67389975,118543200,123266138,167353682,186574215],[3474753,3474753,3474753,3474753,3474753,3474753,3474753,4528727,3205894,3205894,4794953,4898343,2518302,2518302,2518302,2518302,4898343,4898343,4898343,4898343,5970736,3309588,3177349,2282046,2035701]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,76424453,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65201390,117128387,122067307,166929187,186574215],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,5241316,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6173660,3349202,3210915,2289115,2035701]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,83599867,84310644,158367291,158367291,158367291,158367291,84310644,84310644,84310644,84310644,67491953,118609124,124173761,167373462,186574215],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,4775953,4733679,2431698,2431698,2431698,2431698,4733679,4733679,4733679,4733679,5961479,3307742,3151936,2281716,2035701]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,73099999,88526750,160188558,160188558,160188558,160188558,88526750,88526750,88526750,88526750,64140145,116442344,126140736,166723349,186574215],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,5488618,4496903,2401368,2401368,2401368,2401368,4496903,4496903,4496903,4496903,6282612,3368411,3096861,2292543,2035701]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465,115090465,115090465,115090465,115090465,115090465,115090465,101145736,115377671,115377671,91889896,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,70138328,120319876,122067307,167886749,186574215],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,4327035,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5724385,3259842,3210915,2273168,2035701]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,80216818,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,66412004,117910989,122067307,167163996,186574215],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,4978979,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6059505,3327290,3210915,2285205,2035701]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,78796525,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65958612,117617894,122067307,167076057,186574215],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,5077227,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6100660,3335496,3210915,2286669,2035701]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,84171926,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67674568,118727176,122067307,167408881,186574215],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,4741929,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5944903,3304437,3210915,2281126,2035701]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213,109047213,109047213,109047213,109047213,109047213,109047213,85024750,121074371,121074371,81414166,92355918,173479360,173479360,173479360,173479360,92355918,92355918,92355918,92355918,66794225,118158077,126811245,167238131,186574215],[3616951,3616951,3616951,3616951,3616951,3616951,3616951,4691207,3238717,3238717,4905950,4303497,2193863,2193863,2193863,2193863,4303497,4303497,4303497,4303497,6024811,3320371,3078088,2283970,2035701]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274,102660273,102660274,102660274,102660273,102660274,102660274,80539507,114687431,114687431,78499567,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,65863816,117556613,122067307,167057670,186574215],[3848606,3848607,3848606,3848606,3848607,3848606,3848606,4957971,3420837,3420837,5097770,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6109264,3337212,3210915,2286975,2035701]⟩]
private theorem success : checkAll pk2_13_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_12_0 lg mn ≤ 104890314924746750 := by decide +kernel
theorem cert : Cert pk2_13_13_12_0 ![5000000000000,1490000000000,0,0] 104890314924746750 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_12_0 104890314924746750 ≤ 107327676220031260 := by decide +kernel
end pk2_13_13_12_0_v

namespace pk2_13_13_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514817,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192358046],
![112552665264,15415056272,0,0],
![0,0,0,0],
![0,0,0,0],
![1082602449081,80354944720,6326756764,0],
![1453441140,0,0,621695221],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335939631646,496498203529,80542962880,237854138],
![8447588666988,0,0,1155741920],
![0,0,0,0],
![42599908295892,804472976764,34831091679,0],
![22637336914370,0,29585094591,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036500069856,93930174174,17083981986,526508813]
  | some i => match i.val with
    | 1 => ![440665876802,128890493608,17114002705,407817864]
    | 3 => ![440665876802,128890493608,17114002705,407818012]
    | 4 => ![440665876802,128890493608,17114002705,407818012]
    | 5 => ![973291483083,93930174174,17083981986,561267301]
    | 7 => ![1048389671588,94273312768,18368644999,519970783]
    | 9 => ![918162077293,95259754943,17108235391,598050304]
    | 10 => ![1065310083201,99463637110,18897688372,510666278]
    | 12 => ![849986820473,97566692577,20539502611,648346902]
    | 13 => ![1235315223705,93930174174,17083981986,504218327]
    | 15 => ![995932929891,93930174174,17083981986,548816676]
    | 16 => ![966806742196,93941216364,17083981986,565528213]
    | 17 => ![1077041044310,93930174174,17108765073,504218327]
    | 18 => ![1018815567738,94193626652,21126742204,536233532]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975814,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,126100166,122531294,166454040,187077190],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,126100166,122531294,166454040,187077190],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,126100166,122531294,166454040,187077190],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3097997,3197924,2297028,2029626]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,105740591,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70117104,126100166,122531294,167560780,187077190],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,3731924,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5726075,3097997,3197924,2278597,2029626]⟩,
⟨49888,94230124108,14282683585,0,0,0,0,[112028795,112028795,112028795,112028795,112028795,112028795,112028795,87118573,124055953,124055953,109402617,88792057,166785079,166785079,166785079,166785079,88792057,88792057,88792057,88792057,71286110,127658887,124045900,167787519,187077190],[3513279,3513279,3513279,3513279,3513279,3513279,3513279,4568029,3155234,3155234,3604593,4483503,2291515,2291515,2291515,2291515,4483503,4483503,4483503,4483503,5633014,3054354,3155516,2274821,2029626]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,103052297,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,69258936,126100166,122531294,167394331,187077190],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3832034,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5801091,3097997,3197924,2281369,2029626]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,110227711,90597406,170176208,170176208,170176208,170176208,90597406,90597406,90597406,90597406,71549499,128267973,124637748,167838606,187077190],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,3575904,4392317,2235041,2235041,2235041,2235041,4392317,4392317,4392317,4392317,5612047,3037300,3138944,2273970,2029626]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,99727843,91308796,181446440,181446440,181446440,181446440,91308796,91308796,91308796,91308796,68197691,128548048,126604722,167188493,187077190],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3972571,4356386,2097635,2097635,2097635,2097635,4356386,4356386,4356386,4356386,5897420,3029458,3083870,2284797,2029626]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465,115090465,115090465,115090465,115090465,115090465,115090465,101145736,115377671,115377671,118517741,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,74195874,126100166,122531294,168351893,187077190],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,3310301,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5401379,3097997,3197924,2265422,2029626]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,106844663,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,70469550,126100166,122531294,167629140,187077190],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,3693535,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5698018,3097997,3197924,2277458,2029626]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,105424369,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70016158,126100166,122531294,167541201,187077190],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,3742919,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5734111,3097997,3197924,2278923,2029626]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,110799770,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,71732114,126100166,122531294,167874025,187077190],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,3556013,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5597510,3097997,3197924,2273380,2029626]⟩,
⟨50132,94150473839,14303607600,0,0,0,0,[108868586,108868586,108868586,108868586,108868586,108868586,108868586,84899308,120895743,120895743,107960495,98708807,185412488,185412488,185412488,185412488,98708807,98708807,98708807,98708807,70825750,127296910,127296910,167698228,187077190],[3623162,3623162,3623162,3623162,3623162,3623162,3623162,4698668,3243718,3243718,3654736,4015649,2049733,2049733,2049733,2049733,4015649,4015649,4015649,4015649,5669662,3064489,3064489,2276308,2029626]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329,110758329,110758329,110758329,110758329,110758329,110758329,86226384,115377671,115377671,108822855,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,71101036,126100166,122531294,167751622,187077190],[3557454,3557454,3557454,3557454,3557454,3557454,3557454,4619739,3398221,3398221,3624752,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5647747,3097997,3197924,2275419,2029626]⟩]
private theorem success : checkAll pk2_13_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_5_0 lg mn ≤ 106574398404180379 := by decide +kernel
theorem cert : Cert pk2_13_13_5_0 ![5000000000000,1490000000000,0,0] 106574398404180379 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_5_0 106574398404180379 ≤ 108977985946473105 := by decide +kernel
end pk2_13_13_5_0_v

namespace pk2_13_13_9_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68152277],
![0,691035378,0,0],
![0,0,0,0],
![0,0,0,0],
![399708851212,56899913190,0,723641952],
![0,0,5631132587,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,310725655237,80523936687,339547535],
![7504528859776,211007740147,0,1096343030],
![970475395748,805038180893,0,0],
![42678471748122,0,34200490870,0],
![22584234192902,0,28721203879,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281788876915,106308830613,18840446377,560184342]
  | some i => match i.val with
    | 1 => ![440665622099,121107578497,18870467269,406539159]
    | 3 => ![415912114208,121107578497,18870467269,431080132]
    | 4 => ![415912114208,121107578497,18870467269,431080132]
    | 5 => ![1429990659602,106308830613,18840446377,499270619]
    | 7 => ![1449444219846,106308830613,18840446377,492715719]
    | 9 => ![1330449439848,106308830613,18840446377,539825035]
    | 10 => ![1564997075981,106308830613,18840446377,465947494]
    | 12 => ![1379959121360,107231889256,21754895823,519110369]
    | 13 => ![1851309365736,106308830613,18840446377,465947494]
    | 15 => ![1486145488436,106308830613,18840446377,480350381]
    | 16 => ![1652244480307,108222550956,19890762559,430544857]
    | 17 => ![1605330382396,107051226947,19325993398,441437149]
    | 18 => ![1737176214735,109937575131,25003263446,410825906]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,114243557,123759296,166063633,186574215],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3436271,3163540,2303529,2035701]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956849,105951815,105951815,105951815,105951815,76956849,76956849,76956849,76956849,60353500,113994462,123759296,165988896,186574215],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3444932,3163540,2304774,2035701]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,113994462,123759296,165988896,186574215],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3444932,3163540,2304774,2035701]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,89222161,87986220,148761661,148761661,148761661,148761661,87986220,87986220,87986220,87986220,68549854,119293005,123759296,167578651,186574215],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,4461779,4524205,2591663,2591663,2591663,2591663,4524205,4524205,4524205,4524205,5865454,3288594,3163540,2278299,2035701]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422,117845422,117845422,117845422,117845422,117845422,117845422,108768140,117845422,117845422,90170781,87986220,150343311,150343311,150343311,150343311,87986220,87986220,87986220,87986220,68852676,119488765,123759296,167637386,186574215],[3329125,3329125,3329125,3329125,3329125,3329125,3329125,3626654,3329125,3329125,4413866,4524205,2565324,2565324,2565324,2565324,4524205,4524205,4524205,4524205,5837967,3283113,3163540,2277321,2035701]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,84368205,87986220,140668575,140668575,140668575,140668575,87986220,87986220,87986220,87986220,67000355,118291330,123759296,167278112,186574215],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,4730256,4524205,2759750,2759750,2759750,2759750,4524205,4524205,4524205,4524205,6006101,3316640,3163540,2283304,2035701]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,109283336,127240336,127240336,95805530,87986220,159738225,159738225,159738225,159738225,87986220,87986220,87986220,87986220,70651422,120651566,123759296,167986268,186574215],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3608741,3066073,3066073,4138381,4524205,2408868,2408868,2408868,2408868,4524205,4524205,4524205,4524205,5683540,3250555,3163540,2271511,2035701]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002,112196002,112196002,112196002,112196002,112196002,112196002,103553878,112196002,112196002,86782452,94698049,144693891,144693891,144693891,144693891,94698049,94698049,94698049,94698049,67771040,118789540,127194955,167427593,186574215],[3507466,3507466,3507466,3507466,3507466,3507466,3507466,3810831,3507466,3507466,4586666,4185199,2671353,2671353,2671353,2671353,4185199,4185199,4185199,4185199,5936147,3302691,3067344,2280815,2035701]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,109283336,127240336,127240336,109767061,87986220,165271414,165271414,165271414,165271414,87986220,87986220,87986220,87986220,75108275,123532705,123759296,168850714,186574215],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3608741,3066073,3066073,3591921,4524205,2316722,2316722,2316722,2316722,4524205,4524205,4524205,4524205,5332362,3169885,3163540,2257115,2035701]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,109283336,120829392,120829392,91960464,87986220,153327281,153327281,153327281,153327281,87986220,87986220,87986220,87986220,69423985,119858089,123759296,167748196,186574215],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3608741,3245576,3245576,4323471,4524205,2515631,2515631,2515631,2515631,4524205,4524205,4524205,4524205,5786110,3272772,3163540,2275476,2035701]⟩,
⟨48940,108173087259,11701783050,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,100059992,91762637,166831765,166831765,166831765,166831765,91762637,91762637,91762637,91762637,72009548,121529528,124997319,168249689,186574215],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3958530,4333463,2290737,2290737,2290737,2290737,4333463,4333463,4333463,4333463,5575424,3225973,3128876,2267124,2035701]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519584,116942536,130519585,130519585,97772310,89732007,163017473,163017473,163017473,163017473,89732007,89732007,89732007,89732007,71279265,121057436,124331617,168108044,186574215],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3354406,2982626,2982626,4055239,4436027,2354258,2354258,2354258,2354258,4436027,4436027,4436027,4436027,5633559,3239191,3147516,2269483,2035701]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,104201542,104301572,173737043,173737043,173737043,173737043,104301572,104301572,104301572,104301572,73331629,122384190,131023854,168506118,186574215],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,3785437,3781959,2190751,2190751,2190751,2190751,3781959,3781959,3781959,3781959,5470178,3202043,2971552,2262854,2035701]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393,104214393,104214393,104214393,104214393,104214393,104214393,96187069,104214393,104214393,81995356,87986220,136712282,136712282,136712282,136712282,87986220,87986220,87986220,87986220,66242885,117801663,123759296,167131194,186574215],[3784990,3784990,3784990,3784990,3784990,3784990,3784990,4122252,3784990,3784990,4871383,4524205,2846632,2846632,2846632,2846632,4524205,4524205,4524205,4524205,6074856,3330351,3163540,2285751,2035701]⟩]
private theorem success : checkAll pk2_13_13_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_9_0 lg mn ≤ 110152798195336783 := by decide +kernel
theorem cert : Cert pk2_13_13_9_0 ![5000000000000,1490000000000,0,0] 110152798195336783 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_9_0 110152798195336783 ≤ 112561657215667169 := by decide +kernel
end pk2_13_13_9_0_v

namespace pk2_13_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1270690248259,92604058219,8947822429,610688308],
![2712822261,8715549,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973598,242865583999,0,1496963549],
![9052274136868,241889676862,81555204532,0],
![41829765473686,0,0,0],
![0,566008134288,30022772267,0],
![22635039692874,233929577920,28004632309,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1813259195009,113374324173,19839456363,473240222]
  | some i => match i.val with
    | 1 => ![440665876802,116680954273,19869477084,406539280]
    | 3 => ![440665876802,116680954273,19869477084,406539280]
    | 4 => ![440665876802,116680954273,19869477084,406539280]
    | 5 => ![1874323865966,113890715493,19839456363,456138529]
    | 7 => ![1890443807688,114027033570,19839456363,451623830]
    | 9 => ![1726911116002,113374324173,21749071614,497422904]
    | 10 => ![2051106997554,116232945096,20525335404,424585308]
    | 12 => ![1987386692887,115309453772,23145110754,429103491]
    | 13 => ![2458730211800,114096391316,19839456363,449327596]
    | 15 => ![1968840645284,115040665483,19839456363,449327596]
    | 16 => ![2275906490584,120029937545,22774547833,371122385]
    | 17 => ![2125075570905,117304959858,21265518774,398863321]
    | 18 => ![2449103291190,123458822223,28583036866,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,133850054,130061845,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,133850054,130061845,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772198,80772199,80772199,80772199,80772199,80772199,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,133850054,130061845,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672093,153361249,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77574937,133850055,130061845,168504603,187077190],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,2515065,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5161731,2909487,2992678,2262879,2029626]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,154147314,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77825867,133850055,130061845,168553273,187077190],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,2501975,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5144373,2909487,2992678,2262069,2029626]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,146172903,105235633,202586354,202586354,202586354,202586354,105235633,105235633,105235633,105235633,75280246,133850054,132313092,168059528,187077190],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2638873,3749481,1842303,1842303,1842303,1842303,3749481,3749481,3749481,3749481,5320466,2909487,2943240,2270291,2029626]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619601,138619601,138619601,138619601,138619600,161981780,105969418,199050663,199050663,199050663,199050663,105969418,105969418,105969418,105969418,80326816,134682058,130870301,169038354,187077190],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2371505,3723967,1885008,1885008,1885008,1885008,3723967,3723967,3723967,3723967,4971370,2891216,2974924,2253990,2029626]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,158874566,115389913,216745918,216745918,216745918,216745918,115389913,115389913,115389913,115389913,79334919,136209941,133958624,168845967,187077190],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2423251,3397878,1724399,1724399,1724399,1724399,3397878,3397878,3397878,3397878,5039984,2857663,2907103,2257194,2029626]⟩,
⟨46746,114044285285,7944632776,0,0,0,0,[128315826,128315826,128315826,128315826,128315826,128315826,128315826,128315826,128315826,128315826,181858836,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,86672045,133850055,130061845,170269067,187077190],[3035960,3035960,3035960,3035960,3035960,3035960,3035960,3035960,3035960,3035960,2092654,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4593233,2909487,2992678,2233495,2029626]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,157970190,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,79046221,133850055,130061845,168789972,187077190],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2438311,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5059955,2909487,2992678,2258127,2029626]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,172943736,114057551,214243237,214243237,214243237,214243237,114057551,114057551,114057551,114057551,83826133,137410821,133521836,169717078,187077190],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2200332,3442739,1745008,1745008,1745008,1745008,3442739,3442739,3442739,3442739,4762496,2831292,2916695,2242687,2029626]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,165588722,108630752,204049655,170456466,204049655,202924354,108630752,108630752,108630752,108630752,81478237,135579935,131742767,169261683,187077190],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2311438,3631431,1828954,2230374,1828954,1838221,3631431,3631431,3631431,3631431,4902139,2871499,2955764,2250271,2029626]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,181389383,134941997,251394156,251394156,251394156,251394156,134941997,134941997,134941997,134941997,86522185,144456787,140368388,170240001,187077190],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2098324,2885508,1441315,1441315,1441315,1441315,2885508,2885508,2885508,2885508,4602146,2676560,2766343,2233979,2029626]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,150383529,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,76624378,133850054,130061845,168320234,187077190],[3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,2564654,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5227486,2909487,2992678,2265949,2029626]⟩]
private theorem success : checkAll pk2_13_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_1_0_0 lg mn ≤ 120818570527409243 := by decide +kernel
theorem cert : Cert pk2_13_1_0_0 ![5000000000000,1490000000000,0,0] 120818570527409243 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_1_0_0 120818570527409243 ≤ 123244354863528261 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514816,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,18316209015,0,192358046],
![0,0,0,0],
![0,0,0,0],
![1606546206032,98568777890,3631046501,488316185],
![3040649374,53747788,3586122275,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,1469476,0,0],
![0,0,0,0],
![0,0,0,0],
![1978491067401,222954297612,0,311466582],
![9053007087554,258535756536,85429732119,864932309],
![41829765473686,0,0,125947553],
![0,566952821282,54339142672,0],
![22633978915072,232984890925,3688261902,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1038307536158,116190948319,19056147013,525518744]
  | some i => match i.val with
    | 1 => ![440665876801,126180484857,17725603151,407818012]
    | 3 => ![440665876801,126180484857,17725603151,407818012]
    | 4 => ![440665876801,126180484857,17725603151,407818012]
    | 5 => ![973291483081,92358602201,17695582431,561267301]
    | 7 => ![1063596512352,93622726305,18966128756,526901607]
    | 9 => ![918162077291,92358602201,17719835834,598050304]
    | 10 => ![1065310083199,95691425729,19732511359,510669521]
    | 12 => ![849986820471,94665539834,21181552704,648346902]
    | 13 => ![1234584245453,92358602201,17695582431,554797243]
    | 15 => ![995932929889,92358602201,17695582431,554797243]
    | 16 => ![937788528630,92358602201,17695582431,584928641]
    | 17 => ![1077041044308,93930174174,17695582431,554797243]
    | 18 => ![1044552754118,93187253117,21250222411,522083918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126122942821,17716553611,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,133850055,130061845,166454040,187077190],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,126122942821,17716553611,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,133850054,130061845,166454040,187077190],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,126122942821,17716553611,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,133850054,130061845,166454040,187077190],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,92316274869,16891577625,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,116031130,116031130,131289819,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,72708836,133850054,130061845,167560780,187077190],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3379925,3379925,2965711,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5519757,2909487,2992678,2278597,2029626]⟩,
⟨49888,93579830310,14423568526,0,0,0,0,[113653766,113653766,113653766,113653766,113653766,113653766,113653766,88259712,125680923,125680923,135693378,94141793,176833908,176833908,176833908,176833908,94141793,94141793,94141793,94141793,74114557,135391651,131559812,167833432,187077190],[3456778,3456778,3456778,3456778,3456778,3456778,3456778,4510391,3109736,3109736,2869007,4213295,2153346,2153346,2153346,2153346,4213295,4213295,4213295,4213295,5407852,2875633,2959782,2274056,2029626]⟩,
⟨53272,92316274869,17710831899,0,0,0,0,[98112947,98112947,98112946,98112947,98112947,98112947,98112947,77346136,110140104,110140104,128601524,89576311,168250965,168250965,168250965,168250965,89576311,89572457,89572457,89572457,71850668,133850054,130061845,167394331,187077190],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3027961,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5588072,2909487,2992678,2281369,2029626]⟩,
⟨58946,95647599134,19722588372,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,135776939,96800496,181827958,181827958,181827958,181827958,96800496,96800496,96800496,96800496,74141231,136288641,132431415,167838606,187077190],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,2867172,4096321,2093027,2093027,2093027,2093027,4096321,4096321,4096321,4096321,5405729,2855935,2940641,2273970,2029626]⟩,
⟨51784,94622174731,14773192841,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,125277070,94827526,191796257,191796257,191796257,191796257,94827526,94827526,94827526,94827526,70789423,136297936,134171165,167188493,187077190],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3121044,4179725,1972628,1972628,1972628,1972628,4179725,4179725,4179725,4179725,5672554,2855731,2902436,2284797,2029626]⟩,
⟨46746,92316274869,12628979700,0,0,0,0,[107746534,107746534,107746534,107746534,107746534,107746534,107746534,101090861,119508248,119508248,144031309,89576311,168250965,168250965,168250965,168250965,89576311,89572457,89572457,89572457,76776223,133850054,130061845,168349686,187077190],[3662176,3662176,3662176,3662176,3662176,3662176,3662176,3914951,3282567,3282567,2685904,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5216982,2909487,2992678,2265459,2029626]⟩,
⟨49416,92316274869,14508414291,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,118450550,118450550,132393890,89576311,168250965,168250965,168250965,168250965,89576311,89572457,89572457,89572457,73061282,133850054,130061845,167629140,187077190],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3312182,3312182,2941465,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5491700,2909487,2992678,2277458,2029626]⟩,
⟨48940,92316274869,15000174719,0,0,0,0,[100210199,100210199,100210199,100210199,100210199,100210199,100210199,78818937,112237357,112237357,129558579,89576311,168250965,168250965,168250965,168250965,89576311,89572457,89572457,89572457,72156183,133850054,130061845,167453588,187077190],[3952180,3952180,3952180,3952180,3952180,3952180,3952180,5075677,3506028,3506028,3003730,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5563751,2909487,2992678,2280382,2029626]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,119508248,119508248,136348997,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,74323846,133850054,130061845,167874025,187077190],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3282567,3282567,2854610,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5391192,2909487,2992678,2273380,2029626]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806,111618806,111618806,111618806,111618806,111618806,111618806,86830657,123645964,123645964,134764751,102009153,192260030,192260030,192260030,192260030,102009153,102009153,102009153,102009153,73818117,134860592,134252107,167775935,187077190],[3527535,3527535,3527535,3527535,3527535,3527535,3527535,4583799,3166714,3166714,2889400,3876132,1967027,1967027,1967027,1967027,3876132,3876132,3876132,3876132,5431451,2887296,2900658,2275014,2029626]⟩,
⟨57995,116137900055,19046487375,0,0,0,0,[110951457,110951457,110951457,110951457,110951457,110951457,110951457,86362010,122978615,122978615,134460215,94368302,177259378,177259378,177259378,177259378,94368302,94368302,94368302,94368302,73720902,135468070,131634068,167757079,187077190],[3550739,3550739,3550739,3550739,3550739,3550739,3550739,4611672,3185399,3185399,2896088,4201854,2148207,2148207,2148207,2148207,4201854,4201854,4201854,4201854,5439190,2873955,2958151,2275328,2029626]⟩]
private theorem success : checkAll pk2_13_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_4_4_0 lg mn ≤ 111660073975241258 := by decide +kernel
theorem cert : Cert pk2_13_4_4_0 ![5000000000000,1490000000000,0,0] 111660073975241258 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_4_4_0 111660073975241258 ≤ 114156885610079043 := by decide +kernel
end pk2_13_4_4_0_v

namespace pk2_13_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68152277],
![0,2833991865,0,0],
![0,0,0,0],
![0,0,0,0],
![1498113639260,26674077058,3276275267,0],
![3559532257,73315566618,5605376173,574922037],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,138579,0,0],
![0,0,0,0],
![0,0,0,0],
![1902756049677,484171841112,0,343667195],
![9051427426871,0,82620385336,958607032],
![41829765473686,0,0,140374396],
![0,565978612955,54339142672,0],
![22635039692874,233959099253,3688261902,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394949395810,103759036623,18840446550,512838415]
  | some i => match i.val with
    | 1 => ![440665607421,121107578497,18870467269,406539159]
    | 3 => ![415912191067,121107578497,18870467269,431080132]
    | 4 => ![415912191067,121107578497,18870467269,431080132]
    | 5 => ![1429990644924,104168242352,18840446550,499270035]
    | 7 => ![1449444205169,104212280509,18840446550,498334255]
    | 9 => ![1330449425171,103856770169,18840446550,539825035]
    | 10 => ![1564997061303,106308830613,18840446550,461950857]
    | 12 => ![1446900188887,104436349511,20945327863,493572877]
    | 13 => ![1851309351059,103955584290,18840446550,503788880]
    | 15 => ![1486145473759,105058604088,18840446550,480350381]
    | 16 => ![1652244465629,108078261900,19890762732,429039515]
    | 17 => ![1605330367719,107051226947,19325993571,441436764]
    | 18 => ![1737176291595,109937575131,25003262820,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,118315194,89557786,187224499,187224499,187224499,187224499,89557786,89557786,89557786,89557786,67388104,133850054,130061845,166528777,187077190],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,3315972,4444827,2027847,2027847,2027847,2027847,4444827,4444827,4444827,4444827,5970905,2909487,2992678,2295783,2029626]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,117108122,88645417,187224499,187224499,187224499,187224499,88645417,88644102,88644102,88644102,67002779,133850054,130061845,166454040,187077190],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,3349769,4490910,2027847,2027847,2027847,2027847,4490910,4490976,4490976,4490976,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,117108122,88645417,187224499,187224499,187224499,187224499,88645417,88644102,88644102,88644102,67002779,133850054,130061845,166454040,187077190],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,3349769,4490910,2027847,2027847,2027847,2027847,4490910,4490976,4490976,4490976,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,142784005,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,75199132,133850054,130061845,168043795,187077190],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,2713295,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5326077,2909487,2992678,2270553,2029626]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592,116489592,116489592,116489592,116489592,116489592,116489592,108768140,117845422,117845422,143732625,99674511,187224499,187224499,187224499,187224499,99674511,99673475,99673475,99673475,75501954,133850054,130061845,168102530,187077190],[3367088,3367088,3367088,3367088,3367088,3367088,3367088,3626654,3329125,3329125,2692463,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5305130,2909487,2992678,2269575,2029626]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,137930049,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,73649633,133850054,130061845,167743256,187077190],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,2819889,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5444863,2909487,2992678,2275558,2029626]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,117439392,127240336,127240336,149367373,99674511,187224499,187224499,187224499,187224499,99674511,99673475,99673474,99673474,77300700,133850054,130061845,168451412,187077190],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3340494,3066073,3066073,2581576,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5180701,2909487,2992678,2263765,2029626]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579,117638579,117638579,117638579,117638579,117638579,117638579,108577229,117638579,117638579,143608567,107242667,201442306,201442306,201442306,201442306,107242667,107242667,107242667,107242667,75462352,134676036,132543255,168094849,187077190],[3334917,3334917,3334917,3334917,3334917,3334917,3334917,3633292,3334917,3334917,2695187,3679696,1856121,1856121,1856121,1856121,3679696,3679696,3679696,3679696,5307869,2891349,2938185,2269703,2029626]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,115173299,115173299,106519812,127240336,127240336,149367373,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,81757553,133850054,130061845,169315858,187077190],[3403943,3403943,3403943,3403943,3403943,3403943,3403943,3704830,3066073,3066073,2581576,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,4885526,2909487,2992678,2249369,2029626]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,111522264,120829392,120829392,145522308,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,76073263,133850054,130061845,168213340,187077190],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3530892,3245576,3245576,2653161,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5265609,2909487,2992678,2267730,2029626]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,153621836,103449891,194318038,194318038,194318038,194318038,103449891,103449891,103449891,103449891,78658826,135124137,131299869,168714833,187077190],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,2510726,3815226,1942170,1942170,1942170,1942170,3815226,3815226,3815226,3815226,5086753,2881508,2965490,2259378,2029626]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519584,130519585,130519585,130519585,130519585,130519585,130519585,120466049,130519585,130519585,151334154,101419261,190503747,190503747,190503747,190503747,101419261,101419261,101419261,101419261,77928543,134439046,130634167,168573188,187077190],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3255749,2982626,2982626,2548823,3901069,1988239,1988239,1988239,1988239,3901069,3901069,3901069,3901069,5137270,2896553,2980109,2261737,2029626]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,157763386,119417795,228848452,228848452,228848452,228848452,119417795,119417795,119417795,119417795,79980907,141326201,137326403,168971262,187077190],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,2441755,3285100,1624733,1624733,1624733,1624733,3285100,3285100,3285100,3285100,4995298,2745309,2833146,2255108,2029626]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793,113414793,113414793,113414793,113414793,113414793,113414793,103936882,113414793,113414793,141075285,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,74653668,133850054,130061845,167937997,187077190],[3465088,3465088,3465088,3465088,3465088,3465088,3465088,3794640,3465088,3465088,2750819,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5364936,2909487,2992678,2272315,2029626]⟩]
private theorem success : checkAll pk2_13_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_0_0 lg mn ≤ 114985260263821752 := by decide +kernel
theorem cert : Cert pk2_13_5_0_0 ![5000000000000,1490000000000,0,0] 114985260263821752 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_0_0 114985260263821752 ≤ 117410461881998330 := by decide +kernel
end pk2_13_5_0_0_v

namespace pk2_13_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514817,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,15415056272,0,731252698],
![0,0,0,0],
![0,0,0,0],
![1606546206032,23382687383,4247926810,0],
![3019536009,76569419065,3580842409,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,1469476,0,0],
![0,0,0,0],
![0,0,0,0],
![1978491067401,481490054146,0,263297785],
![9053028200918,0,85429732119,898674262],
![0,0,0,140374396],
![41829765473686,566572852545,28442309987,0],
![22633978915072,233364859664,29585094589,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960716802428,103010857127,17107905943,569599601]
  | some i => match i.val with
    | 1 => ![440665876801,128890493608,17114002705,407817864]
    | 3 => ![440665876801,128890493608,17114002705,407818012]
    | 4 => ![440665876801,128890493608,17114002705,407818012]
    | 5 => ![973291483082,93930174174,17083981986,561267301]
    | 7 => ![1048389671587,95208340047,18368644663,519970783]
    | 9 => ![918162077292,95259754943,17108235391,598050304]
    | 10 => ![1065310083200,99463637110,18897688372,510666278]
    | 12 => ![849986820472,97566692577,20539502996,648346902]
    | 13 => ![1235315223704,93930174174,17083981986,504218775]
    | 15 => ![995932929890,93930174174,17083981986,548816676]
    | 16 => ![966806742195,93941216364,17083981986,565528213]
    | 17 => ![1077041044309,93930174174,17108765073,504218775]
    | 18 => ![1025553398737,93930174174,20347518267,532528461]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975814,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848647,85848647,85848647,67002779,133850054,130061845,166454040,187077190],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,133850054,130061845,166454040,187077190],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975814,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,133850054,130061845,166454040,187077190],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,131289819,89576311,168250965,168250965,168250965,168250965,89576311,89572457,89572457,89572457,72708836,133850054,130061845,167560780,187077190],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,2965711,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5519757,2909487,2992678,2278597,2029626]⟩,
⟨49888,95164730767,14080202793,0,0,0,0,[112028795,112028795,112028795,112028795,112028795,112028795,112028795,87118573,124055953,124055953,134951844,94192549,176929247,176929247,176929247,176929247,94192549,94192549,94192549,94192549,73877842,135408775,131576451,167787519,187077190],[3513279,3513279,3513279,3513279,3513279,3513279,3513279,4568029,3155234,3155234,2885292,4210731,2152195,2152195,2152195,2152195,4210731,4210731,4210731,4210731,5426696,2875257,2959416,2274821,2029626]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,128601524,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,71850668,133850054,130061845,167394331,187077190],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3027961,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5588072,2909487,2992678,2281369,2029626]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,135776939,95997898,180320376,180320376,180320376,180320376,95997898,95997898,95997898,95997898,74141231,136017861,132168299,167838606,187077190],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,2867172,4130249,2111236,2111236,2111236,2111236,4130249,4130249,4130249,4130249,5405729,2861882,2946419,2273970,2029626]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,125277070,94827526,191590608,191590608,191590608,191590608,94827526,94827526,94827526,94827526,70789423,136297936,134135274,167188493,187077190],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3121044,4179725,1975112,1975112,1975112,1975112,4179725,4179725,4179725,4179725,5672554,2855731,2903224,2284797,2029626]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465,115090465,115090465,115090465,115090465,115090465,115090465,101145736,115377671,115377671,144066968,89576311,168250965,168250965,168250965,168250965,89576311,89572457,89572457,89572457,76787606,133850054,130061845,168351893,187077190],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,2685121,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5216195,2909487,2992678,2265422,2029626]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,132393890,89576311,168250965,168250965,168250965,168250965,89576311,89572457,89572457,89572457,73061282,133850054,130061845,167629140,187077190],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,2941465,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5491700,2909487,2992678,2277458,2029626]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,130973597,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,72607890,133850054,130061845,167541201,187077190],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,2972655,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5527793,2909487,2992678,2278923,2029626]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,136348997,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,74323846,133850054,130061845,167874025,187077190],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,2854610,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5391192,2909487,2992678,2273380,2029626]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549,109588549,109588549,109588549,109588549,109588549,109588549,85404904,121615707,121615707,133838269,101307860,190294493,190294493,190294493,190294493,101307860,101307860,101307860,101307860,73522362,133850054,133850054,167718571,187077190],[3598128,3598128,3598128,3598128,3598128,3598128,3598128,4668597,3223560,3223560,2909746,3905778,1990767,1990767,1990767,1990767,3905778,3905778,3905778,3905778,5454995,2909487,2909487,2275969,2029626]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274,102660273,102660274,102660274,102660274,102660274,102660274,80539507,114687431,114687431,130676639,89576311,168250965,168250965,168250965,168250965,89576311,89572457,89572457,89572457,72513094,133850054,130061845,167522814,187077190],[3848606,3848607,3848606,3848606,3848606,3848606,3848606,4957971,3420837,3420837,2979177,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5535339,2909487,2992678,2279229,2029626]⟩]
private theorem success : checkAll pk2_13_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_4_0 lg mn ≤ 109227083971993302 := by decide +kernel
theorem cert : Cert pk2_13_5_4_0 ![5000000000000,1490000000000,0,0] 109227083971993302 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_4_0 109227083971993302 ≤ 111652079697416993 := by decide +kernel
end pk2_13_5_4_0_v

namespace pk2_13_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722485820255,73275417455,1918627738,26767138],
![1362741941,0,5527182240,637597861],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,274728074894,0,373168817],
![8446618588388,223631030587,76668435292,1235559896],
![42599908295892,0,0,0],
![0,571732930430,36411553959,0],
![22638397692172,232740046336,28004632308,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935940993524,114563855757,19839456363,459118500]
  | some i => match i.val with
    | 1 => ![440665876802,117557947463,19869477084,406539280]
    | 3 => ![440665876802,117557947463,19869477084,406539280]
    | 4 => ![440665876802,117557947463,19869477084,406539280]
    | 5 => ![1874323865966,114563855757,19839456363,459118500]
    | 7 => ![1890443807688,114563855757,19839456363,459118500]
    | 9 => ![1726911116002,114563855757,21749072078,497423553]
    | 10 => ![2051106997554,116232945096,20525335404,430136473]
    | 12 => ![1962180951654,116362080566,23449944075,434640146]
    | 13 => ![2458730211800,114563855757,19839456363,459118500]
    | 15 => ![1968840645284,115040665483,19839456363,459118500]
    | 16 => ![2275906490584,120029937545,22774547449,371122385]
    | 17 => ![2125075570905,117304959858,21265518774,398862674]
    | 18 => ![2449103291190,123458822223,28583036482,342272691]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,126100166,122531294,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,126100166,122531294,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772199,80772198,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,126100166,122531294,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3097997,3197924,2297028,2029626]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126628991,98102844,175499734,175499734,175499734,175499734,98102844,98102844,98102844,98102844,74983205,126100166,122531294,168504603,187077190],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3083191,4041266,2169461,2169461,2169461,2169461,4041266,4041266,4041266,4041266,5341014,3097997,3197924,2262879,2029626]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127415056,98102844,176589170,176589170,176589170,176589170,98102844,98102844,98102844,98102844,75234135,126100166,122531294,168553273,187077190],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3061181,4041266,2156302,2156302,2156302,2156302,4041266,4041266,4041266,4041266,5323656,3097997,3197924,2262069,2029626]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,119440646,98102844,165537144,165537144,165537144,165537144,98102845,98102845,98102845,98102845,72688514,126100166,124782541,168059528,187077190],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3284460,4041266,2312297,2312297,2312297,2312297,4041266,4041266,4041266,4041266,5521374,3097997,3134890,2270291,2029626]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619601,138619601,138619601,138619601,138619600,135249522,100568926,187447242,187447242,187447242,187447242,100568926,100568926,100568926,100568926,77735084,126932170,123339750,169038354,187077190],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2878755,3937015,2025156,2025156,2025156,2025156,3937015,3937015,3937015,3937015,5150653,3074702,3175287,2253990,2029626]⟩,
⟨51784,116308955319,9934410107,0,0,0,0,[132609714,132609714,132609714,132609714,132609714,132609714,132609714,132609714,132609714,132609714,130913186,111085450,181437355,181437355,181437355,181437355,111085450,111085450,111085450,111085450,76350822,130480220,126787384,168769864,187077190],[2936726,2936726,2936726,2936726,2936726,2936726,2936726,2936726,2936726,2936726,2973982,3546080,2097745,2097745,2097745,2097745,3546080,3546080,3546080,3546080,5246409,2983490,3078756,2258462,2029626]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,146945236,98102844,184274262,184274262,184274262,184274262,98102844,98102844,98102844,98102844,84080313,126100166,122531294,170269067,187077190],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2621913,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,4747378,3097997,3197924,2233495,2029626]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793,133059792,133059792,133059792,133059792,133059792,133059793,133059793,133059793,133059792,131237933,98102844,181887434,181887434,181887434,181887434,98102844,98102844,98102844,98102844,76454489,126100166,122531294,168789972,187077190],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2966850,4041266,2092309,2092309,2092309,2092309,4041266,4041266,4041266,4041266,5239238,3097997,3197924,2258127,2029626]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,146211478,108657059,202639816,202639816,202639816,202639816,108657059,108657059,108657059,108657059,81234401,129660933,125991284,169717078,187077190],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2638026,3630517,1841658,1841658,1841658,1841658,3630517,3630517,3630517,3630517,4916641,3001482,3101046,2242687,2029626]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,138856464,103230260,192446234,192446234,192446234,192446234,103230260,103230260,103230260,103230260,78886505,127830047,124212215,169261683,187077190],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2799545,3824511,1964778,1964778,1964778,1964778,3824511,3824511,3824511,3824511,5071003,3049562,3150859,2250271,2029626]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,154657125,129541505,214344946,214344946,214344946,214344946,129541505,129541505,129541505,129541505,83930453,136706899,132837836,170240001,187077190],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2493485,3004105,1744171,1744171,1744171,1744171,3004105,3004105,3004105,3004105,4756291,2846750,2931716,2233979,2029626]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,129633641,98102844,179663987,179663987,179663987,179663987,98102844,98102844,98102844,98102844,75942360,126100166,122531294,168690640,187077190],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,3002081,4041266,2119164,2119164,2119164,2119164,4041266,4041266,4041266,4041266,5274665,3097997,3197924,2259781,2029626]⟩]
private theorem success : checkAll pk2_13_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_0_0 lg mn ≤ 119931615277366859 := by decide +kernel
theorem cert : Cert pk2_13_8_0_0 ![5000000000000,1490000000000,0,0] 119931615277366859 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_0_0 119931615277366859 ≤ 122435480707285903 := by decide +kernel
end pk2_13_8_0_0_v

namespace pk2_13_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148180555612,49862633414,5697303577,177252895],
![0,0,0,560995274],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,322880594614,80409927250,1479067673],
![7505905386146,199025474853,0,0],
![43648849150788,804338796819,0,0],
![0,0,34035117212,0],
![22582955659615,0,27935406170,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935941008203,114563855757,19839456191,465716395]
  | some i => match i.val with
    | 1 => ![440665799945,116680954273,19869477084,406635238]
    | 3 => ![440665799945,116680954273,19869477084,406635238]
    | 4 => ![440665799945,116680954273,19869477084,406635238]
    | 5 => ![1874323880645,114563855757,19839456191,465716395]
    | 7 => ![1890443822368,114563855757,19839456191,465716395]
    | 9 => ![1726911039145,114563855757,21749071587,497422904]
    | 10 => ![2051107012234,116232945096,20525335232,431088706]
    | 12 => ![1987387013727,115309453772,23145110727,430830105]
    | 13 => ![2458730226480,114563855757,19839456191,465716395]
    | 15 => ![1968840659964,115040665483,19839456191,465716395]
    | 16 => ![2275906505264,120029937545,22774547806,371122385]
    | 17 => ![2125075585584,117304959858,21265519502,398862845]
    | 18 => ![2449103305869,123458822223,27087214443,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353501,113994463,124880455,165988896,186574215],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3132149,2304774,2035701]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,113994462,124880455,165988896,186574215],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3132149,2304774,2035701]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,113994463,124880455,165988896,186574215],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3132149,2304774,2035701]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,98623971,91816082,136686555,136686555,136686555,136686555,91816082,91816082,91816082,91816082,70925659,120828847,124880455,168039459,186574215],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,4019236,4330763,2847197,2847197,2847197,2847197,4330763,4330763,4330763,4330763,5661709,3245591,3132149,2270625,2035701]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,99410035,91816082,137775991,137775991,137775991,137775991,91816082,91816082,91816082,91816082,71176589,120991062,124880455,168088129,186574215],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3986006,4330763,2823272,2823272,2823272,2823272,4330763,4330763,4330763,4330763,5641733,3241049,3132149,2269815,2035701]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,91435625,91816082,126723965,126723965,126723965,126723965,91816083,91816083,91816083,91816083,68630968,119345441,127131702,167594384,186574215],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,4349980,4330763,3080531,3080531,3080531,3080531,4330763,4330763,4330763,4330763,5858091,3287126,3069115,2278037,2035701]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619601,138619601,138619601,138619601,138619601,107244501,94282164,148634063,148634063,148634063,148634063,94282164,94282164,94282164,94282164,73677538,122607803,125688911,168573210,186574215],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,3679632,4206205,2593788,2593788,2593788,2593788,4206205,4206205,4206205,4206205,5442642,3195782,3109512,2261737,2035701]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,104137287,95959259,144327661,144327661,144327661,144327661,95959259,95959259,95959259,95959259,72685641,121966590,128777234,168380823,186574215],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,3787671,4131883,2679396,2679396,2679396,2679396,4131883,4131883,4131883,4131883,5521603,3213735,3023041,2264940,2035701]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,127121557,91816082,172465344,172465344,172465344,172465344,91816082,91816082,91816082,91816082,80022767,126709684,124880455,169803923,186574215],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,3069399,4330763,2206111,2206111,2206111,2206111,4330763,4330763,4330763,4330763,4992402,3080931,3132149,2241241,2035701]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793,133059792,133059792,133059792,133059792,133059793,133059793,133059793,133059793,133059793,103232912,91816082,143074255,143074255,143074255,143074255,91816082,91816082,91816082,91816082,72396943,121779960,124880455,168324828,186574215],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,3824399,4330763,2706921,2706921,2706921,2706921,4330763,4330763,4330763,4330763,5544585,3218961,3132149,2265873,2035701]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,118206457,102370297,163826637,163826637,163826637,163826637,102370297,102370297,102370297,102370297,77176855,124869941,128340446,169251934,186574215],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,3319017,3860865,2340782,2340782,2340782,2340782,3860865,3860865,3860865,3860865,5189268,3132443,3035271,2250434,2035701]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618593,143618593,143618593,143618593,143618593,110851443,96943498,153633055,153633055,153633055,153633055,96943498,96943498,96943498,96943498,74828959,123352141,126561377,168796539,186574215],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,3554217,4090275,2510539,2510539,2510539,2510539,4090275,4090275,4090275,4090275,5351684,3174940,3085084,2258017,2035701]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,126652104,117876509,175531767,175531767,175531767,175531767,117876509,117876509,117876509,117876509,79872907,126612807,133423850,169774857,186574215],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,3082543,3328255,2169074,2169074,2169074,2169074,3328255,3328255,3328255,3328255,5002769,3083644,2918847,2241725,2035701]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,101628620,91816082,140850808,140850808,140850808,140850808,91816082,91816082,91816082,91816082,71884814,121448895,124880455,168225496,186574215],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,3892218,4330763,2755748,2755748,2755748,2755748,4330763,4330763,4330763,4330763,5585354,3228230,3132149,2267527,2035701]⟩]
private theorem success : checkAll pk2_13_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_8_0 lg mn ≤ 117070240925891063 := by decide +kernel
theorem cert : Cert pk2_13_8_8_0 ![5000000000000,1490000000000,0,0] 117070240925891063 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_8_0 117070240925891063 ≤ 119579383619860294 := by decide +kernel
end pk2_13_8_8_0_v

namespace pk2_13_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231651,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722485820255,74464949041,7445809975,664364998],
![1362741940,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208897,498359105480,0,373168817],
![8446618588389,0,76668435292,1076468925],
![42599908295892,0,0,159090973],
![0,804472976764,36411553959,0],
![22638397692172,0,28004632310,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1813259195010,113374324173,19839456364,473240222]
  | some i => match i.val with
    | 1 => ![440665876804,116680954273,19869477084,406539280]
    | 3 => ![440665876804,116680954273,19869477084,406539280]
    | 4 => ![440665876804,116680954273,19869477084,406539280]
    | 5 => ![1874323865967,113890715493,19839456364,459118500]
    | 7 => ![1890443807689,114027033570,19839456364,459118500]
    | 9 => ![1726911116003,113374324173,21749072079,497423553]
    | 10 => ![2051106997555,116232945096,20525335405,430136473]
    | 12 => ![1987386692888,115309453772,23145111219,429103491]
    | 13 => ![2458730211801,113800754707,19839456364,459118500]
    | 15 => ![1968840645285,115040665483,19839456364,459118500]
    | 16 => ![2275906490585,120029937545,22774547450,371122385]
    | 17 => ![2125075570906,117304959858,21265518775,398863128]
    | 18 => ![2449103291191,123458822223,28583036483,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,126100166,122531294,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,126100166,122531294,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772199,80772198,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,126100166,122531294,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3097997,3197924,2297028,2029626]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672093,126672093,126672093,126672093,126672093,126628991,98102844,175499734,175499734,175499734,175499734,98102844,98102844,98102844,98102844,74983205,126100166,122531294,168504603,187077190],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3083191,4041266,2169461,2169461,2169461,2169461,4041266,4041266,4041266,4041266,5341014,3097997,3197924,2262879,2029626]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127415056,98102844,176589170,176589170,176589170,176589170,98102844,98102844,98102844,98102844,75234135,126100166,122531294,168553273,187077190],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3061181,4041266,2156302,2156302,2156302,2156302,4041266,4041266,4041266,4041266,5323656,3097997,3197924,2262069,2029626]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,119440646,98102845,165537144,165537144,165537144,165537144,98102845,98102845,98102845,98102845,72688514,126100167,124782541,168059528,187077190],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3284460,4041266,2312297,2312297,2312297,2312297,4041266,4041266,4041266,4041266,5521374,3097997,3134890,2270291,2029626]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619601,138619600,138619600,138619601,138619600,135249522,100568926,187447242,187447242,187447242,187447242,100568926,100568926,100568926,100568926,77735084,126932170,123339750,169038354,187077190],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2878755,3937015,2025156,2025156,2025156,2025156,3937015,3937015,3937015,3937015,5150653,3074702,3175287,2253990,2029626]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,132142308,109989421,183140840,183140840,183140840,183140840,109989421,109989421,109989421,109989421,76743187,130110444,126428073,168845967,187077190],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2946990,3584190,2077170,2077170,2077170,2077170,3584190,3584190,3584190,3584190,5219267,2991611,3088816,2257194,2029626]⟩,
⟨46746,113748781668,8008340471,0,0,0,0,[125953138,125953138,125953138,125953138,125953138,125953138,125953138,125953138,125953138,125953138,155126578,98102844,184274262,184274262,184274262,184274262,98102844,98102844,98102844,98102844,84080313,126100166,122531294,170269067,187077190],[3102114,3102114,3102114,3102114,3102114,3102114,3102114,3102114,3102114,3102114,2485667,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,4747378,3097997,3197924,2233495,2029626]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059793,133059792,133059792,133059792,131237933,98102844,170456466,181887434,181887434,181887434,98102844,98102844,98102844,98102844,76454489,126100166,122531294,168789972,187077190],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2966850,4041266,2230374,2092309,2092309,2092309,4041266,4041266,4041266,4041266,5239238,3097997,3197924,2258127,2029626]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,146211478,108657059,202639816,202639816,202639816,202639816,108657059,108657059,108657059,108657059,81234401,129660933,125991284,169717078,187077190],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2638026,3630517,1841658,1841658,1841658,1841658,3630517,3630517,3630517,3630517,4916641,3001482,3101046,2242687,2029626]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618593,143618593,143618593,143618592,143618593,143618592,143618593,143618593,143618592,138856464,103230260,192446234,192446234,192446234,192446234,103230260,103230260,103230260,103230260,78886505,127830047,124212215,169261683,187077190],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2799545,3824511,1964778,1964778,1964778,1964778,3824511,3824511,3824511,3824511,5071003,3049562,3150859,2250271,2029626]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,154657125,129541505,214344946,214344946,214344946,214344946,129541505,129541505,129541505,129541505,83930453,136706899,132837836,170240001,187077190],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2493485,3004105,1744171,1744171,1744171,1744171,3004105,3004105,3004105,3004105,4756291,2846750,2931716,2233979,2029626]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,123651271,98102844,171372803,171372803,171372803,171372803,98102844,98102844,98102844,98102844,74032646,126100166,122531294,168320234,187077190],[3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3166565,4041266,2219306,2219306,2219306,2219306,4041266,4041266,4041266,4041266,5414373,3097997,3197924,2265949,2029626]⟩]
private theorem success : checkAll pk2_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_0_0 lg mn ≤ 118910835369614829 := by decide +kernel
theorem cert : Cert pk2_13_9_0_0 ![5000000000000,1490000000000,0,0] 118910835369614829 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_0_0 118910835369614829 ≤ 121342870718834314 := by decide +kernel
end pk2_13_9_0_0_v

namespace pk2_13_9_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148180555613,44538507807,5697303577,738248167],
![0,6513657193,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,321691063030,80409927250,1479067673],
![7505905386146,199987801312,0,0],
![1081792322483,804566001943,0,0],
![42567056828307,0,34035117212,0],
![22582955659613,0,27935406170,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1813259209688,113374324173,19839456191,473240222]
  | some i => match i.val with
    | 1 => ![440665799944,116693484335,19869477084,406539280]
    | 3 => ![440665799944,116693484335,19869477084,406539280]
    | 4 => ![440665799944,116693484335,19869477084,406539280]
    | 5 => ![1874323880644,113890715493,19839456191,465716395]
    | 7 => ![1890443822367,114027033570,19839456191,465716395]
    | 9 => ![1726911039144,113374324173,21749071587,497422904]
    | 10 => ![2051107012233,116232945096,20525335232,431088706]
    | 12 => ![1962971636595,116329054650,23210253712,436498479]
    | 13 => ![2458730226479,113601529297,19839456191,465716395]
    | 15 => ![1968840659963,115040665483,19839456191,465716395]
    | 16 => ![2275906505263,120029937545,22774547806,371122385]
    | 17 => ![2125075585583,117304959858,21265519502,398862845]
    | 18 => ![2449103305868,123458822223,28583036839,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,113994462,124880455,165988896,186574215],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3132149,2304774,2035701]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,113994462,124880455,165988896,186574215],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3132149,2304774,2035701]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,113994462,124880455,165988896,186574215],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3132149,2304774,2035701]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672093,126672093,126672093,126672093,126672093,98623971,91816082,136686555,136686555,136686555,136686555,91816082,91816082,91816082,91816082,70925659,120828847,124880455,168039459,186574215],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,4019236,4330763,2847197,2847197,2847197,2847197,4330763,4330763,4330763,4330763,5661709,3245591,3132149,2270625,2035701]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761529,127761529,127761529,127761529,127761529,127761528,99410035,91816082,137775991,137775991,137775991,137775991,91816082,91816082,91816082,91816082,71176589,120991062,124880455,168088129,186574215],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3986006,4330763,2823272,2823272,2823272,2823272,4330763,4330763,4330763,4330763,5641733,3241049,3132149,2269815,2035701]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,91435625,91816083,126723965,126723965,126723965,126723965,91816083,91816083,91816083,91816083,68630968,119345441,127131702,167594384,186574215],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,4349980,4330763,3080531,3080531,3080531,3080531,4330763,4330763,4330763,4330763,5858091,3287126,3069115,2278037,2035701]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619600,138619600,138619600,138619600,138619601,107244501,94282164,148634063,148634063,148634063,148634063,94282164,94282164,94282164,94282164,73677538,122607803,125688911,168573210,186574215],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,3679632,4206205,2593788,2593788,2593788,2593788,4206205,4206205,4206205,4206205,5442642,3195782,3109512,2261737,2035701]⟩,
⟨51784,116275944260,9941775577,0,0,0,0,[132663160,132663160,132663160,132663160,132663160,132663160,132663160,132663160,132663160,132663160,102946729,103936882,142677623,142677623,142677623,142677623,103936882,103936882,103936882,103936882,72305586,121720903,128854019,168307108,186574215],[2935552,2935552,2935552,2935552,2935552,2935552,2935552,2935552,2935552,2935552,3836497,3794640,2715631,2715631,2715631,2715631,3794640,3794640,3794640,3794640,5551858,3220614,3020891,2266168,2035701]⟩,
⟨46746,113549645878,8051272203,0,0,0,0,[124360955,124360955,124360955,124360955,124360955,124360955,124360955,124360955,124360955,124360955,127121557,91816082,172465344,172465344,172465344,172465344,91816082,91816082,91816082,91816082,80022767,126709684,124880455,169803923,186574215],[3146694,3146694,3146694,3146694,3146694,3146694,3146694,3146694,3146694,3146694,3069399,4330763,2206111,2206111,2206111,2206111,4330763,4330763,4330763,4330763,4992402,3080931,3132149,2241241,2035701]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059793,133059793,133059793,133059793,133059793,103232912,91816082,143074255,143074255,143074255,143074255,91816082,91816082,91816082,91816082,72396943,121779960,124880455,168324828,186574215],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,3824399,4330763,2706921,2706921,2706921,2706921,4330763,4330763,4330763,4330763,5544585,3218961,3132149,2265873,2035701]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,118206457,102370297,163826637,163826637,163826637,163826637,102370297,102370297,102370297,102370297,77176855,124869941,128340446,169251934,186574215],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,3319017,3860865,2340782,2340782,2340782,2340782,3860865,3860865,3860865,3860865,5189268,3132443,3035271,2250434,2035701]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618593,143618593,143618592,143618592,143618593,110851443,96943498,153633055,153633055,153633055,153633055,96943498,96943498,96943498,96943498,74828959,123352141,126561377,168796539,186574215],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,3554217,4090275,2510539,2510539,2510539,2510539,4090275,4090275,4090275,4090275,5351684,3174940,3085084,2258017,2035701]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,126652104,120170582,175531767,175531767,175531767,175531767,120170582,120170582,120170582,120170582,79872907,126612807,135186998,169774857,186574215],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,3082543,3264022,2169074,2169074,2169074,2169074,3264022,3264022,3264022,3264022,5002769,3083644,2880128,2241725,2035701]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,95646250,91816082,132559624,132559624,132559624,132559624,91816083,91816083,91816083,91816083,69975100,120214357,124880455,167855090,186574215],[3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,4145115,4330763,2937826,2937826,2937826,2937826,4330763,4330763,4330763,4330763,5737379,3262797,3132149,2273696,2035701]⟩]
private theorem success : checkAll pk2_13_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_8_0 lg mn ≤ 116166810804230648 := by decide +kernel
theorem cert : Cert pk2_13_9_8_0 ![5000000000000,1490000000000,0,0] 116166810804230648 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_8_0 116166810804230648 ≤ 118604123417625727 := by decide +kernel
end pk2_13_9_8_0_v

namespace pk2_16_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1185092592694,0,0,246358340],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1725591278588,101995427798,10848510597,519396405],
![12223585307,192588425,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,19566936,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,380639064807,81681263213,1482279477],
![4976962609066,0,0,0],
![0,0,0,50819168],
![39537648033386,882553100080,13029096333,0],
![20470560227880,2424320154,27546369883,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2742690642716,127723989223,22536036885,389073853]
  | some i => match i.val with
    | 1 => ![440666000435,128110065412,17290131374,406539242]
    | 3 => ![440666000435,128110065412,17290131374,406539242]
    | 4 => ![440666000435,128110065412,17290131374,406539242]
    | 5 => ![2524758629834,125483762770,20899621531,436797898]
    | 7 => ![2564479274698,125800489674,21071719989,430816539]
    | 9 => ![2301744283903,125483762770,22683247219,451746429]
    | 10 => ![2762639616721,127988882518,22699951854,384486458]
    | 12 => ![2777544321572,129134563986,26152652195,370324749]
    | 13 => ![3400092331542,125483762770,20899969516,436797898]
    | 15 => ![2682249853551,126921423106,22039411239,402972877]
    | 16 => ![3260931772424,142095875691,26794310000,311321835]
    | 17 => ![2892725860057,129716242531,23768837217,354574531]
    | 18 => ![3533303498285,140333389998,33258600120,284302641]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,148042798,167105505],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,148042798,167105505],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,148042798,167105505],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2603635,2286179]⟩,
⟨53888,125426534153,9546584819,0,0,0,0,[140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,207261065,114197338,214417546,214417546,214417546,170456466,114197338,114150348,114150348,114150348,84330942,133179726,133700845,150757097,167105505],[2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,1802508,3437878,1743573,1743573,1743573,2230374,3437878,3439512,3439512,3439512,4732472,2924208,2912764,2558433,2286179]⟩,
⟨49888,125743118578,7455452015,0,0,0,0,[142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,170456466,114769131,215579854,215579854,215579854,215579854,114769131,114769131,114769131,114769131,84949252,133400241,133903700,150877023,167105505],[2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2230374,3417997,1734001,1734001,1734001,1734001,3417997,3417997,3417997,3417997,4695697,2919365,2908309,2556436,2286179]⟩,
⟨53272,125426534153,10730761884,0,0,0,0,[127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,196386144,120563383,223491182,223491182,223491182,170456466,120563383,120563383,120563383,120563383,80859408,133179726,135803231,150083762,167105505],[3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,1917191,3253024,1668850,1668850,1668850,2230374,3253024,3253024,3253024,3253024,4938944,2924208,2866595,2569646,2286179]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,218860928,120623446,226576472,226576472,226576472,226576472,120623446,120623446,120623446,120623446,88033895,134923862,135822921,151475317,167105505],[2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,1706981,3251342,1643443,1643443,1643443,1643443,3251342,3251342,3251342,3251342,4521797,2885906,2866163,2546472,2286179]⟩,
⟨51784,129075693064,7085878951,0,0,0,0,[154135813,154135813,154135813,154135813,154135813,154135813,154135813,154135813,154135813,154135813,219587730,133037642,249895030,249895030,170456466,249895030,133037642,133037642,133037642,133037642,88265907,135721518,139892670,151520318,167105505],[2502166,2502166,2502166,2502166,2502166,2502166,2502166,2502166,2502166,2502166,1700996,2927328,1451411,1451411,2230374,1451411,2927328,2927328,2927328,2927328,4510078,2868389,2776790,2545723,2286179]⟩,
⟨46746,125426534153,5490731040,0,0,0,0,[140107833,140107833,140107833,140107833,140107833,140107833,140107833,140107833,140107833,140107833,214417546,114197338,170456466,170456466,214417546,214417546,114197338,114150348,114150348,114150348,97956745,133179726,133700845,153399941,167105505],[2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,1743573,3437878,2230374,2230374,1743573,1743573,3437878,3439512,3439512,3439512,4047442,2924208,2912764,2514421,2286179]⟩,
⟨49416,126863547761,7066962792,0,0,0,0,[148847592,148847592,148847592,148847592,148847592,148847592,148847593,148847592,148847592,148847592,170456466,118248468,170456466,222115366,222115366,222115366,118248468,118248468,118248468,118248468,86782518,134180666,135044332,151232601,167105505],[2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2230374,3317840,2230374,1680180,1680180,1680180,3317840,3317840,3317840,3317840,4586662,2902227,2883261,2550514,2286179]⟩,
⟨48940,142031174150,4658927967,0,0,0,0,[180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,170456466,135344658,250671240,170456466,170456466,170456466,135344658,135344658,135344658,135344658,95790513,144745551,140648979,152979781,167105505],[2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2230374,2876665,1445019,2230374,2230374,2230374,2876665,2876665,2876665,2876665,4139016,2670219,2760181,2521418,2286179]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,225204363,124466628,233795422,233795422,233795422,233795422,124466628,124466628,124466628,124466628,90058870,136126499,137082832,151868079,167105505],[2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,1654742,3143735,1583994,1583994,1583994,1583994,3143735,3143735,3143735,3143735,4419518,2859496,2838495,2539931,2286179]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,256441034,158587109,170456466,202924354,170456466,291834794,158587109,158587109,158587109,158587109,100030360,143518459,148268556,153802137,167627677],[1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1415454,2428038,2230374,1838221,2230374,1234094,2428038,2428038,2428038,2428038,3959783,2697166,2599875,2507723,2277483]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661,152201661,152201661,152201661,152201661,152201661,152201661,152201661,152201661,152201661,217888153,120034088,225469435,170456466,225469435,170456466,120034088,120034088,120034088,120034088,87723362,134739436,135629712,151415086,167105505],[2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,1714992,3267844,1652559,2230374,1652559,2230374,3267844,3267844,3267844,3267844,4537482,2889956,2870406,2547475,2286179]⟩]
private theorem success : checkAll pk2_16_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_16_16_16_0 lg mn ≤ 127746649568042920 := by decide +kernel
theorem cert : Cert pk2_16_16_16_0 ![5000000000000,1490000000000,0,0] 127746649568042920 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_16_16_16_0 127746649568042920 ≤ 130331844685508600 := by decide +kernel
end pk2_16_16_16_0_v

namespace pk2_20_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054576038463,114677123950,9210880615,0],
![10468354492,207618307,1678801905,544025707],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,20827668,0,0],
![0,0,0,0],
![0,0,0,0],
![1268760769812,414969438319,0,1503635347],
![6704204999172,0,82346328333,0],
![0,0,0,0],
![41635789911779,630956441984,44882730133,0],
![21968320235049,216041317634,3949794324,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077681739765,134006776874,20821210076,414515972]
  | some i => match i.val with
    | 1 => ![440665755581,116680954273,19869477084,406539132]
    | 3 => ![440665755581,116680954273,19869477084,406539280]
    | 4 => ![440665755581,116680954273,19869477084,406539280]
    | 5 => ![1874324054569,114027033570,19839456090,456138529]
    | 7 => ![1890443996292,114027033570,19839456090,451623830]
    | 9 => ![1726910994781,114027033570,21749054424,497422904]
    | 10 => ![2051107186157,116232945096,20525335131,423758069]
    | 12 => ![1987386969363,115309453772,23010886377,429103491]
    | 13 => ![2037054319764,114148673572,19839456090,447596172]
    | 15 => ![1968840502678,115040665483,19839456090,447596172]
    | 16 => ![2225993506023,119041782473,23268791851,379436472]
    | 17 => ![2125075428299,117304959858,21265519401,398863362]
    | 18 => ![2449103148583,123458822223,26883365108,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,137165290,133283254,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,137165290,133283254,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,170456466,207533203,98049289,97998933,97998933,97998933,70336738,137165291,133283254,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,2230374,1800266,4043530,4045658,4045658,4045658,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,191586108,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,80908897,137165291,133283254,161643121,179897305],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,1975166,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4936001,2836684,2921935,2377145,2116346]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761529,127761529,127761529,127761529,192372173,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,81159827,137165290,133283254,161691791,179897305],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,1965672,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4921077,2836684,2921935,2376335,2116346]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,184397763,114034434,220432238,202924354,202924354,220432238,114034434,114034434,114034434,114034434,78614206,137165290,135534501,161198045,179897305],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2061989,3443542,1694041,1838221,1838221,1694041,3443542,3443542,3443542,3443542,5089839,2836684,2872496,2384557,2116346]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619601,138619601,138619601,138619601,170456466,112951384,212165437,202924354,212165437,212165437,112951384,112951384,112951384,112951384,83660776,137997294,134091710,162176872,179897305],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2230374,3481201,1762119,1838221,1762119,1762119,3481201,3481201,3481201,3481201,4772331,2818413,2904181,2368256,2116346]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,197099425,121889339,228954298,228954298,228954298,202924354,121889339,121889339,121889339,121889339,82668879,138229210,137021841,161984485,179897305],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,1908576,3215898,1623861,1623861,1623861,1838221,3215898,3215898,3215898,3215898,4831325,2813320,2839834,2371460,2116346]⟩,
⟨46746,114096544022,7933366303,0,0,0,0,[128733659,128733659,128733659,128733659,128733659,128733659,128733659,128733659,128733659,128733659,196195050,110535381,207533203,207533203,170456466,207533203,110485302,110485302,110485302,110485302,83442026,137165291,133283254,162134443,179897305],[3024261,3024261,3024261,3024261,3024261,3024261,3024261,3024261,3024261,3024261,1919499,3565206,1800266,1800266,2230374,1800266,3566948,3566948,3566948,3566948,4785341,2836684,2921935,2368963,2116346]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793,133059792,133059792,133059792,133059793,133059793,133059793,133059793,133059793,133059793,196195050,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,82380181,137165291,133283254,161928489,179897305],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,1919499,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4848495,2836684,2921935,2372393,2116346]⟩,
⟨48940,118987451768,9452276092,0,0,0,0,[150438925,150438925,150438925,150438925,150438925,150438925,150438925,150438925,150438925,150438925,208734681,122816637,230696114,230696114,202924354,230696114,122816637,122816637,122816637,122816637,86383130,141325619,137325838,162704896,179897305],[2563731,2563731,2563731,2563731,2563731,2563731,2563731,2563731,2563731,2563731,1790372,3189934,1609517,1609517,1838221,1609517,3189934,3189934,3189934,3189934,4610416,2745321,2833158,2359463,2116346]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618593,143618593,143618593,143618593,203813581,115612718,202924354,202924354,217164429,217164429,115612718,115612718,115612718,115612718,84812197,138895171,134964176,162400200,179897305],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,1830898,3391640,1838221,1838221,1720952,1720952,3391640,3391640,3391640,3391640,4703849,2798695,2885021,2364537,2116346]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,170456466,135812850,202924354,202924354,202924354,250671240,135812850,135812850,135812850,135812850,89856145,144990077,141586389,163378518,179897305],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2230374,2866384,1838221,1838221,1838221,1445019,2866384,2866384,2866384,2866384,4429757,2664849,2739595,2348245,2116346]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,170456466,113907520,213961422,213961422,213961422,213961422,113907520,113907520,113907520,113907520,84074446,138319874,134405160,162257107,179897305],[2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2230374,3447955,1747329,1747329,1747329,1747329,3447955,3447955,3447955,3447955,4747727,2811329,2897297,2366920,2116346]⟩]
private theorem success : checkAll pk2_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_0_0_0 lg mn ≤ 124523643832760872 := by decide +kernel
theorem cert : Cert pk2_20_0_0_0 ![5000000000000,1490000000000,0,0] 124523643832760872 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_0_0_0 124523643832760872 ≤ 127065443309088179 := by decide +kernel
end pk2_20_0_0_0_v

namespace pk2_20_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231651,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054576038463,30995065879,9210880615,0],
![10468186819,83889676378,1678801905,544025707],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,20827668,0,0],
![0,0,0,0],
![0,0,0,0],
![1268760769812,379414097855,0,1575756061],
![4976962609066,0,79060745583,0],
![39537648033386,0,0,0],
![0,882553100080,36851346416,0],
![20472315626368,2408029540,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077681621355,134006776874,20821210076,414515972]
  | some i => match i.val with
    | 1 => ![440666000435,116680954273,19869477084,406539280]
    | 3 => ![440666000435,116680954273,19869477084,406539280]
    | 4 => ![440666000435,116680954273,19869477084,406539280]
    | 5 => ![1874323936159,114027033570,19839456642,456138529]
    | 7 => ![1890443877881,114027033570,19839456642,451623830]
    | 9 => ![1726910839454,114027033570,21035897759,497422904]
    | 10 => ![2051107067747,116232945096,20525335683,423758069]
    | 12 => ![1987386814036,115309453772,23145063737,429103491]
    | 13 => ![2458730281992,114148673572,19839456642,447596172]
    | 15 => ![1968840384269,115040665483,19839456642,447596172]
    | 16 => ![2275906604071,120029937545,22774519308,371122385]
    | 17 => ![2125075309888,117304959858,21265519053,398862722]
    | 18 => ![2449103316256,123458822223,26883335280,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,202924354,98049289,97998932,97998932,97998932,70336738,133179726,129410489,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1838221,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,133179726,129410489,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,133179726,129410489,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2603635,2286179]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,191586108,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,80908897,133179726,129410489,150093361,167105505],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,1975166,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4936001,2924208,3006982,2569486,2286179]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761529,127761529,127761529,127761529,127761528,192372173,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,81159827,133179726,129410489,150142031,167105505],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,1965672,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4921077,2924208,3006982,2568676,2286179]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,184397763,114034434,215613633,215613633,202924354,215613633,114034434,114034434,114034434,114034434,78614206,133179726,130820753,149648285,167105505],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2061989,3443542,1733723,1733723,1838221,1733723,3443542,3443542,3443542,3443542,5089839,2924208,2976012,2576898,2286179]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619601,138619601,138619601,138619600,200206639,112951384,212165437,202924354,212165437,202924354,112951384,112951384,112951384,112951384,83660776,134011730,130218945,150627112,167105505],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,1871046,3481201,1762119,1838221,1762119,1838221,3481201,3481201,3481201,3481201,4772331,2905937,2989228,2560598,2286179]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,197099425,121889339,229860692,229860692,202924354,229860692,121889339,121889339,121889339,121889339,82668879,134072584,133307268,150434725,167105505],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,1908576,3215898,1616397,1616397,1838221,1616397,3215898,3215898,3215898,3215898,4831325,2904601,2921407,2563801,2286179]⟩,
⟨46746,114096544022,7933366303,0,0,0,0,[128733659,128733659,128733659,128733659,128733659,128733659,128733659,128733659,128733659,128733659,196195050,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,90006005,133179726,129410489,151857825,167105505],[3024261,3024261,3024261,3024261,3024261,3024261,3024261,3024261,3024261,3024261,1919499,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4422188,2924208,3006982,2540102,2286179]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059793,133059792,133059792,133059792,133059792,196195050,110535381,207533203,207533203,207533203,202924354,110485302,110485302,110485302,110485302,82380181,133179726,129410489,150378729,167105505],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,1919499,3565206,1800266,1800266,1800266,1838221,3566948,3566948,3566948,3566948,4848495,2924208,3006982,2564734,2286179]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,211168595,121039517,227358011,227358011,227358011,227358011,121039517,121039517,121039517,121039517,87160093,136740493,132870479,151305835,167105505],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,1770329,3239693,1637007,1637007,1637007,1637007,3239693,3239693,3239693,3239693,4565932,2846012,2930999,2549295,2286179]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618593,143618593,143618593,143618593,203813581,115612718,217164429,202924354,217164429,217164429,115612718,115612718,115612718,115612718,84812197,134909607,131091411,150850440,167105505],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,1830898,3391640,1720952,1838221,1720952,1720952,3391640,3391640,3391640,3391640,4703849,2886219,2970068,2556878,2286179]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,219614242,135812850,250671240,250671240,250671240,250671240,135812850,135812850,135812850,135812850,89856145,139746406,137713624,151828758,167105505],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,1700778,2866384,1445019,1445019,1445019,1445019,2866384,2866384,2866384,2866384,4429757,2780002,2824642,2540586,2286179]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,170456466,113907520,213961422,213961422,202924354,213961422,113907520,113907520,113907520,113907520,84074446,134334310,130532395,150707347,167105505],[2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2230374,3447955,1747329,1747329,1838221,1747329,3447955,3447955,3447955,3447955,4747727,2898853,2982344,2559261,2286179]⟩]
private theorem success : checkAll pk2_20_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_16_16_0 lg mn ≤ 120371045473839766 := by decide +kernel
theorem cert : Cert pk2_20_16_16_0 ![5000000000000,1490000000000,0,0] 120371045473839766 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_16_16_0 120371045473839766 ≤ 122956974658040889 := by decide +kernel
end pk2_20_16_16_0_v

namespace pk2_20_20_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68152277],
![0,284197876,0,0],
![0,0,0,0],
![0,0,0,0],
![2267599158509,121902647155,8355226019,0],
![9308396082,175594930,1983612826,449307216],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8661580,0,0],
![0,0,0,0],
![0,0,0,0],
![1347447116847,379622579734,0,1439800287],
![4976962609066,0,80125926388,0],
![41626062180798,0,0,81502253],
![0,679002938139,43029896149,0],
![21283210560740,203550161942,3844750589,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614747356034,124294269461,22646837724,438948044]
  | some i => match i.val with
    | 1 => ![440665661628,118956113476,19356014395,406539159]
    | 3 => ![415912303650,118956113476,19356014395,431080132]
    | 4 => ![415912303650,118956113476,19356014395,431080132]
    | 5 => ![1429990699131,106308830613,19325993929,511186044]
    | 7 => ![1461082943413,106308830613,19325993929,511186044]
    | 9 => ![1330449479379,106406564157,19325993929,539825035]
    | 10 => ![1564997115511,106308830613,19325993929,511186044]
    | 12 => ![1402062453857,106308830613,21860981242,509862424]
    | 13 => ![1582921483831,106308830613,19325993929,511186044]
    | 15 => ![1486145527966,106308830613,19325993929,511186044]
    | 16 => ![1663976936019,108775790044,20032002425,495688656]
    | 17 => ![1605330421926,107051226947,19325993929,511186044]
    | 18 => ![1737176404179,109937575131,24090401790,406596707]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,155837848,96372540,200339273,200339273,200339273,200339273,96372540,96372540,96372540,96372540,70722064,133179726,129410489,154422962,174072210],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,2473822,4114412,1869444,1869444,1869444,1869444,4114412,4114412,4114412,4114412,5677916,2924208,3006982,2497384,2186703]⟩,
⟨66736,118901821309,19346231419,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626068,95626068,95626068,70336738,133179726,129410489,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,118901821309,19346231419,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626068,95626068,95626068,70336738,133179726,129410489,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,103936882,116263772,116263772,180306660,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,78533092,133179726,129410489,155937980,174072210],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3794640,3373411,3373411,2111402,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5095450,2924208,3006982,2472154,2186703]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706,118791706,118791706,118791706,118791706,118791706,118791706,103936882,118791706,118791706,181822828,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,79017089,133179726,129410489,156031855,174072210],[3302630,3302630,3302630,3302630,3302630,3302630,3302630,3794640,3302630,3302630,2093089,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5061970,2924208,3006982,2470591,2186703]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,175452703,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,76983593,133179726,129410489,155637441,174072210],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,2170029,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5202637,2924208,3006982,2477159,2186703]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,103936882,127240336,127240336,186890028,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,80634660,133179726,129410489,156345597,174072210],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3794640,3066073,3066073,2031887,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4952312,2924208,3006982,2465366,2186703]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085,113993085,113993085,113993085,113993085,113993085,113993085,103936882,113993085,113993085,170456466,110662224,217462104,217462104,217462104,217462104,110662224,110662224,110662224,110662224,78098347,133179726,132398908,155853657,174072210],[3444980,3444980,3444980,3444980,3444980,3444980,3444980,3794640,3444980,3444980,2230374,3560796,1718501,1718501,1718501,1718501,3560796,3560796,3560796,3560796,5125524,2924208,2941355,2473559,2186703]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240337,127240337,127240337,127240337,127240337,127240337,127240337,103936882,128697654,128697654,186948419,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,80913677,133179726,129410489,156399715,174072210],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3794640,3025269,3025269,2031181,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4935717,2924208,3006982,2464465,2186703]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,103936882,120829392,120829392,183044962,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,79407223,133179726,129410489,156107525,174072210],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3794640,3245576,3245576,2078328,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5034982,2924208,3006982,2469331,2186703]⟩,
⟨48940,108726077475,11586754993,0,0,0,0,[135287768,135287768,135287768,135287768,135287768,135287768,135287768,124866953,135287768,135287768,191716602,109193898,202924354,205107456,205107456,205107456,109193898,109193898,109193898,109193898,82175417,134036148,130242672,156644441,174072210],[2877915,2877915,2877915,2877915,2877915,2877915,2877915,3132527,2877915,2877915,1973590,3611850,1838221,1820243,1820243,1820243,3611850,3611850,3611850,3611850,4860674,2905401,2988707,2460389,2186703]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,113693081,130519585,130519585,186948419,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,81262503,133179726,129410489,156467373,174072210],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3455411,2982626,2982626,2031181,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4914970,2924208,3006982,2463338,2186703]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,195286040,120767914,232518984,202924354,232518984,202924354,120767914,120767914,120767914,120767914,83314867,135706161,135026759,156865447,174072210],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,1930478,3247297,1594505,1838221,1594505,1838221,3247297,3247297,3247297,3247297,4792904,2868727,2883647,2456709,2186703]⟩,
⟨65075,124237575935,22635523880,0,0,0,0,[131285217,131285217,131285217,131285217,131285217,131285217,131285217,121172708,131285217,131285217,189316009,117075954,222565047,222565047,222565047,222565047,117075954,117075954,117075954,117075954,81409091,137171734,133289516,156495805,174072210],[2965812,2965812,2965812,2965812,2965812,2965812,2965812,3235963,2965812,2965812,2002585,3350670,1676477,1676477,1676477,1676477,3350670,3350670,3350670,3350670,4906252,2836542,2921797,2462865,2186703]⟩]
private theorem success : checkAll pk2_20_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_0_0 lg mn ≤ 117432644927658752 := by decide +kernel
theorem cert : Cert pk2_20_20_0_0 ![5000000000000,1490000000000,0,0] 117432644927658752 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_0_0 117432644927658752 ≤ 120000184439908048 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,284197876,0,68152277],
![0,0,0,0],
![0,0,0,0],
![2267599158509,121902647155,10337964402,0],
![9308385036,175594930,874419,449307216],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8661580,0,0],
![0,0,0,0],
![0,0,0,0],
![1347447116847,379622579734,80125926388,408387602],
![4976962609066,0,0,1112914939],
![0,0,0,0],
![39537648033386,882553100080,14610437215,0],
![20473475428150,2452219002,25994175023,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614747372018,124294269461,22646837724,438948044]
  | some i => match i.val with
    | 1 => ![440665677613,118956113476,19356014395,406539159]
    | 3 => ![415912314698,118956113476,19356014395,431080132]
    | 4 => ![415912314698,118956113476,19356014395,431080132]
    | 5 => ![1429990715115,106308830613,19325993953,511186044]
    | 7 => ![1461082959398,106308830613,19325993953,511186044]
    | 9 => ![1330449495362,106406564157,19325993953,539825035]
    | 10 => ![1564997131494,106308830613,19325993953,511186044]
    | 12 => ![1402062464903,106308830613,21860965100,509862424]
    | 13 => ![1850728811884,106308830613,19325993953,511186044]
    | 15 => ![1486145543950,106308830613,19325993953,511186044]
    | 16 => ![1663976952003,108775790044,20032002449,495688656]
    | 17 => ![1605330437909,107051226947,19325993953,511186044]
    | 18 => ![1737176415225,109937575131,25003215451,406593750]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,155837848,96372540,200339273,200339273,200339273,200339273,96372540,96372540,96372540,96372540,70722064,133179726,129410489,148117535,167105505],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,2473822,4114412,1869444,1869444,1869444,1869444,4114412,4114412,4114412,4114412,5677916,2924208,3006982,2602390,2286179]⟩,
⟨66736,118901821309,19346231419,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626068,95626068,95626068,70336738,133179726,129410489,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,118901821309,19346231419,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626068,95626068,95626068,70336738,133179726,129410489,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2924208,3006982,2603635,2286179]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,103936882,116263772,116263772,180306660,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,78533092,133179726,129410489,149632553,167105505],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3794640,3373411,3373411,2111402,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5095450,2924208,3006982,2577160,2286179]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706,118791706,118791706,118791706,118791706,118791706,118791706,103936882,118791706,118791706,181822828,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,79017089,133179726,129410489,149726428,167105505],[3302630,3302630,3302630,3302630,3302630,3302630,3302630,3794640,3302630,3302630,2093089,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5061970,2924208,3006982,2575597,2286179]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,175452703,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,76983593,133179726,129410489,149332014,167105505],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,2170029,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5202637,2924208,3006982,2582165,2286179]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,103936882,127240336,127240336,170456466,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,80634660,133179726,129410489,150040170,167105505],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3794640,3066073,3066073,2230374,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4952312,2924208,3006982,2570372,2286179]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085,113993085,113993085,113993085,113993085,113993085,113993085,103936882,113993085,113993085,178944779,110662224,217462104,217462104,217462104,217462104,110662224,110662224,110662224,110662224,78098347,133179726,132398908,149548230,167105505],[3444980,3444980,3444980,3444980,3444980,3444980,3444980,3794640,3444980,3444980,2127851,3560796,1718501,1718501,1718501,1718501,3560796,3560796,3560796,3560796,5125524,2924208,2941355,2578564,2286179]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,103936882,128697654,128697654,200339273,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,85082476,133179726,129410489,150902863,167105505],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3794640,3025269,3025269,1869444,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4687774,2924208,3006982,2556005,2286179]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,103936882,120829392,120829392,183044962,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,79407223,133179726,129410489,149802098,167105505],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3794640,3245576,3245576,2078328,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5034982,2924208,3006982,2574337,2286179]⟩,
⟨48940,108726077475,11586754993,0,0,0,0,[135287768,135287768,135287768,135287768,135287768,135287768,135287768,124866953,135287768,135287768,191716602,109193898,205107456,205107456,202924354,205107456,109193898,109193898,109193898,109193898,82175417,134036148,130242672,150339014,167105505],[2877915,2877915,2877915,2877915,2877915,2877915,2877915,3132527,2877915,2877915,1973590,3611850,1820243,1820243,1838221,1820243,3611850,3611850,3611850,3611850,4860674,2905401,2988707,2565395,2286179]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,113693081,130519585,130519585,188856808,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,81262503,133179726,129410489,150161946,167105505],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3455411,2982626,2982626,2008131,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4914970,2924208,3006982,2568344,2286179]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,170456466,120767914,238683978,238683978,238683978,238683978,120767914,120767914,120767914,120767914,83314867,135706161,136102725,150560020,167105505],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,2230374,3247297,1543736,1543736,1543736,1543736,3247297,3247297,3247297,3247297,4792904,2868727,2860018,2561715,2286179]⟩,
⟨65075,124237575935,22635523880,0,0,0,0,[131285217,131285217,131285217,131285217,131285217,131285217,131285217,121172708,131285217,131285217,189316009,117075954,222565047,202924354,222565047,222565047,117075954,117075954,117075954,117075954,81409091,137171734,133289516,150190378,167105505],[2965812,2965812,2965812,2965812,2965812,2965812,2965812,3235963,2965812,2965812,2002585,3350670,1676477,1838221,1676477,1676477,3350670,3350670,3350670,3350670,4906252,2836542,2921797,2567871,2286179]⟩]
private theorem success : checkAll pk2_20_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_16_0 lg mn ≤ 115418622065912106 := by decide +kernel
theorem cert : Cert pk2_20_20_16_0 ![5000000000000,1490000000000,0,0] 115418622065912106 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_16_0 115418622065912106 ≤ 118007134084503854 := by decide +kernel
end pk2_20_20_16_0_v

namespace pk2_20_20_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190817200553,0,0,486936535],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,19877078938,0,528753773],
![0,0,0,0],
![0,0,0,0],
![2359066857573,28303634790,6699580556,0],
![9001823801,92423383791,2921627,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,22886798,0,0],
![0,0,0,0],
![0,0,0,0],
![1440147002277,187998536875,0,407799022],
![4976962609066,188171169806,82935273171,899502245],
![41626062180798,0,0,100962877],
![0,679977146468,19006088529,0],
![21283517133019,202575953615,27866511026,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127951975060,102057819992,26826549020,481588707]
  | some i => match i.val with
    | 1 => ![440665661627,115282640511,20185051458,406538938]
    | 3 => ![415912303649,115282640511,20185051458,432358934]
    | 4 => ![415912303649,115282640511,20185051458,432358934]
    | 5 => ![973291537290,91557708941,20155030991,612930160]
    | 7 => ![1171740042784,91557708941,20155030991,612930160]
    | 9 => ![918162131501,91557708941,20155030991,612930160]
    | 10 => ![1065310007171,93661911323,20181660440,612930160]
    | 12 => ![849986933057,93104669910,21526955792,648346902]
    | 13 => ![1231643495008,91557708941,20155030991,612930160]
    | 15 => ![995932984099,92075455206,20155030991,612930160]
    | 16 => ![821097361394,94234413188,20155030991,671423823]
    | 17 => ![1077041098518,93930174174,20155030991,612930160]
    | 18 => ![1044552858139,93187253117,22885435381,552988677]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863447,100334165,3946940,[67478977,67478977,67478977,67478977,67478977,67478977,67478977,55833362,79506135,79506135,151317496,93577084,181365739,181365739,181365739,170456466,93577084,93577084,93577084,93577084,70722064,133179726,129410489,154422962,174072210],[5962657,5962657,5962657,5962657,5962657,5962657,5962657,7244217,5028140,5028140,2549100,4241817,2098610,2098610,2098610,2230374,4241817,4241817,4241817,4241817,5677916,2924208,3006982,2497384,2186703]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,133179726,129410489,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,133179726,129410489,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,116031130,116031130,167985210,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,76042796,133179726,129410489,155454965,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3379925,3379925,2271529,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5267717,2924208,3006982,2480198,2186703]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,96374955,136118666,136118666,177662213,96609711,181365739,181365739,181365739,181365739,96609711,96554423,96554423,96554423,79131926,133179726,129410489,156054129,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4114310,2859668,2859668,2143342,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5054026,2924208,3006982,2470220,2186703]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947,98112947,98112946,98112947,98112947,98112947,98112947,77346136,110140104,110140104,165296916,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,75184628,133179726,129410489,155288516,174072210],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,2316298,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5327081,2924208,3006982,2482970,2186703]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,172472330,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,77475191,133179726,129410489,155732791,174072210],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,2206026,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5168631,2924208,3006982,2475571,2186703]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,161972462,100166280,190633576,190633576,190633576,190633576,100166280,100166280,100166280,100166280,74123383,134256765,131027989,155082678,174072210],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,2371660,3954037,1986671,1986671,1986671,1986671,3954037,3954037,3954037,3954037,5407150,2900556,2971461,2486398,2186703]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,100870191,136118666,136118666,177662213,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,80064408,133179726,129410489,156234992,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,3924280,2859668,2859668,2143342,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,4989522,2924208,3006982,2467208,2186703]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392,106423392,106423392,106423392,106423393,106423392,106423393,83182166,118450550,118450550,169089281,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,76395242,133179726,129410489,155523325,174072210],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3312182,3312182,2253142,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5243336,2924208,3006982,2479060,2186703]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788,87740788,87740788,87740788,87740788,87740788,87740788,70062265,99767946,99767946,160563714,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,73673678,133179726,129410489,154995454,174072210],[4536601,4536601,4536601,4536601,4536601,4536601,4536601,5730440,3970876,3970876,2395121,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5442949,2924208,3006982,2487850,2186703]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,127117622,127117622,173044389,96609711,181365739,181365739,181365739,181365739,96609711,96554423,96554423,96554423,77657806,133179726,129410489,155768210,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3069509,3069509,2199117,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5155998,2924208,3006982,2474982,2186703]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806,111618806,111618806,111618806,111618806,111618806,111618806,86830657,123645964,123645964,171460142,106033609,199808363,199808363,199808363,199808363,106033609,106033609,106033609,106033609,77152077,134314261,132629249,155670120,174072210],[3527535,3527535,3527535,3527535,3527535,3527535,3527535,4583799,3166714,3166714,2218252,3721735,1875856,1875856,1875856,1875856,3721735,3721735,3721735,3721735,5190982,2899293,2936297,2476615,2186703]⟩,
⟨65075,102011129487,26813354942,0,0,0,0,[120530697,120530697,120530697,120530697,120530697,120530697,120530697,93089053,132557855,132557855,175526969,108548598,202924354,226221019,226221019,226221019,108548598,108548598,108548598,108548598,78450305,140490202,137239005,155921922,174072210],[3253939,3253939,3253939,3253939,3253939,3253939,3253939,4266467,2937865,2937865,2169132,3634288,1838221,1646370,1646370,1646370,3634288,3634288,3634288,3634288,5101177,2763668,2835065,2472422,2186703]⟩]
private theorem success : checkAll pk2_20_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_4_0 lg mn ≤ 112740588299706038 := by decide +kernel
theorem cert : Cert pk2_20_20_4_0 ![5000000000000,1490000000000,0,0] 112740588299706038 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_4_0 112740588299706038 ≤ 115308484117944102 := by decide +kernel
end pk2_20_20_4_0_v

namespace pk2_20_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68152277],
![0,284197876,0,0],
![0,0,0,0],
![0,0,0,0],
![2267599158509,35836793381,8346580265,0],
![9308554988,86241448704,1992259107,449307216],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8661580,0,0],
![0,0,0,0],
![0,0,0,0],
![1347447116847,415177920198,0,1449181825],
![6704204999172,0,83411509137,0],
![41635789911779,0,0,0],
![0,630274211255,44882730133,0],
![21969480034553,216723548364,3948919356,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614747496085,124294269461,22646837724,438948684]
  | some i => match i.val with
    | 1 => ![440665796023,118956113476,19356014395,406539159]
    | 3 => ![415912069844,118956113476,19356014395,431080132]
    | 4 => ![415912069844,118956113476,19356014395,431080132]
    | 5 => ![1429990502317,106308830613,19325993402,511185836]
    | 7 => ![1461083077809,106308830613,19325993402,511185836]
    | 9 => ![1330449282563,106406564157,19325993402,539825035]
    | 10 => ![1564997249905,106308830613,19325993402,511185836]
    | 12 => ![1402062297551,106308830613,21860994930,509862424]
    | 13 => ![1582921618225,106308830613,19325993402,511185836]
    | 15 => ![1486145662360,106308830613,19325993402,511185836]
    | 16 => ![1610757746891,108111704152,20559002670,484120765]
    | 17 => ![1605330556320,107051226947,19325993402,511185836]
    | 18 => ![1737176245273,109937575131,24090415478,406596499]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,155837848,96372540,200339273,200339273,200339273,200339273,96372540,96372540,96372540,96372540,70722064,137165290,133283254,159667295,179897305],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,2473822,4114412,1869444,1869444,1869444,1869444,4114412,4114412,4114412,4114412,5677916,2836684,2921935,2410049,2116346]⟩,
⟨66736,118901821309,19346231419,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626068,95626068,95626068,70336738,137165290,133283254,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,118901821309,19346231419,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626068,95626068,95626068,70336738,137165290,133283254,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,103936882,116263772,116263772,180306660,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,78533092,137165290,133283254,161182312,179897305],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3794640,3373411,3373411,2111402,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5095450,2836684,2921935,2384819,2116346]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706,118791706,118791706,118791706,118791706,118791706,118791706,103936882,118791706,118791706,181822828,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,79017089,137165290,133283254,161276188,179897305],[3302630,3302630,3302630,3302630,3302630,3302630,3302630,3794640,3302630,3302630,2093089,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5061970,2836684,2921935,2383256,2116346]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,175452703,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,76983593,137165290,133283254,160881773,179897305],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,2170029,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5202637,2836684,2921935,2389824,2116346]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,103936882,127240336,127240336,186890028,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,80634660,137165290,133283254,161589930,179897305],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3794640,3066073,3066073,2031887,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4952312,2836684,2921935,2378031,2116346]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085,113993085,113993085,113993085,113993085,113993085,113993085,103936882,113993085,113993085,170456466,110662224,217462104,217462104,217462104,217462104,110662224,110662224,110662224,110662224,78098347,137165290,136271673,161097990,179897305],[3444980,3444980,3444980,3444980,3444980,3444980,3444980,3794640,3444980,3444980,2230374,3560796,1718501,1718501,1718501,1718501,3560796,3560796,3560796,3560796,5125524,2836684,2856308,2386223,2116346]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,103936882,128697654,128697654,186890028,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,80913677,137165290,133283254,161644048,179897305],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3794640,3025269,3025269,2031887,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4935717,2836684,2921935,2377130,2116346]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,103936882,120829392,120829392,183044962,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,79407223,137165290,133283254,161351858,179897305],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3794640,3245576,3245576,2078328,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5034982,2836684,2921935,2381996,2116346]⟩,
⟨48940,108062290320,11724830034,0,0,0,0,[130960860,130960860,130960860,130960860,130960860,130960860,130960860,120873334,130960860,130960860,189121470,111088730,202924354,208666669,208666669,208666669,111088730,111088730,111088730,111088730,81346990,138660988,134736620,161728092,179897305],[2972935,2972935,2972935,2972935,2972935,2972935,2972935,3244346,2972935,2972935,2004935,3545966,1838221,1790932,1790932,1790932,3545966,3545966,3545966,3545966,4909945,2803838,2890018,2375730,2116346]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519584,130519584,130519584,130519585,130519584,130519584,130519584,113693081,130519585,130519585,186890028,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,81262503,137165290,133283254,161711706,179897305],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3455411,2982626,2982626,2031887,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4914970,2836684,2921935,2376003,2116346]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,195286040,120767914,232518984,232518984,232518984,202924354,120767914,120767914,120767914,120767914,83314867,140175764,138899524,162109780,179897305],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,1930478,3247297,1594505,1594505,1594505,1838221,3247297,3247297,3247297,3247297,4792904,2770573,2798599,2369374,2116346]⟩,
⟨65075,124237575935,22635523880,0,0,0,0,[131285217,131285217,131285217,131285217,131285217,131285217,131285217,121172708,131285217,131285217,189316009,117075954,222565047,222565047,222565047,222565047,117075954,117075954,117075954,117075954,81409091,141157298,137162281,161740138,179897305],[2965812,2965812,2965812,2965812,2965812,2965812,2965812,3235963,2965812,2965812,2002585,3350670,1676477,1676477,1676477,1676477,3350670,3350670,3350670,3350670,4906252,2749018,2836750,2375529,2116346]⟩]
private theorem success : checkAll pk2_20_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_0_0 lg mn ≤ 119570996421510136 := by decide +kernel
theorem cert : Cert pk2_20_4_0_0 ![5000000000000,1490000000000,0,0] 119570996421510136 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_0_0 119570996421510136 ≤ 122115386489084307 := by decide +kernel
end pk2_20_4_0_0_v

namespace pk2_20_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190817200553,0,0,486936535],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,19877078938,0,528753773],
![0,0,0,0],
![0,0,0,0],
![2359066857573,29155605246,6699580556,0],
![9002057607,91571413335,2922152,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,22886798,0,0],
![0,0,0,0],
![0,0,0,0],
![1440147002276,187998536875,0,407799022],
![6704204999173,223726510270,86220855920,823448202],
![41635789911779,0,0,104896204],
![0,631248419581,20043780654,0],
![21969786531932,215749340036,28785821652,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127952141434,99236481856,27356866546,481588707]
  | some i => match i.val with
    | 1 => ![440665796022,115282640511,20185051458,406538938]
    | 3 => ![415912069843,115282640511,20185051458,432358934]
    | 4 => ![415912069843,115282640511,20185051458,432358786]
    | 5 => ![973291340476,91557708941,20155030466,612929952]
    | 7 => ![1171739845968,91557708941,20155030466,612929952]
    | 9 => ![918161934686,91557708941,20155030466,612929952]
    | 10 => ![1065309810355,93661911323,20181660440,612929952]
    | 12 => ![849986699251,93104669910,21526969480,648346902]
    | 13 => ![1231643298194,91557708941,20155030466,612929952]
    | 15 => ![995932787284,92075455206,20155030466,612929952]
    | 16 => ![821097164578,94234413188,20155030466,671423823]
    | 17 => ![1077041232912,93930174174,20155030466,612929952]
    | 18 => ![1044552624333,93187253117,22885449069,552988395]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863447,100334165,3946940,[67478977,67478977,67478977,67478977,67478977,67478977,67478977,55833362,79506135,79506135,151317496,93577084,181365739,181365739,181365739,170456466,93577084,93577084,93577084,93577084,70722064,137165291,133283254,159667295,179897305],[5962657,5962657,5962657,5962657,5962657,5962657,5962657,7244217,5028140,5028140,2549100,4241817,2098610,2098610,2098610,2230374,4241817,4241817,4241817,4241817,5677916,2836684,2921935,2410049,2116346]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,137165290,133283254,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975814,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,137165291,133283254,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,116031130,116031130,167985210,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,76042796,137165290,133283254,160699297,179897305],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3379925,3379925,2271529,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5267717,2836684,2921935,2392863,2116346]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003973,104003973,104003973,104003973,104003973,104003973,104003973,96374955,136118666,136118666,177662213,96609711,181365739,181365739,181365739,181365739,96609711,96554423,96554422,96554422,79131926,137165290,133283254,161298461,179897305],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4114310,2859668,2859668,2143342,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5054026,2836684,2921935,2382885,2116346]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947,98112947,98112947,98112946,98112947,98112947,98112947,77346136,110140104,110140104,165296916,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,75184628,137165291,133283254,160532848,179897305],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,2316298,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5327081,2836684,2921935,2395635,2116346]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,172472330,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,77475191,137165290,133283254,160977123,179897305],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,2206026,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5168631,2836684,2921935,2388236,2116346]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,161972462,100166280,190633576,190633576,190633576,190633576,100166280,100166280,100166280,100166280,74123383,138448678,134900754,160327010,179897305],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,2371660,3954037,1986671,1986671,1986671,1986671,3954037,3954037,3954037,3954037,5407150,2808500,2886414,2399063,2116346]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003973,104003973,104003973,104003973,104003973,104003973,104003973,100870191,136118666,136118666,180583305,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,80064408,137165290,133283254,161479324,179897305],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,3924280,2859668,2859668,2108060,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,4989522,2836684,2921935,2379873,2116346]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392,106423393,106423393,106423393,106423392,106423393,106423392,83182166,118450550,118450550,169089281,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,76395242,137165291,133283254,160767657,179897305],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3312182,3312182,2253142,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5243336,2836684,2921935,2391724,2116346]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788,87740788,87740788,87740788,87740788,87740788,87740788,70062265,99767946,99767946,160563714,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,73673678,137165291,133283254,160239786,179897305],[4536601,4536601,4536601,4536601,4536601,4536601,4536601,5730440,3970876,3970876,2395121,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5442949,2836684,2921935,2400515,2116346]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,127117622,127117622,173044389,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,77657806,137165290,133283254,161012543,179897305],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3069509,3069509,2199117,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5155998,2836684,2921935,2387646,2116346]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806,111618806,111618806,111618806,111618806,111618806,111618806,86830657,123645964,123645964,171460142,106033609,199808363,199808363,199808363,199808363,106033609,106033609,106033609,106033609,77152077,138517191,136502014,160914452,179897305],[3527535,3527535,3527535,3527535,3527535,3527535,3527535,4583799,3166714,3166714,2218252,3721735,1875856,1875856,1875856,1875856,3721735,3721735,3721735,3721735,5190982,2806995,2851249,2389280,2116346]⟩,
⟨65075,99191060525,27343433906,0,0,0,0,[120530697,120530697,120530697,120530697,120530697,120530697,120530697,93089053,132557855,132557855,175526969,108548598,202924354,229802634,229802634,229802634,108548598,108548598,108548598,108548598,78450305,143535743,141736863,161166255,179897305],[3253939,3253939,3253939,3253939,3253939,3253939,3253939,4266467,2937865,2937865,2169132,3634288,1838221,1616875,1616875,1616875,3634288,3634288,3634288,3634288,5101177,2696786,2736290,2385086,2116346]⟩]
private theorem success : checkAll pk2_20_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_4_0 lg mn ≤ 114878929656829764 := by decide +kernel
theorem cert : Cert pk2_20_4_4_0 ![5000000000000,1490000000000,0,0] 114878929656829764 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_4_0 114878929656829764 ≤ 117423684274935127 := by decide +kernel
end pk2_20_4_4_0_v

namespace pk2_21_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054576038463,114068556801,9348223323,0],
![10468354492,207618305,1678801905,540181884],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,20827668,0,0],
![0,0,0,0],
![0,0,0,0],
![1268760769812,205011479585,82346328332,1504464407],
![6704204999172,210566525886,0,0],
![0,0,0,0],
![41635789911779,630347874834,44882730133,0],
![21968320235049,216649884784,3949794323,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935940850918,114563855757,19702113384,451439995]
  | some i => match i.val with
    | 1 => ![440665755581,117289521424,19732134376,406539132]
    | 3 => ![440665755581,117289521424,19732134376,406539280]
    | 4 => ![440665755581,117289521424,19732134376,406539280]
    | 5 => ![1874324054569,114027033570,19702113384,456138529]
    | 7 => ![1890443996292,114027033570,19702113384,451623830]
    | 9 => ![1726910994781,114027033570,21664238419,497422904]
    | 10 => ![2051107186157,116232945096,20525335708,422828709]
    | 12 => ![1987386969363,115309453772,23145093667,429103491]
    | 13 => ![1945076257382,114032608859,19702113384,451439995]
    | 15 => ![1968840502678,115040665483,19702113384,451439995]
    | 16 => ![2228746344382,119096278292,23168719399,378977910]
    | 17 => ![2125075428299,117304959858,21265519078,398862977]
    | 18 => ![2449103148583,123458822223,26746022401,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,117235978969,19722182203,135946600,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,137165290,133283254,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,117235978969,19722182203,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,170456466,98049289,97998933,97998933,97998933,70336738,137165290,133283254,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,2230374,4043530,4045658,4045658,4045658,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,117235978969,19722182203,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,137165290,133283254,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,191586108,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,80908897,137165290,133283254,161643121,179897305],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,1975166,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4936001,2836684,2921935,2377145,2116346]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,170456466,110535381,207533203,207533203,207533203,202924354,110485302,110485302,110485302,110485302,81159827,137165290,133283254,161691791,179897305],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,2230374,3565206,1800266,1800266,1800266,1838221,3566948,3566948,3566948,3566948,4921077,2836684,2921935,2376335,2116346]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,184397763,114034434,220786988,220786988,170456466,220786988,114034434,114034434,114034434,114034434,78614206,137165290,135596415,161198045,179897305],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2061989,3443542,1691120,1691120,2230374,1691120,3443542,3443542,3443542,3443542,5089839,2836684,2871137,2384557,2116346]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619601,138619600,138619600,138619601,138619601,200206639,113445200,213093011,213093011,213093011,213093011,113445200,113445200,113445200,113445200,83660776,138163897,134253598,162176872,179897305],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,1871046,3464030,1754481,1754481,1754481,1754481,3464030,3464030,3464030,3464030,4772331,2814754,2900625,2368256,2116346]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,170456466,121889339,230788266,230788266,230788266,230788266,121889339,121889339,121889339,121889339,82668879,138229210,137341921,161984485,179897305],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2230374,3215898,1608758,1608758,1608758,1608758,3215898,3215898,3215898,3215898,4831325,2813320,2832805,2371460,2116346]⟩,
⟨46746,113980531520,7958377465,0,0,0,0,[127806085,127806085,127806085,127806085,127806085,127806085,127806085,127806085,127806085,127806085,170456466,110535381,207533203,202924354,207533203,207533203,110485302,110485302,110485302,110485302,82010256,137165290,133283254,161856739,179897305],[3050233,3050233,3050233,3050233,3050233,3050233,3050233,3050233,3050233,3050233,2230374,3565206,1800266,1838221,1800266,1800266,3566948,3566948,3566948,3566948,4870497,2836684,2921935,2373588,2116346]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059793,133059793,133059793,133059793,133059793,196195050,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,82380181,137165290,133283254,161928489,179897305],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,1919499,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4848495,2836684,2921935,2372393,2116346]⟩,
⟨48940,119041923072,9440945461,0,0,0,0,[150624957,150624957,150624957,150624957,150624957,150624957,150624957,150624957,150624957,150624957,208868910,122950643,230947828,202924354,230947828,230947828,122950643,122950643,122950643,122950643,86425979,141370830,137369769,162713207,179897305],[2560633,2560633,2560633,2560633,2560633,2560633,2560633,2560633,2560633,2560633,1789267,3186182,1607444,1838221,1607444,1607444,3186182,3186182,3186182,3186182,4607868,2744329,2832193,2359325,2116346]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618593,143618592,143618592,143618593,143618593,170456466,116106534,218092003,218092003,218092003,202924354,116106534,116106534,116106534,116106534,84812197,139061774,135126063,162400200,179897305],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2230374,3377813,1713313,1713313,1713313,1838221,3377813,3377813,3377813,3377813,4703849,2795036,2881466,2364537,2116346]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,219614242,135812850,250671240,255107921,255107921,202924354,135812850,135812850,135812850,135812850,89856145,144990077,141586389,163378518,179897305],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,1700778,2866384,1445019,1422285,1422285,1838221,2866384,2866384,2866384,2866384,4429757,2664849,2739595,2348245,2116346]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,194590757,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,81868052,137165290,133283254,161829157,179897305],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,1938876,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4878954,2836684,2921935,2374047,2116346]⟩]
private theorem success : checkAll pk2_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_0_0_0 lg mn ≤ 121438900538440238 := by decide +kernel
theorem cert : Cert pk2_21_0_0_0 ![5000000000000,1490000000000,0,0] 121438900538440238 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_0_0_0 121438900538440238 ≤ 123897695556657492 := by decide +kernel
end pk2_21_0_0_0_v

namespace pk2_21_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054576038463,114068556801,9348223323,0],
![10468197867,207618305,1678801905,540181884],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,20827668,0,0],
![0,0,0,0],
![0,0,0,0],
![1268760769812,205011479585,79060745583,1576585121],
![4976962609067,175011185422,0,0],
![0,0,0,0],
![41626062180798,679076601719,43029896149,0],
![21282050758955,203476498363,3845625030,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935941047731,114563855757,19702113910,451439995]
  | some i => match i.val with
    | 1 => ![440665989386,117289521424,19732134376,406539280]
    | 3 => ![440665989386,117289521424,19732134376,406539280]
    | 4 => ![440665989386,117289521424,19732134376,406539132]
    | 5 => ![1874323920173,114027033570,19702113910,456138529]
    | 7 => ![1890443861895,114027033570,19702113910,451623830]
    | 9 => ![1726910828406,114027033570,21664224731,497422904]
    | 10 => ![2051107051762,116232945096,20525335334,422828709]
    | 12 => ![1987386802988,115309453772,23145079979,429103491]
    | 13 => ![1945076122986,114032608859,19702113910,451439995]
    | 15 => ![1968840368283,115040665483,19702113910,451439995]
    | 16 => ![2272249347818,119957531600,22737921313,371731531]
    | 17 => ![2125075293903,117304959858,21265519604,398863186]
    | 18 => ![2449103305208,123458822223,26746008713,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,117235978969,19722182203,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998932,97998932,97998932,70336738,133179726,129410489,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,117235978969,19722182203,135946601,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772198,80772199,80772199,80772199,80772199,158467783,98049289,207533203,207533203,207533203,170456466,98049289,97998932,97998932,97998932,70336738,133179726,129410489,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,2230374,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,117235978969,19722182203,135946601,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,133179727,129410489,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,191586108,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,80908897,133179726,129410489,156398788,174072210],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,1975166,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4936001,2924208,3006982,2464480,2186703]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,170456466,110535381,207533203,207533203,207533203,202924354,110485302,110485302,110485302,110485302,81159827,133179726,129410489,156447458,174072210],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,2230374,3565206,1800266,1800266,1800266,1838221,3566948,3566948,3566948,3566948,4921077,2924208,3006982,2463670,2186703]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,184397763,114034434,220786988,220786988,170456466,220786988,114034434,114034434,114034434,114034434,78614206,133179726,131723650,155953712,174072210],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2061989,3443542,1691120,1691120,2230374,1691120,3443542,3443542,3443542,3443542,5089839,2924208,2956184,2471892,2186703]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,200206639,113445200,213093011,213093011,213093011,213093011,113445200,113445200,113445200,113445200,83660776,134178333,130380833,156932539,174072210],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,1871046,3464030,1754481,1754481,1754481,1754481,3464030,3464030,3464030,3464030,4772331,2902278,2985673,2455592,2186703]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,170456466,121889339,230788266,230788266,230788266,230788266,121889339,121889339,121889339,121889339,82668879,134072584,133469156,156740152,174072210],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2230374,3215898,1608758,1608758,1608758,1608758,3215898,3215898,3215898,3215898,4831325,2904601,2917852,2458796,2186703]⟩,
⟨46746,113980531520,7958377465,0,0,0,0,[127806085,127806085,127806085,127806085,127806085,127806085,127806085,127806085,127806085,127806085,170456466,110535381,207533203,202924354,207533203,207533203,110485302,110485302,110485302,110485302,82010256,133179726,129410489,156612406,174072210],[3050233,3050233,3050233,3050233,3050233,3050233,3050233,3050233,3050233,3050233,2230374,3565206,1800266,1838221,1800266,1800266,3566948,3566948,3566948,3566948,4870497,2924208,3006982,2460923,2186703]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059793,133059793,133059793,133059792,196195050,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,82380181,133179726,129410489,156684156,174072210],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,1919499,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4848495,2924208,3006982,2459728,2186703]⟩,
⟨48940,119902788947,9261875875,0,0,0,0,[153565004,153565004,153565004,153565004,153565004,153565004,153565004,153565004,153565004,153565004,210990253,121401746,228038414,228038414,228038414,228038414,121401746,121401746,121401746,121401746,87103162,136862701,132989229,157600220,174072210],[2511672,2511672,2511672,2511672,2511672,2511672,2511672,2511672,2511672,2511672,1771797,3229550,1631403,1631403,1631403,1631403,3229550,3229550,3229550,3229550,4568807,2843329,2928391,2444473,2186703]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618593,143618593,143618593,143618592,143618592,143618592,143618592,143618592,143618593,143618592,170456466,116106534,218092003,218092003,218092003,202924354,116106534,116106534,116106534,116106534,84812197,135076210,131253298,157155867,174072210],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2230374,3377813,1713313,1713313,1713313,1838221,3377813,3377813,3377813,3377813,4703849,2882561,2966513,2451872,2186703]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,219614242,135812850,250671240,250671240,250671240,202924354,135812850,135812850,135812850,135812850,89856145,139746406,137713624,158134185,174072210],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,1700778,2866384,1445019,1445019,1445019,1838221,2866384,2866384,2866384,2866384,4429757,2780002,2824642,2435580,2186703]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,194590757,110535381,207533203,207533203,207533203,207533203,110485303,110485303,110485303,110485303,81868052,133179726,129410489,156584825,174072210],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,1938876,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4878954,2924208,3006982,2461382,2186703]⟩]
private theorem success : checkAll pk2_21_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_16_0_0 lg mn ≤ 119300549278221363 := by decide +kernel
theorem cert : Cert pk2_21_16_0_0 ![5000000000000,1490000000000,0,0] 119300549278221363 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_16_0_0 119300549278221363 ≤ 121782497219475754 := by decide +kernel
end pk2_21_16_0_0_v

namespace pk2_21_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231651,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054576038463,114508312295,10927780287,542959461],
![10468197866,207618306,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,20827668,0,0],
![0,0,0,0],
![0,0,0,0],
![1268760769812,205011479585,0,1435611641],
![4976962609066,175224139324,79060745583,0],
![0,0,0,140374396],
![41626062180798,678863647816,20595803468,0],
![21282050758956,203689452266,26279717713,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1813259249217,113374324173,19801358849,473240222]
  | some i => match i.val with
    | 1 => ![440665989388,116849765929,19831379316,406539280]
    | 3 => ![440665989388,116849765929,19831379316,406539280]
    | 4 => ![440665989388,116849765929,19831379316,406539280]
    | 5 => ![1874323920174,113890715493,19801358849,456138529]
    | 7 => ![1890443861896,114027033570,19801358849,451623830]
    | 9 => ![1726910828407,113374324173,21725513076,497422904]
    | 10 => ![2051107051763,116232945096,20525335828,423500439]
    | 12 => ![1987386802989,115309453772,23145079538,429103491]
    | 13 => ![2458775972850,114116478149,19801358849,448662418]
    | 15 => ![1968840368284,115040665483,19801358849,448662418]
    | 16 => ![2274892136673,120009852714,22764367713,371291328]
    | 17 => ![2125075293904,117304959858,21265519198,398863337]
    | 18 => ![2449103305209,123458822223,26845253653,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116796421298,19821382498,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998932,97998932,97998932,70336738,133179726,129410489,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,116796421298,19821382498,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,202924354,98049289,97998932,97998932,97998932,70336738,133179726,129410489,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1838221,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,116796421298,19821382498,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,202924354,170456466,98049289,97998933,97998933,97998933,70336738,133179726,129410489,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1838221,2230374,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,191586108,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,80908897,133179726,129410489,156398788,174072210],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,1975166,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4936001,2924208,3006982,2464480,2186703]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761529,127761529,127761529,127761529,192372173,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,81159827,133179726,129410489,156447458,174072210],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,1965672,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4921077,2924208,3006982,2463670,2186703]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,184397763,114034434,220530643,220530643,220530643,220530643,114034434,114034434,114034434,114034434,78614206,133179727,131678910,155953712,174072210],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2061989,3443542,1693231,1693231,1693231,1693231,3443542,3443542,3443542,3443542,5089839,2924208,2957166,2471892,2186703]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619601,138619600,138619600,138619600,170456466,113088365,212422739,212422739,212422739,212422739,113088365,113088365,113088365,113088365,83660776,134057944,130263851,156932539,174072210],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2230374,3476438,1760000,1760000,1760000,1760000,3476438,3476438,3476438,3476438,4772331,2904922,2988242,2455592,2186703]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,197099425,121889339,230117994,230117994,230117994,230117994,121889339,121889339,121889339,121889339,82668879,134527019,133352174,156740152,174072210],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,1908576,3215898,1614278,1614278,1614278,1614278,3215898,3215898,3215898,3215898,4831325,2894621,2920421,2458796,2186703]⟩,
⟨46746,114064363082,7940304199,0,0,0,0,[128476358,128476358,128476358,128476358,128476358,128476358,128476358,128476358,128476358,128476358,207533203,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,90006714,133179726,129410489,158163390,174072210],[3031465,3031465,3031465,3031465,3031465,3031465,3031465,3031465,3031465,3031465,1800266,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4422152,2924208,3006982,2435094,2186703]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,170456466,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,82380181,133179726,129410489,156684156,174072210],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2230374,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4848495,2924208,3006982,2459728,2186703]⟩,
⟨48940,119955086525,9250997402,0,0,0,0,[153743612,153743612,153743612,153743612,153743612,153743612,153743612,153743612,153743612,153743612,211119124,121139996,227546750,227546750,227546750,227546750,121139996,121139996,121139996,121139996,87144301,136774393,132903419,157608199,174072210],[2508698,2508698,2508698,2508698,2508698,2508698,2508698,2508698,2508698,2508698,1770736,3236879,1635452,1635452,1635452,1635452,3236879,3236879,3236879,3236879,4566729,2845268,2930276,2444340,2186703]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,203813581,115749699,217421731,217421731,217421731,217421731,115749699,115749699,115749699,115749699,84812197,134955821,131136317,157155867,174072210],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,1830898,3387805,1718833,1718833,1718833,1718833,3387805,3387805,3387805,3387805,4703849,2885204,2969082,2451872,2186703]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,219614242,135812850,255107921,255107921,255107921,255107921,135812850,135812850,135812850,135812850,89856145,140200840,137713624,158134185,174072210],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,1700778,2866384,1422285,1422285,1422285,1422285,2866384,2866384,2866384,2866384,4429757,2770022,2824642,2435580,2186703]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,170456466,110535381,202924354,207533203,207533203,207533203,110485302,110485302,110485302,110485302,79958338,133179726,129410489,156214419,174072210],[3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,2230374,3565206,1838221,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4996859,2924208,3006982,2467551,2186703]⟩]
private theorem success : checkAll pk2_21_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_0_0 lg mn ≤ 118389336219597323 := by decide +kernel
theorem cert : Cert pk2_21_17_0_0 ![5000000000000,1490000000000,0,0] 118389336219597323 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_0_0 118389336219597323 ≤ 120799449969085850 := by decide +kernel
end pk2_21_17_0_0_v

namespace pk2_21_17_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231651,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054576038463,30098057230,8566548051,0],
![10468186819,84617873371,2361232237,542959461],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,20827668,0,0],
![0,0,0,0],
![0,0,0,0],
![1268760769812,380235618908,79060745583,374606535],
![4976962609066,0,0,1201379501],
![0,0,0,0],
![39537648033386,694702427216,36851346416,0],
![20472315626368,190258702404,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1813259265201,113374324173,19801358874,473240222]
  | some i => match i.val with
    | 1 => ![440666000435,116849765929,19831379316,406539280]
    | 3 => ![440666000435,116849765929,19831379316,406539280]
    | 4 => ![440666000435,116849765929,19831379316,406539280]
    | 5 => ![1874323936159,113890715493,19801358874,456138529]
    | 7 => ![1890443877881,114027033570,19801358874,451623830]
    | 9 => ![1726910839454,113374324173,20997799991,497423495]
    | 10 => ![2051107067747,116232945096,20525335853,423500439]
    | 12 => ![1987386814036,115309453772,23145063395,429103491]
    | 13 => ![2458775988834,114116478149,19801358874,448662418]
    | 15 => ![1968840384269,115040665483,19801358874,448662418]
    | 16 => ![2263540241088,119785118059,22876776447,373182139]
    | 17 => ![2125075309888,117304959858,21265519223,398863338]
    | 18 => ![2449103316256,123458822223,26845237511,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116796421298,19821382498,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,202924354,98049289,97998932,97998932,97998932,70336738,133179726,129410489,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1838221,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,116796421298,19821382498,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,133179726,129410489,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,116796421298,19821382498,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,133179726,129410489,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2603635,2286179]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672093,126672092,126672092,126672092,126672092,191586108,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,80908897,133179726,129410489,150093361,167105505],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,1975166,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4936001,2924208,3006982,2569486,2286179]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,191586108,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,81159827,133179726,129410489,150142031,167105505],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,1975166,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4921077,2924208,3006982,2568676,2286179]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,184397763,114034434,215613633,215613633,215613633,215613633,114034434,114034434,114034434,114034434,78614206,133179726,130820753,149648285,167105505],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2061989,3443542,1733723,1733723,1733723,1733723,3443542,3443542,3443542,3443542,5089839,2924208,2976012,2576898,2286179]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,170456466,113088365,202924354,212422739,212422739,212422739,113088365,113088365,113088365,113088365,83660776,134057944,130263851,150627112,167105505],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2230374,3476438,1838221,1760000,1760000,1760000,3476438,3476438,3476438,3476438,4772331,2904922,2988242,2560598,2286179]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,197099425,121889339,230117994,230117994,202924354,230117994,121889339,121889339,121889339,121889339,82668879,134527019,133352174,150434725,167105505],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,1908576,3215898,1614278,1614278,1838221,1614278,3215898,3215898,3215898,3215898,4831325,2894621,2920421,2563801,2286179]⟩,
⟨46746,114064363082,7940304199,0,0,0,0,[128476358,128476358,128476358,128476358,128476358,128476358,128476358,128476358,128476358,128476358,170456466,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,90006714,133179726,129410489,151857963,167105505],[3031465,3031465,3031465,3031465,3031465,3031465,3031465,3031465,3031465,3031465,2230374,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4422152,2924208,3006982,2540100,2286179]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059793,133059793,133059793,133059793,133059792,133059792,191586108,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,82380181,133179726,129410489,150378729,167105505],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,1975166,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4848495,2924208,3006982,2564734,2286179]⟩,
⟨48940,119730452966,9297723657,0,0,0,0,[152976438,152976438,152976438,152976438,152976438,152976438,152976438,152976438,152976438,152976438,170456466,121544164,228305930,228305930,228305930,228305930,121544164,121544164,121544164,121544164,86967597,136910750,133035918,151268499,167105505],[2521474,2521474,2521474,2521474,2521474,2521474,2521474,2521474,2521474,2521474,2230374,3225563,1629200,1629200,1629200,1629200,3225563,3225563,3225563,3225563,4575654,2842273,2927366,2549916,2286179]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,170456466,115749699,217421731,217421731,217421731,217421731,115749699,115749699,115749699,115749699,84812197,134955821,131136317,150850440,167105505],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2230374,3387805,1718833,1718833,1718833,1718833,3387805,3387805,3387805,3387805,4703849,2885204,2969082,2556878,2286179]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,219614242,135812850,255107921,202924354,202924354,255107921,135812850,135812850,135812850,135812850,89856145,140200840,137713624,151828758,167105505],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,1700778,2866384,1422285,1838221,1838221,1422285,2866384,2866384,2866384,2866384,4429757,2770022,2824642,2540586,2286179]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,188608388,110535381,202924354,207533203,207533203,207533203,110485302,110485302,110485302,110485302,79958338,133179726,129410489,149908992,167105505],[3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,2011132,3565206,1838221,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4996859,2924208,3006982,2572557,2286179]⟩]
private theorem success : checkAll pk2_21_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_16_0 lg mn ≤ 116375090377332100 := by decide +kernel
theorem cert : Cert pk2_21_17_16_0 ![5000000000000,1490000000000,0,0] 116375090377332100 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_16_0 116375090377332100 ≤ 118806180911505443 := by decide +kernel
end pk2_21_17_16_0_v

namespace pk2_21_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231651,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054576038463,114508312295,10927780287,542959461],
![10468354492,207618306,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,20827668,0,0],
![0,0,0,0],
![0,0,0,0],
![1268760769812,205011479585,0,1503865321],
![6704204999172,210779479789,82346328332,0],
![0,0,0,0],
![41635789911779,630134920931,21633495593,0],
![21968320235049,216862838687,27199028864,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1813259052403,113374324173,19801358324,473240222]
  | some i => match i.val with
    | 1 => ![440665755582,116849765929,19831379316,406539280]
    | 3 => ![440665755582,116849765929,19831379316,406539280]
    | 4 => ![440665755582,116849765929,19831379316,406539280]
    | 5 => ![1874324054569,113890715493,19801358324,456138529]
    | 7 => ![1890443996292,114027033570,19801358324,451623830]
    | 9 => ![1726910994781,113374324173,21725526764,497422904]
    | 10 => ![2051107186157,116232945096,20525335303,423500439]
    | 12 => ![1987386969363,115309453772,23145093226,429103491]
    | 13 => ![2458775776035,114116478149,19801358324,448662418]
    | 15 => ![1968840502678,115040665483,19801358324,448662418]
    | 16 => ![2274891902866,120009852714,22764378234,371291328]
    | 17 => ![2125075428299,117304959858,21265519573,398863129]
    | 18 => ![2449103148583,123458822223,26845267341,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116796421298,19821382498,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998932,97998932,97998932,70336738,137165290,133283254,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,116796421298,19821382498,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,202924354,98049289,97998933,97998933,97998933,70336739,137165290,133283254,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1838221,4043530,4045658,4045658,4045658,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,116796421298,19821382498,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,202924354,98049289,97998933,97998933,97998933,70336738,137165290,133283254,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1838221,4043530,4045658,4045658,4045658,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672093,191586108,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,80908897,137165290,133283254,161643121,179897305],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,1975166,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4936001,2836684,2921935,2377145,2116346]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,192372173,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,81159827,137165290,133283254,161691791,179897305],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,1965672,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4921077,2836684,2921935,2376335,2116346]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,184397763,114034434,220530643,220530643,220530643,220530643,114034434,114034434,114034434,114034434,78614206,137165291,135551675,161198045,179897305],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2061989,3443542,1693231,1693231,1693231,1693231,3443542,3443542,3443542,3443542,5089839,2836684,2872119,2384557,2116346]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619601,138619601,138619601,138619601,170456466,113088365,212422739,212422739,212422739,212422739,113088365,113088365,113088365,113088365,83660776,138043508,134136616,162176872,179897305],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2230374,3476438,1760000,1760000,1760000,1760000,3476438,3476438,3476438,3476438,4772331,2817398,2903194,2368256,2116346]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,197099425,121889339,230117994,230117994,202924354,230117994,121889339,121889339,121889339,121889339,82668879,138770710,137224939,161984485,179897305],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,1908576,3215898,1614278,1614278,1838221,1614278,3215898,3215898,3215898,3215898,4831325,2801428,2835374,2371460,2116346]⟩,
⟨46746,114064363082,7940304199,0,0,0,0,[128476358,128476358,128476358,128476358,128476358,128476358,128476358,128476358,128476358,128476358,207533203,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,90006714,137165290,133283254,163407722,179897305],[3031465,3031465,3031465,3031465,3031465,3031465,3031465,3031465,3031465,3031465,1800266,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4422152,2836684,2921935,2347759,2116346]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059793,133059793,133059793,196195050,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,82380181,137165290,133283254,161928489,179897305],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,1919499,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4848495,2836684,2921935,2372393,2116346]⟩,
⟨48940,119955086525,9250997402,0,0,0,0,[153743612,153743612,153743612,153743612,153743612,153743612,153743612,153743612,153743612,153743612,211119124,121139996,227546750,227546750,227546750,227546750,121139996,121139996,121139996,121139996,87144301,140759957,136776184,162852532,179897305],[2508698,2508698,2508698,2508698,2508698,2508698,2508698,2508698,2508698,2508698,1770736,3236879,1635452,1635452,1635452,1635452,3236879,3236879,3236879,3236879,4566729,2757744,2845229,2357004,2116346]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,203813581,115749699,217421731,217421731,217421731,217421731,115749699,115749699,115749699,115749699,84812197,138941385,135009082,162400200,179897305],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,1830898,3387805,1718833,1718833,1718833,1718833,3387805,3387805,3387805,3387805,4703849,2797680,2884035,2364537,2116346]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,219614242,135812850,250671240,255107921,250671240,202924354,135812850,135812850,135812850,135812850,89856145,145531577,141586389,163378518,179897305],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,1700778,2866384,1445019,1422285,1445019,1838221,2866384,2866384,2866384,2866384,4429757,2652957,2739595,2348245,2116346]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,170456466,110535381,202924354,207533203,207533203,207533203,110485303,110485303,110485303,110485303,79958338,137165290,133283254,161458751,179897305],[3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,2230374,3565206,1838221,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4996859,2836684,2921935,2380215,2116346]⟩]
private theorem success : checkAll pk2_21_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_1_0_0 lg mn ≤ 120527687721011348 := by decide +kernel
theorem cert : Cert pk2_21_1_0_0 ![5000000000000,1490000000000,0,0] 120527687721011348 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_1_0_0 120527687721011348 ≤ 122914648547469873 := by decide +kernel
end pk2_21_1_0_0_v

namespace pk2_21_20_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,803982236,0,68152277],
![0,0,0,0],
![0,0,0,0],
![2267599158509,39239637417,10823511529,502180815],
![9308396082,82318820308,874442,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8661580,0,0],
![0,0,0,0],
![0,0,0,0],
![1347447116847,379622579734,0,1388450291],
![4976962609066,0,80125926388,0],
![0,0,0,139069462],
![41626062180798,882553100080,43029896149,0],
![21283210560740,0,3844750589,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496927043128,117192194180,18867165990,476717862]
  | some i => match i.val with
    | 1 => ![440665661628,121107578497,18870467269,406539159]
    | 3 => ![415912303650,121107578497,18870467269,431080132]
    | 4 => ![415912303650,121107578497,18870467269,431080132]
    | 5 => ![1429990699131,106308830613,18840446803,499270035]
    | 7 => ![1449444259376,106308830613,18840446803,492715719]
    | 9 => ![1330449479379,106308830613,18840446803,539825035]
    | 10 => ![1564997115511,106308830613,18840446803,458309187]
    | 12 => ![1402062453857,106308830613,21487553688,509862424]
    | 13 => ![1851309405266,106308830613,18840446803,458309187]
    | 15 => ![1486145527966,106308830613,18840446803,480350381]
    | 16 => ![1652244519836,108138808163,19890762985,429039614]
    | 17 => ![1605330421926,107051226947,19325993825,441437156]
    | 18 => ![1737176404179,109937575131,22765147723,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,155837848,96372540,200339273,200339273,200339273,200339273,96372540,96372540,96372540,96372540,70722064,133179726,129410489,154422962,174072210],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,2473822,4114412,1869444,1869444,1869444,1869444,4114412,4114412,4114412,4114412,5677916,2924208,3006982,2497384,2186703]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626068,95626068,95626068,70336738,133179726,129410489,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626068,95626068,95626068,70336738,133179726,129410489,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,170456466,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,78533092,133179726,129410489,155937980,174072210],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,2230374,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5095450,2924208,3006982,2472154,2186703]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422,117845422,117845422,117845422,117845422,117845422,117845422,108768140,117845422,117845422,181255279,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,78835914,133179726,129410489,155996715,174072210],[3329125,3329125,3329125,3329125,3329125,3329125,3329125,3626654,3329125,3329125,2099944,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5074503,2924208,3006982,2471176,2186703]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,175452703,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,76983593,133179726,129410489,155637441,174072210],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,2170029,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5202637,2924208,3006982,2477159,2186703]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,110767627,127240336,127240336,186890028,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,80634660,133179726,129410489,156345597,174072210],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3557131,3066073,3066073,2031887,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4952312,2924208,3006982,2465366,2186703]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085,113993085,113993085,113993085,113993085,113993085,113993085,105212537,113993085,113993085,178944779,110662224,218219330,218219330,218219330,218219330,110662224,110662224,110662224,110662224,78098347,133179726,132531065,155853657,174072210],[3444980,3444980,3444980,3444980,3444980,3444980,3444980,3750284,3444980,3444980,2127851,3560796,1712265,1712265,1712265,1712265,3560796,3560796,3560796,3560796,5125524,2924208,2938453,2473559,2186703]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,110767627,127240336,127240336,200339273,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,85091513,133179726,129410489,157210043,174072210],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3557131,3066073,3066073,1869444,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4687236,2924208,3006982,2450970,2186703]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,110767627,120829392,120829392,183044962,106707911,200339273,200339273,170456466,200339273,106707911,106655440,106655440,106655440,79407223,133179726,129410489,156107525,174072210],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3557131,3245576,3245576,2078328,3698289,1869444,1869444,2230374,1869444,3698289,3700114,3700114,3700114,5034982,2924208,3006982,2469331,2186703]⟩,
⟨48940,108089382139,11719194637,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,191144490,110431857,207432812,207432812,207432812,207432812,110431857,110431857,110431857,110431857,81992786,134453809,130648512,156609018,174072210],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,1980500,3568806,1801093,1801093,1801093,1801093,3568806,3568806,3568806,3568806,4871536,2896229,2979794,2460979,2186703]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519584,117621765,130519585,130519585,170456466,108401227,203618521,203618521,203618521,202924354,108401227,108401227,108401227,108401227,81262503,133696604,129982811,156467373,174072210],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3335388,2982626,2982626,2230374,3639412,1832504,1832504,1832504,1838221,3639412,3639412,3639412,3639412,4914970,2912857,2994413,2463338,2186703]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,195286040,120767914,226847837,226847837,226847837,226847837,120767914,120767914,120767914,120767914,83314867,135706161,134036984,156865447,174072210],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,1930478,3247297,1641208,1641208,1641208,1641208,3247297,3247297,3247297,3247297,4792904,2868727,2905382,2456709,2186703]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977,121705977,121705977,121705977,121705977,121705977,121705977,112331328,121705977,121705977,183570708,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,79575054,133179726,129410489,156140077,174072210],[3221032,3221032,3221032,3221032,3221032,3221032,3221032,3502760,3221032,3221032,2071978,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5023373,2924208,3006982,2468789,2186703]⟩]
private theorem success : checkAll pk2_21_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_0_0 lg mn ≤ 114174966180363935 := by decide +kernel
theorem cert : Cert pk2_21_20_0_0 ![5000000000000,1490000000000,0,0] 114174966180363935 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_0_0 114174966180363935 ≤ 116659505449305879 := by decide +kernel
end pk2_21_20_0_0_v

namespace pk2_21_20_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,803982236,0,68152277],
![0,0,0,0],
![0,0,0,0],
![2267599158509,121382862794,8832127392,0],
![9308385036,175594931,1992258554,502180815],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8661580,0,0],
![0,0,0,0],
![0,0,0,0],
![1347447116847,193075134283,80125926388,355514003],
![4976962609066,186547445453,0,1032936289],
![0,0,0,139069462],
![39537648033386,882553100080,13899258164,0],
![20473475428150,2452219000,26705354074,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496927059112,117192194180,18867165990,476717862]
  | some i => match i.val with
    | 1 => ![440665677613,121107578497,18870467269,406539159]
    | 3 => ![415912314698,121107578497,18870467269,431080132]
    | 4 => ![415912314698,121107578497,18870467269,431080132]
    | 5 => ![1429990715115,106308830613,18840446828,499270035]
    | 7 => ![1449444275359,106308830613,18840446828,492715719]
    | 9 => ![1330449495362,106308830613,18840446828,539825035]
    | 10 => ![1564997131494,106308830613,18840446828,458309187]
    | 12 => ![1402062464903,106308830613,19962325402,509862424]
    | 13 => ![1564997131494,106308830613,18840446828,458309187]
    | 15 => ![1486145543950,106308830613,18840446828,480350381]
    | 16 => ![1652244535820,108138808163,19890763010,429039614]
    | 17 => ![1605330437909,107051226947,19325993850,441437156]
    | 18 => ![1737176415225,109937575131,22765131581,406593750]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,155837848,96372540,200339273,200339273,200339273,200339273,96372540,96372540,96372540,96372540,70722064,133179726,129410489,148117535,167105505],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,2473822,4114412,1869444,1869444,1869444,1869444,4114412,4114412,4114412,4114412,5677916,2924208,3006982,2602390,2286179]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626068,95626068,95626068,70336738,133179726,129410489,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626068,95626068,95626068,70336738,133179726,129410489,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2924208,3006982,2603635,2286179]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,180306660,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,78533092,133179726,129410489,149632553,167105505],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,2111402,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5095450,2924208,3006982,2577160,2286179]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422,117845422,117845422,117845422,117845422,117845422,117845422,108768140,117845422,117845422,181255279,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,78835914,133179726,129410489,149691288,167105505],[3329125,3329125,3329125,3329125,3329125,3329125,3329125,3626654,3329125,3329125,2099944,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5074503,2924208,3006982,2576182,2286179]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,175452703,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,76983593,133179726,129410489,149332014,167105505],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,2170029,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5202637,2924208,3006982,2582165,2286179]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,110767627,127240336,127240336,186890028,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,80634660,133179726,129410489,150040170,167105505],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3557131,3066073,3066073,2031887,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4952312,2924208,3006982,2570372,2286179]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085,113993085,113993085,113993085,113993085,113993085,113993085,105212537,113993085,113993085,178944779,110662224,207916124,207916124,207916124,207916124,110662224,110662224,110662224,110662224,78098347,133179726,130732864,149548230,167105505],[3444980,3444980,3444980,3444980,3444980,3444980,3444980,3750284,3444980,3444980,2127851,3560796,1797113,1797113,1797113,1797113,3560796,3560796,3560796,3560796,5125524,2924208,2977942,2578564,2286179]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,110767627,127240336,127240336,186890028,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,80634660,133179726,129410489,150040170,167105505],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3557131,3066073,3066073,2031887,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4952312,2924208,3006982,2570372,2286179]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,110767627,120829392,120829392,183044962,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,79407223,133179726,129410489,149802098,167105505],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3557131,3245576,3245576,2078328,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5034982,2924208,3006982,2574337,2286179]⟩,
⟨48940,108089382139,11719194637,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,191144490,110431857,207432812,207432812,207432812,207432812,110431857,110431857,110431857,110431857,81992786,134453809,130648512,150303591,167105505],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,1980500,3568806,1801093,1801093,1801093,1801093,3568806,3568806,3568806,3568806,4871536,2896229,2979794,2565985,2286179]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519584,117621765,130519585,130519585,188856808,108401227,203618521,202924354,203618521,203618521,108401227,108401227,108401227,108401227,81262503,133696604,129982811,150161946,167105505],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3335388,2982626,2982626,2008131,3639412,1832504,1838221,1832504,1832504,3639412,3639412,3639412,3639412,4914970,2912857,2994413,2568344,2286179]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,195286040,120767914,226847837,226847837,226847837,226847837,120767914,120767914,120767914,120767914,83314867,135706161,134036984,150560020,167105505],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,1930478,3247297,1641208,1641208,1641208,1641208,3247297,3247297,3247297,3247297,4792904,2868727,2905382,2561715,2286179]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977,121705977,121705977,121705977,121705977,121705977,121705977,112331328,121705977,121705977,183570708,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,79575054,133179726,129410489,149834650,167105505],[3221032,3221032,3221032,3221032,3221032,3221032,3221032,3502760,3221032,3221032,2071978,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5023373,2924208,3006982,2573795,2286179]⟩]
private theorem success : checkAll pk2_21_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_16_0 lg mn ≤ 112160943321854787 := by decide +kernel
theorem cert : Cert pk2_21_20_16_0 ![5000000000000,1490000000000,0,0] 112160943321854787 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_16_0 112160943321854787 ≤ 114666455097806169 := by decide +kernel
end pk2_21_20_16_0_v
end
end Band78A1.Early80
