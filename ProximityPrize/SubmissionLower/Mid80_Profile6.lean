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

section Prof_pk2_21_20_20_0
def pk2_21_20_20_0 : Profile := ⟨HS264, ML532, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_21_20_20_0_seedTab (i : ℕ) : Mass := ML533.getD i (fun _ => 0)
private theorem pk2_21_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_20_0.cutWeight 0) i k = pk2_21_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_20_0.cutWeight 0) pk2_21_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_20_0_seedLimit_eq : pk2_21_20_20_0.seedLimit = (780668957250847370381073585256768851719372446 / 740707353351340457981328666318919725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 0) pk2_21_20_20_0.history pk2_21_20_20_0_seedTab pk2_21_20_20_0_seedRun]; decide +kernel
private def pk2_21_20_20_0_pointTab (i : ℕ) : Mass := ML534.getD i (fun _ => 0)
private theorem pk2_21_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_20_0.cutWeight 2) i k = pk2_21_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_20_0.cutWeight 2) pk2_21_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_20_0_pointLimit_eq : pk2_21_20_20_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 2) (fun _ => pk2_21_20_20_0.initialMass) pk2_21_20_20_0_pointTab pk2_21_20_20_0_pointRun]; decide +kernel
theorem pk2_21_20_20_0_valid : pk2_21_20_20_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_20_0 W170 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_20_0

section Prof_pk2_21_21_17_0
def pk2_21_21_17_0 : Profile := ⟨HS265, ML535, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_21_21_17_0_seedTab (i : ℕ) : Mass := ML512.getD i (fun _ => 0)
private theorem pk2_21_21_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 0) i k = pk2_21_21_17_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_seedLimit_eq : pk2_21_21_17_0.seedLimit = (241072449616883267540271121555966396479134964709 / 211346485984295291187718147643159339325 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0.history pk2_21_21_17_0_seedTab pk2_21_21_17_0_seedRun]; decide +kernel
private def pk2_21_21_17_0_pointTab (i : ℕ) : Mass := ML513.getD i (fun _ => 0)
private theorem pk2_21_21_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 2) i k = pk2_21_21_17_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 2) pk2_21_21_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_pointLimit_eq : pk2_21_21_17_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 2) (fun _ => pk2_21_21_17_0.initialMass) pk2_21_21_17_0_pointTab pk2_21_21_17_0_pointRun]; decide +kernel
theorem pk2_21_21_17_0_valid : pk2_21_21_17_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_17_0 W171 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_17_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_17_0

section Prof_pk2_21_21_21_0
def pk2_21_21_21_0 : Profile := ⟨HS266, ML536, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_21_21_21_0_seedTab (i : ℕ) : Mass := ML533.getD i (fun _ => 0)
private theorem pk2_21_21_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 0) i k = pk2_21_21_21_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_seedLimit_eq : pk2_21_21_21_0.seedLimit = (774279657100450495265592291135507164031027046 / 740707353351340457981328666318919725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0.history pk2_21_21_21_0_seedTab pk2_21_21_21_0_seedRun]; decide +kernel
private def pk2_21_21_21_0_pointTab (i : ℕ) : Mass := ML534.getD i (fun _ => 0)
private theorem pk2_21_21_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 2) i k = pk2_21_21_21_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 2) pk2_21_21_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_pointLimit_eq : pk2_21_21_21_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 2) (fun _ => pk2_21_21_21_0.initialMass) pk2_21_21_21_0_pointTab pk2_21_21_21_0_pointRun]; decide +kernel
theorem pk2_21_21_21_0_valid : pk2_21_21_21_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_21_0 W170 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_21_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_21_0

section Prof_pk2_21_21_4_0
def pk2_21_21_4_0 : Profile := ⟨HS267, ML537, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_21_21_4_0_seedTab (i : ℕ) : Mass := ML515.getD i (fun _ => 0)
private theorem pk2_21_21_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 0) i k = pk2_21_21_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_seedLimit_eq : pk2_21_21_4_0.seedLimit = (5434202191601693680255700386005632707477046272 / 5184951473459383205869300664232438075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0.history pk2_21_21_4_0_seedTab pk2_21_21_4_0_seedRun]; decide +kernel
private def pk2_21_21_4_0_pointTab (i : ℕ) : Mass := ML516.getD i (fun _ => 0)
private theorem pk2_21_21_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 2) i k = pk2_21_21_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 2) pk2_21_21_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_pointLimit_eq : pk2_21_21_4_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 2) (fun _ => pk2_21_21_4_0.initialMass) pk2_21_21_4_0_pointTab pk2_21_21_4_0_pointRun]; decide +kernel
theorem pk2_21_21_4_0_valid : pk2_21_21_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_4_0 W164 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_4_0

section Prof_pk2_21_5_0_0
def pk2_21_5_0_0 : Profile := ⟨HS268, ML538, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_21_5_0_0_seedTab (i : ℕ) : Mass := ML518.getD i (fun _ => 0)
private theorem pk2_21_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 0) i k = pk2_21_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_seedLimit_eq : pk2_21_5_0_0.seedLimit = (34698145427204892742350282369154026242980778137 / 30192355140613613026816878234737048475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0.history pk2_21_5_0_0_seedTab pk2_21_5_0_0_seedRun]; decide +kernel
private def pk2_21_5_0_0_pointTab (i : ℕ) : Mass := ML519.getD i (fun _ => 0)
private theorem pk2_21_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 2) i k = pk2_21_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 2) pk2_21_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_pointLimit_eq : pk2_21_5_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 2) (fun _ => pk2_21_5_0_0.initialMass) pk2_21_5_0_0_pointTab pk2_21_5_0_0_pointRun]; decide +kernel
theorem pk2_21_5_0_0_valid : pk2_21_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_5_0_0 W172 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_5_0_0

section Prof_pk2_21_5_4_0
def pk2_21_5_4_0 : Profile := ⟨HS269, ML539, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_21_5_4_0_seedTab (i : ℕ) : Mass := ML521.getD i (fun _ => 0)
private theorem pk2_21_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 0) i k = pk2_21_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_seedLimit_eq : pk2_21_5_4_0.seedLimit = (5464474303722708732563594273007067370626009072 / 5184951473459383205869300664232438075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0.history pk2_21_5_4_0_seedTab pk2_21_5_4_0_seedRun]; decide +kernel
private def pk2_21_5_4_0_pointTab (i : ℕ) : Mass := ML522.getD i (fun _ => 0)
private theorem pk2_21_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 2) i k = pk2_21_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 2) pk2_21_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_pointLimit_eq : pk2_21_5_4_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 2) (fun _ => pk2_21_5_4_0.initialMass) pk2_21_5_4_0_pointTab pk2_21_5_4_0_pointRun]; decide +kernel
theorem pk2_21_5_4_0_valid : pk2_21_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_5_4_0 W166 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_5_4_0

section Prof_pk2_24_16_0_0
def pk2_24_16_0_0 : Profile := ⟨HS270, ML540, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_24_16_0_0_seedTab (i : ℕ) : Mass := ML541.getD i (fun _ => 0)
private theorem pk2_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 0) i k = pk2_24_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_seedLimit_eq : pk2_24_16_0_0.seedLimit = (1185539417324291160397697791643564663149502820612173 / 904446065767469188118830020514399163329215 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0.history pk2_24_16_0_0_seedTab pk2_24_16_0_0_seedRun]; decide +kernel
private def pk2_24_16_0_0_pointTab (i : ℕ) : Mass := ML542.getD i (fun _ => 0)
private theorem pk2_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 2) i k = pk2_24_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 2) pk2_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_pointLimit_eq : pk2_24_16_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 2) (fun _ => pk2_24_16_0_0.initialMass) pk2_24_16_0_0_pointTab pk2_24_16_0_0_pointRun]; decide +kernel
theorem pk2_24_16_0_0_valid : pk2_24_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_16_0_0 W173 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_16_0_0

section Prof_pk2_24_24_8_0
def pk2_24_24_8_0 : Profile := ⟨HS271, ML543, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_24_24_8_0_seedTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_24_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 0) i k = pk2_24_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_seedLimit_eq : pk2_24_24_8_0.seedLimit = (2247379270093902408512991445001887640482811070367 / 1782525803954307839807190114189784509135 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0.history pk2_24_24_8_0_seedTab pk2_24_24_8_0_seedRun]; decide +kernel
private def pk2_24_24_8_0_pointTab (i : ℕ) : Mass := ML545.getD i (fun _ => 0)
private theorem pk2_24_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 2) i k = pk2_24_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 2) pk2_24_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_pointLimit_eq : pk2_24_24_8_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 2) (fun _ => pk2_24_24_8_0.initialMass) pk2_24_24_8_0_pointTab pk2_24_24_8_0_pointRun]; decide +kernel
theorem pk2_24_24_8_0_valid : pk2_24_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_24_8_0 W174 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_24_8_0

section Prof_pk2_24_8_0_0
def pk2_24_8_0_0 : Profile := ⟨HS272, ML546, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_24_8_0_0_seedTab (i : ℕ) : Mass := ML547.getD i (fun _ => 0)
private theorem pk2_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 0) i k = pk2_24_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_seedLimit_eq : pk2_24_8_0_0.seedLimit = (992759995622870157991467595021796547500513027749 / 769044565703914492530721539155459733045 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0.history pk2_24_8_0_0_seedTab pk2_24_8_0_0_seedRun]; decide +kernel
private def pk2_24_8_0_0_pointTab (i : ℕ) : Mass := ML548.getD i (fun _ => 0)
private theorem pk2_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 2) i k = pk2_24_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 2) pk2_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_pointLimit_eq : pk2_24_8_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 2) (fun _ => pk2_24_8_0_0.initialMass) pk2_24_8_0_0_pointTab pk2_24_8_0_0_pointRun]; decide +kernel
theorem pk2_24_8_0_0_valid : pk2_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_8_0_0 W175 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_8_0_0

section Prof_pk2_24_8_8_0
def pk2_24_8_8_0 : Profile := ⟨HS273, ML549, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_24_8_8_0_seedTab (i : ℕ) : Mass := ML550.getD i (fun _ => 0)
private theorem pk2_24_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 0) i k = pk2_24_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_seedLimit_eq : pk2_24_8_8_0.seedLimit = (2253912315463589023374136062281199707629739639437 / 1782525803954307839807190114189784509135 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0.history pk2_24_8_8_0_seedTab pk2_24_8_8_0_seedRun]; decide +kernel
private def pk2_24_8_8_0_pointTab (i : ℕ) : Mass := ML551.getD i (fun _ => 0)
private theorem pk2_24_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 2) i k = pk2_24_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 2) pk2_24_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_pointLimit_eq : pk2_24_8_8_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 2) (fun _ => pk2_24_8_8_0.initialMass) pk2_24_8_8_0_pointTab pk2_24_8_8_0_pointRun]; decide +kernel
theorem pk2_24_8_8_0_valid : pk2_24_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_8_8_0 W176 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_8_8_0

section Prof_pk2_25_16_16_0
def pk2_25_16_16_0 : Profile := ⟨HS274, ML552, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_25_16_16_0_seedTab (i : ℕ) : Mass := ML553.getD i (fun _ => 0)
private theorem pk2_25_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 0) i k = pk2_25_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_seedLimit_eq : pk2_25_16_16_0.seedLimit = (1171779758229710373194496155855927810565953891758958 / 904446065767469188118830020514399163329215 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0.history pk2_25_16_16_0_seedTab pk2_25_16_16_0_seedRun]; decide +kernel
private def pk2_25_16_16_0_pointTab (i : ℕ) : Mass := ML554.getD i (fun _ => 0)
private theorem pk2_25_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 2) i k = pk2_25_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 2) pk2_25_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_pointLimit_eq : pk2_25_16_16_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 2) (fun _ => pk2_25_16_16_0.initialMass) pk2_25_16_16_0_pointTab pk2_25_16_16_0_pointRun]; decide +kernel
theorem pk2_25_16_16_0_valid : pk2_25_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_16_16_0 W177 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_16_16_0

section Prof_pk2_25_24_0_0
def pk2_25_24_0_0 : Profile := ⟨HS275, ML555, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_25_24_0_0_seedTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem pk2_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 0) i k = pk2_25_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_seedLimit_eq : pk2_25_24_0_0.seedLimit = (981008944259242911496101802067106371524248574339 / 769044565703914492530721539155459733045 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0.history pk2_25_24_0_0_seedTab pk2_25_24_0_0_seedRun]; decide +kernel
private def pk2_25_24_0_0_pointTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 2) i k = pk2_25_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 2) pk2_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_pointLimit_eq : pk2_25_24_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 2) (fun _ => pk2_25_24_0_0.initialMass) pk2_25_24_0_0_pointTab pk2_25_24_0_0_pointRun]; decide +kernel
theorem pk2_25_24_0_0_valid : pk2_25_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_0_0 W178 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_0_0

section Prof_pk2_25_24_24_0
def pk2_25_24_24_0 : Profile := ⟨HS276, ML558, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_25_24_24_0_seedTab (i : ℕ) : Mass := ML559.getD i (fun _ => 0)
private theorem pk2_25_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 0) i k = pk2_25_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_seedLimit_eq : pk2_25_24_24_0.seedLimit = (317096446793367023349963294319226541305809869811 / 254646543422043977115312873455683501305 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0.history pk2_25_24_24_0_seedTab pk2_25_24_24_0_seedRun]; decide +kernel
private def pk2_25_24_24_0_pointTab (i : ℕ) : Mass := ML560.getD i (fun _ => 0)
private theorem pk2_25_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 2) i k = pk2_25_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 2) pk2_25_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_pointLimit_eq : pk2_25_24_24_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 2) (fun _ => pk2_25_24_24_0.initialMass) pk2_25_24_24_0_pointTab pk2_25_24_24_0_pointRun]; decide +kernel
theorem pk2_25_24_24_0_valid : pk2_25_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_24_0 W179 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_24_0

section Prof_pk2_25_24_8_0
def pk2_25_24_8_0 : Profile := ⟨HS277, ML561, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_25_24_8_0_seedTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_25_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 0) i k = pk2_25_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_seedLimit_eq : pk2_25_24_8_0.seedLimit = (2226675204360560259684705494910531466372655899207 / 1782525803954307839807190114189784509135 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0.history pk2_25_24_8_0_seedTab pk2_25_24_8_0_seedRun]; decide +kernel
private def pk2_25_24_8_0_pointTab (i : ℕ) : Mass := ML545.getD i (fun _ => 0)
private theorem pk2_25_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 2) i k = pk2_25_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 2) pk2_25_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_pointLimit_eq : pk2_25_24_8_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 2) (fun _ => pk2_25_24_8_0.initialMass) pk2_25_24_8_0_pointTab pk2_25_24_8_0_pointRun]; decide +kernel
theorem pk2_25_24_8_0_valid : pk2_25_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_8_0 W174 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_8_0

section Prof_pk2_25_25_24_0
def pk2_25_25_24_0 : Profile := ⟨HS278, ML562, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_25_25_24_0_seedTab (i : ℕ) : Mass := ML559.getD i (fun _ => 0)
private theorem pk2_25_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 0) i k = pk2_25_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_seedLimit_eq : pk2_25_25_24_0.seedLimit = (314899879970014903637829323930318728941829012891 / 254646543422043977115312873455683501305 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0.history pk2_25_25_24_0_seedTab pk2_25_25_24_0_seedRun]; decide +kernel
private def pk2_25_25_24_0_pointTab (i : ℕ) : Mass := ML560.getD i (fun _ => 0)
private theorem pk2_25_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 2) i k = pk2_25_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 2) pk2_25_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_pointLimit_eq : pk2_25_25_24_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 2) (fun _ => pk2_25_25_24_0.initialMass) pk2_25_25_24_0_pointTab pk2_25_25_24_0_pointRun]; decide +kernel
theorem pk2_25_25_24_0_valid : pk2_25_25_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_25_24_0 W179 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_25_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_25_24_0

section Prof_pk2_25_25_8_0
def pk2_25_25_8_0 : Profile := ⟨HS279, ML563, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_25_25_8_0_seedTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_25_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 0) i k = pk2_25_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_seedLimit_eq : pk2_25_25_8_0.seedLimit = (2211299236597095421699767702188176779824789900767 / 1782525803954307839807190114189784509135 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0.history pk2_25_25_8_0_seedTab pk2_25_25_8_0_seedRun]; decide +kernel
private def pk2_25_25_8_0_pointTab (i : ℕ) : Mass := ML545.getD i (fun _ => 0)
private theorem pk2_25_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 2) i k = pk2_25_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 2) pk2_25_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_pointLimit_eq : pk2_25_25_8_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 2) (fun _ => pk2_25_25_8_0.initialMass) pk2_25_25_8_0_pointTab pk2_25_25_8_0_pointRun]; decide +kernel
theorem pk2_25_25_8_0_valid : pk2_25_25_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_25_8_0 W174 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_25_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_25_8_0

section Prof_pk2_28_0_0_0
def pk2_28_0_0_0 : Profile := ⟨HS280, ML564, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_28_0_0_0_seedTab (i : ℕ) : Mass := ML565.getD i (fun _ => 0)
private theorem pk2_28_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 0) i k = pk2_28_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_seedLimit_eq : pk2_28_0_0_0.seedLimit = (8675256160641738162972489064454990119988185137953 / 7141602873798295014810189561717612018600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0.history pk2_28_0_0_0_seedTab pk2_28_0_0_0_seedRun]; decide +kernel
private def pk2_28_0_0_0_pointTab (i : ℕ) : Mass := ML566.getD i (fun _ => 0)
private theorem pk2_28_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 2) i k = pk2_28_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 2) pk2_28_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_pointLimit_eq : pk2_28_0_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 2) (fun _ => pk2_28_0_0_0.initialMass) pk2_28_0_0_0_pointTab pk2_28_0_0_0_pointRun]; decide +kernel
theorem pk2_28_0_0_0_valid : pk2_28_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_0_0_0 W180 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_0_0_0

section Prof_pk2_28_12_0_0
def pk2_28_12_0_0 : Profile := ⟨HS281, ML567, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_28_12_0_0_seedTab (i : ℕ) : Mass := ML568.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 0) i k = pk2_28_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_seedLimit_eq : pk2_28_12_0_0.seedLimit = (246974254930609373731444020637759433518584846473 / 221427250397266227969395612891763193275 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0.history pk2_28_12_0_0_seedTab pk2_28_12_0_0_seedRun]; decide +kernel
private def pk2_28_12_0_0_pointTab (i : ℕ) : Mass := ML569.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 2) i k = pk2_28_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 2) pk2_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_pointLimit_eq : pk2_28_12_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 2) (fun _ => pk2_28_12_0_0.initialMass) pk2_28_12_0_0_pointTab pk2_28_12_0_0_pointRun]; decide +kernel
theorem pk2_28_12_0_0_valid : pk2_28_12_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_12_0_0 W181 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_12_0_0

section Prof_pk2_28_12_12_0
def pk2_28_12_12_0 : Profile := ⟨HS282, ML570, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_28_12_12_0_seedTab (i : ℕ) : Mass := ML571.getD i (fun _ => 0)
private theorem pk2_28_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 0) i k = pk2_28_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_seedLimit_eq : pk2_28_12_12_0.seedLimit = (712808590308419598120997480427493795703636391771 / 713904308153292347431943287358672070975 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0.history pk2_28_12_12_0_seedTab pk2_28_12_12_0_seedRun]; decide +kernel
private def pk2_28_12_12_0_pointTab (i : ℕ) : Mass := ML572.getD i (fun _ => 0)
private theorem pk2_28_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 2) i k = pk2_28_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 2) pk2_28_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_pointLimit_eq : pk2_28_12_12_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 2) (fun _ => pk2_28_12_12_0.initialMass) pk2_28_12_12_0_pointTab pk2_28_12_12_0_pointRun]; decide +kernel
theorem pk2_28_12_12_0_valid : pk2_28_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_12_12_0 W182 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_12_12_0

section Prof_pk2_28_16_0_0
def pk2_28_16_0_0 : Profile := ⟨HS283, ML573, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_28_16_0_0_seedTab (i : ℕ) : Mass := ML574.getD i (fun _ => 0)
private theorem pk2_28_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 0) i k = pk2_28_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_seedLimit_eq : pk2_28_16_0_0.seedLimit = (8649081832346850525568316196873125899962064412753 / 7141602873798295014810189561717612018600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0.history pk2_28_16_0_0_seedTab pk2_28_16_0_0_seedRun]; decide +kernel
private def pk2_28_16_0_0_pointTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_28_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 2) i k = pk2_28_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 2) pk2_28_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_pointLimit_eq : pk2_28_16_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 2) (fun _ => pk2_28_16_0_0.initialMass) pk2_28_16_0_0_pointTab pk2_28_16_0_0_pointRun]; decide +kernel
theorem pk2_28_16_0_0_valid : pk2_28_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_16_0_0 W183 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_16_0_0

section Prof_pk2_28_20_20_0
def pk2_28_20_20_0 : Profile := ⟨HS284, ML576, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_28_20_20_0_seedTab (i : ℕ) : Mass := ML577.getD i (fun _ => 0)
private theorem pk2_28_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 0) i k = pk2_28_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_seedLimit_eq : pk2_28_20_20_0.seedLimit = (1045795850285824934323064585992857988496705812024 / 1003412829136623398846190181976207714775 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0.history pk2_28_20_20_0_seedTab pk2_28_20_20_0_seedRun]; decide +kernel
private def pk2_28_20_20_0_pointTab (i : ℕ) : Mass := ML578.getD i (fun _ => 0)
private theorem pk2_28_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 2) i k = pk2_28_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 2) pk2_28_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_pointLimit_eq : pk2_28_20_20_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 2) (fun _ => pk2_28_20_20_0.initialMass) pk2_28_20_20_0_pointTab pk2_28_20_20_0_pointRun]; decide +kernel
theorem pk2_28_20_20_0_valid : pk2_28_20_20_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_20_20_0 W184 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_20_20_0

section Prof_pk2_28_20_4_0
def pk2_28_20_4_0 : Profile := ⟨HS285, ML579, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_28_20_4_0_seedTab (i : ℕ) : Mass := ML580.getD i (fun _ => 0)
private theorem pk2_28_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 0) i k = pk2_28_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_seedLimit_eq : pk2_28_20_4_0.seedLimit = (1049406469821652050545744015297923965820516405399 / 1003412829136623398846190181976207714775 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0.history pk2_28_20_4_0_seedTab pk2_28_20_4_0_seedRun]; decide +kernel
private def pk2_28_20_4_0_pointTab (i : ℕ) : Mass := ML581.getD i (fun _ => 0)
private theorem pk2_28_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 2) i k = pk2_28_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 2) pk2_28_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_pointLimit_eq : pk2_28_20_4_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 2) (fun _ => pk2_28_20_4_0.initialMass) pk2_28_20_4_0_pointTab pk2_28_20_4_0_pointRun]; decide +kernel
theorem pk2_28_20_4_0_valid : pk2_28_20_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_20_4_0 W185 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_20_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_20_4_0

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

section Prof_pk2_28_24_0_0
def pk2_28_24_0_0 : Profile := ⟨HS286, ML582, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_28_24_0_0_seedTab (i : ℕ) : Mass := ML583.getD i (fun _ => 0)
private theorem pk2_28_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_0_0.cutWeight 0) i k = pk2_28_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_0_0.cutWeight 0) pk2_28_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_0_0_seedLimit_eq : pk2_28_24_0_0.seedLimit = (7211219715509685785703334593820152204901453339 / 6072458146909636813199829890931871800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 0) pk2_28_24_0_0.history pk2_28_24_0_0_seedTab pk2_28_24_0_0_seedRun]; decide +kernel
private def pk2_28_24_0_0_pointTab (i : ℕ) : Mass := ML584.getD i (fun _ => 0)
private theorem pk2_28_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_0_0.cutWeight 2) i k = pk2_28_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_0_0.cutWeight 2) pk2_28_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_0_0_pointLimit_eq : pk2_28_24_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 2) (fun _ => pk2_28_24_0_0.initialMass) pk2_28_24_0_0_pointTab pk2_28_24_0_0_pointRun]; decide +kernel
theorem pk2_28_24_0_0_valid : pk2_28_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_0_0 W186 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_0_0

section Prof_pk2_28_24_24_0
def pk2_28_24_24_0 : Profile := ⟨HS287, ML585, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_28_24_24_0_seedTab (i : ℕ) : Mass := ML586.getD i (fun _ => 0)
private theorem pk2_28_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 0) i k = pk2_28_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_seedLimit_eq : pk2_28_24_24_0.seedLimit = (5874338364365870214652525337898564036770876398537 / 5081080200171869395464555935136793559400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0.history pk2_28_24_24_0_seedTab pk2_28_24_24_0_seedRun]; decide +kernel
private def pk2_28_24_24_0_pointTab (i : ℕ) : Mass := ML587.getD i (fun _ => 0)
private theorem pk2_28_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 2) i k = pk2_28_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 2) pk2_28_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_pointLimit_eq : pk2_28_24_24_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 2) (fun _ => pk2_28_24_24_0.initialMass) pk2_28_24_24_0_pointTab pk2_28_24_24_0_pointRun]; decide +kernel
theorem pk2_28_24_24_0_valid : pk2_28_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_24_0 W187 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_24_0

section Prof_pk2_28_24_8_0
def pk2_28_24_8_0 : Profile := ⟨HS288, ML588, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_28_24_8_0_seedTab (i : ℕ) : Mass := ML589.getD i (fun _ => 0)
private theorem pk2_28_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 0) i k = pk2_28_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_seedLimit_eq : pk2_28_24_8_0.seedLimit = (5894292045588762910809903303697069570191409151737 / 5081080200171869395464555935136793559400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0.history pk2_28_24_8_0_seedTab pk2_28_24_8_0_seedRun]; decide +kernel
private def pk2_28_24_8_0_pointTab (i : ℕ) : Mass := ML590.getD i (fun _ => 0)
private theorem pk2_28_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 2) i k = pk2_28_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 2) pk2_28_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_pointLimit_eq : pk2_28_24_8_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 2) (fun _ => pk2_28_24_8_0.initialMass) pk2_28_24_8_0_pointTab pk2_28_24_8_0_pointRun]; decide +kernel
theorem pk2_28_24_8_0_valid : pk2_28_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_8_0 W188 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_8_0

section Prof_pk2_28_28_12_0
def pk2_28_28_12_0 : Profile := ⟨HS289, ML591, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_28_28_12_0_seedTab (i : ℕ) : Mass := ML592.getD i (fun _ => 0)
private theorem pk2_28_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 0) i k = pk2_28_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_seedLimit_eq : pk2_28_28_12_0.seedLimit = (710192095655476135815454027990278038185652871821 / 713904308153292347431943287358672070975 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0.history pk2_28_28_12_0_seedTab pk2_28_28_12_0_seedRun]; decide +kernel
private def pk2_28_28_12_0_pointTab (i : ℕ) : Mass := ML593.getD i (fun _ => 0)
private theorem pk2_28_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 2) i k = pk2_28_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 2) pk2_28_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_pointLimit_eq : pk2_28_28_12_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 2) (fun _ => pk2_28_28_12_0.initialMass) pk2_28_28_12_0_pointTab pk2_28_28_12_0_pointRun]; decide +kernel
theorem pk2_28_28_12_0_valid : pk2_28_28_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_12_0 W189 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_12_0

section Prof_pk2_28_28_24_0
def pk2_28_28_24_0 : Profile := ⟨HS290, ML594, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_28_28_24_0_seedTab (i : ℕ) : Mass := ML595.getD i (fun _ => 0)
private theorem pk2_28_28_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 0) i k = pk2_28_28_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_seedLimit_eq : pk2_28_28_24_0.seedLimit = (200155288345273167711466130881526094227427178728809 / 185277459399966844168808297838187136766825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0.history pk2_28_28_24_0_seedTab pk2_28_28_24_0_seedRun]; decide +kernel
private def pk2_28_28_24_0_pointTab (i : ℕ) : Mass := ML596.getD i (fun _ => 0)
private theorem pk2_28_28_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 2) i k = pk2_28_28_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 2) pk2_28_28_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_pointLimit_eq : pk2_28_28_24_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 2) (fun _ => pk2_28_28_24_0.initialMass) pk2_28_28_24_0_pointTab pk2_28_28_24_0_pointRun]; decide +kernel
theorem pk2_28_28_24_0_valid : pk2_28_28_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_24_0 W190 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_24_0

section Prof_pk2_28_28_28_0
def pk2_28_28_28_0 : Profile := ⟨HS291, ML597, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_28_28_28_0_seedTab (i : ℕ) : Mass := ML598.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 0) i k = pk2_28_28_28_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_seedLimit_eq : pk2_28_28_28_0.seedLimit = (707388554198276009813183038431798537709559405771 / 713904308153292347431943287358672070975 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0.history pk2_28_28_28_0_seedTab pk2_28_28_28_0_seedRun]; decide +kernel
private def pk2_28_28_28_0_pointTab (i : ℕ) : Mass := ML599.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 2) i k = pk2_28_28_28_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 2) pk2_28_28_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_pointLimit_eq : pk2_28_28_28_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 2) (fun _ => pk2_28_28_28_0.initialMass) pk2_28_28_28_0_pointTab pk2_28_28_28_0_pointRun]; decide +kernel
theorem pk2_28_28_28_0_valid : pk2_28_28_28_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_28_0 W191 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_28_0

section Prof_pk2_28_8_0_0
def pk2_28_8_0_0 : Profile := ⟨HS292, ML600, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_28_8_0_0_seedTab (i : ℕ) : Mass := ML601.getD i (fun _ => 0)
private theorem pk2_28_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 0) i k = pk2_28_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_seedLimit_eq : pk2_28_8_0_0.seedLimit = (7233475575419975579616210608317546643632540939 / 6072458146909636813199829890931871800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0.history pk2_28_8_0_0_seedTab pk2_28_8_0_0_seedRun]; decide +kernel
private def pk2_28_8_0_0_pointTab (i : ℕ) : Mass := ML602.getD i (fun _ => 0)
private theorem pk2_28_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 2) i k = pk2_28_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 2) pk2_28_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_pointLimit_eq : pk2_28_8_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 2) (fun _ => pk2_28_8_0_0.initialMass) pk2_28_8_0_0_pointTab pk2_28_8_0_0_pointRun]; decide +kernel
theorem pk2_28_8_0_0_valid : pk2_28_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_8_0_0 W192 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_8_0_0

section Prof_pk2_28_8_8_0
def pk2_28_8_8_0 : Profile := ⟨HS293, ML603, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_28_8_8_0_seedTab (i : ℕ) : Mass := ML604.getD i (fun _ => 0)
private theorem pk2_28_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 0) i k = pk2_28_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_seedLimit_eq : pk2_28_8_8_0.seedLimit = (5912914456215919289245012080100673160063241822537 / 5081080200171869395464555935136793559400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0.history pk2_28_8_8_0_seedTab pk2_28_8_8_0_seedRun]; decide +kernel
private def pk2_28_8_8_0_pointTab (i : ℕ) : Mass := ML605.getD i (fun _ => 0)
private theorem pk2_28_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 2) i k = pk2_28_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 2) pk2_28_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_pointLimit_eq : pk2_28_8_8_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 2) (fun _ => pk2_28_8_8_0.initialMass) pk2_28_8_8_0_pointTab pk2_28_8_8_0_pointRun]; decide +kernel
theorem pk2_28_8_8_0_valid : pk2_28_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_8_8_0 W193 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_8_8_0

section Prof_pk2_29_0_0_0
def pk2_29_0_0_0 : Profile := ⟨HS294, ML606, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_0_0_0_seedTab (i : ℕ) : Mass := ML565.getD i (fun _ => 0)
private theorem pk2_29_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 0) i k = pk2_29_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_seedLimit_eq : pk2_29_0_0_0.seedLimit = (8592306328996924985602748475732607068910353840353 / 7141602873798295014810189561717612018600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0.history pk2_29_0_0_0_seedTab pk2_29_0_0_0_seedRun]; decide +kernel
private def pk2_29_0_0_0_pointTab (i : ℕ) : Mass := ML566.getD i (fun _ => 0)
private theorem pk2_29_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 2) i k = pk2_29_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 2) pk2_29_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_pointLimit_eq : pk2_29_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 2) (fun _ => pk2_29_0_0_0.initialMass) pk2_29_0_0_0_pointTab pk2_29_0_0_0_pointRun]; decide +kernel
theorem pk2_29_0_0_0_valid : pk2_29_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_0_0_0 W194 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_0_0_0

section Prof_pk2_29_12_0_0
def pk2_29_12_0_0 : Profile := ⟨HS295, ML607, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_12_0_0_seedTab (i : ℕ) : Mass := ML568.getD i (fun _ => 0)
private theorem pk2_29_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 0) i k = pk2_29_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_seedLimit_eq : pk2_29_12_0_0.seedLimit = (244402373874409120137319843083691797760484629073 / 221427250397266227969395612891763193275 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0.history pk2_29_12_0_0_seedTab pk2_29_12_0_0_seedRun]; decide +kernel
private def pk2_29_12_0_0_pointTab (i : ℕ) : Mass := ML569.getD i (fun _ => 0)
private theorem pk2_29_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 2) i k = pk2_29_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 2) pk2_29_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_pointLimit_eq : pk2_29_12_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 2) (fun _ => pk2_29_12_0_0.initialMass) pk2_29_12_0_0_pointTab pk2_29_12_0_0_pointRun]; decide +kernel
theorem pk2_29_12_0_0_valid : pk2_29_12_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_0_0 W181 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_0_0

section Prof_pk2_29_12_4_0
def pk2_29_12_4_0 : Profile := ⟨HS296, ML608, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_12_4_0_seedTab (i : ℕ) : Mass := ML609.getD i (fun _ => 0)
private theorem pk2_29_12_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 0) i k = pk2_29_12_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_seedLimit_eq : pk2_29_12_4_0.seedLimit = (865423393107303905433558646375448849794192187 / 853195356375738726101448233029643325 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0.history pk2_29_12_4_0_seedTab pk2_29_12_4_0_seedRun]; decide +kernel
private def pk2_29_12_4_0_pointTab (i : ℕ) : Mass := ML610.getD i (fun _ => 0)
private theorem pk2_29_12_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 2) i k = pk2_29_12_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 2) pk2_29_12_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_pointLimit_eq : pk2_29_12_4_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 2) (fun _ => pk2_29_12_4_0.initialMass) pk2_29_12_4_0_pointTab pk2_29_12_4_0_pointRun]; decide +kernel
theorem pk2_29_12_4_0_valid : pk2_29_12_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_4_0 W195 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_4_0

section Prof_pk2_29_12_8_0
def pk2_29_12_8_0 : Profile := ⟨HS297, ML611, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_12_8_0_seedTab (i : ℕ) : Mass := ML612.getD i (fun _ => 0)
private theorem pk2_29_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 0) i k = pk2_29_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_seedLimit_eq : pk2_29_12_8_0.seedLimit = (199409933523069760172637506266277046223797056186609 / 185277459399966844168808297838187136766825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0.history pk2_29_12_8_0_seedTab pk2_29_12_8_0_seedRun]; decide +kernel
private def pk2_29_12_8_0_pointTab (i : ℕ) : Mass := ML613.getD i (fun _ => 0)
private theorem pk2_29_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 2) i k = pk2_29_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 2) pk2_29_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_pointLimit_eq : pk2_29_12_8_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 2) (fun _ => pk2_29_12_8_0.initialMass) pk2_29_12_8_0_pointTab pk2_29_12_8_0_pointRun]; decide +kernel
theorem pk2_29_12_8_0_valid : pk2_29_12_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_8_0 W196 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_8_0

section Prof_pk2_29_13_12_0
def pk2_29_13_12_0 : Profile := ⟨HS298, ML614, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_13_12_0_seedTab (i : ℕ) : Mass := ML571.getD i (fun _ => 0)
private theorem pk2_29_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 0) i k = pk2_29_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_seedLimit_eq : pk2_29_13_12_0.seedLimit = (698358481763261133848321413625798408661914255771 / 713904308153292347431943287358672070975 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0.history pk2_29_13_12_0_seedTab pk2_29_13_12_0_seedRun]; decide +kernel
private def pk2_29_13_12_0_pointTab (i : ℕ) : Mass := ML572.getD i (fun _ => 0)
private theorem pk2_29_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 2) i k = pk2_29_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 2) pk2_29_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_pointLimit_eq : pk2_29_13_12_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 2) (fun _ => pk2_29_13_12_0.initialMass) pk2_29_13_12_0_pointTab pk2_29_13_12_0_pointRun]; decide +kernel
theorem pk2_29_13_12_0_valid : pk2_29_13_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_12_0 W182 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_12_0

section Prof_pk2_29_13_13_0
def pk2_29_13_13_0 : Profile := ⟨HS299, ML614, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_13_13_0_seedTab (i : ℕ) : Mass := ML571.getD i (fun _ => 0)
private theorem pk2_29_13_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 0) i k = pk2_29_13_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_seedLimit_eq : pk2_29_13_13_0.seedLimit = (698358481763261133848321413625798408661914255771 / 713904308153292347431943287358672070975 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0.history pk2_29_13_13_0_seedTab pk2_29_13_13_0_seedRun]; decide +kernel
private def pk2_29_13_13_0_pointTab (i : ℕ) : Mass := ML572.getD i (fun _ => 0)
private theorem pk2_29_13_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 2) i k = pk2_29_13_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 2) pk2_29_13_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_pointLimit_eq : pk2_29_13_13_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 2) (fun _ => pk2_29_13_13_0.initialMass) pk2_29_13_13_0_pointTab pk2_29_13_13_0_pointRun]; decide +kernel
theorem pk2_29_13_13_0_valid : pk2_29_13_13_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_13_0 W182 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_13_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_13_0

section Prof_pk2_29_13_5_0
def pk2_29_13_5_0 : Profile := ⟨HS300, ML615, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_13_5_0_seedTab (i : ℕ) : Mass := ML609.getD i (fun _ => 0)
private theorem pk2_29_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 0) i k = pk2_29_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_seedLimit_eq : pk2_29_13_5_0.seedLimit = (858063777742146740223576215598436196132768387 / 853195356375738726101448233029643325 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0.history pk2_29_13_5_0_seedTab pk2_29_13_5_0_seedRun]; decide +kernel
private def pk2_29_13_5_0_pointTab (i : ℕ) : Mass := ML610.getD i (fun _ => 0)
private theorem pk2_29_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 2) i k = pk2_29_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 2) pk2_29_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_pointLimit_eq : pk2_29_13_5_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 2) (fun _ => pk2_29_13_5_0.initialMass) pk2_29_13_5_0_pointTab pk2_29_13_5_0_pointRun]; decide +kernel
theorem pk2_29_13_5_0_valid : pk2_29_13_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_5_0 W195 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_5_0

section Prof_pk2_29_13_8_0
def pk2_29_13_8_0 : Profile := ⟨HS301, ML616, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_13_8_0_seedTab (i : ℕ) : Mass := ML612.getD i (fun _ => 0)
private theorem pk2_29_13_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 0) i k = pk2_29_13_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_seedLimit_eq : pk2_29_13_8_0.seedLimit = (197811740533823372572980639342389522920526082678809 / 185277459399966844168808297838187136766825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0.history pk2_29_13_8_0_seedTab pk2_29_13_8_0_seedRun]; decide +kernel
private def pk2_29_13_8_0_pointTab (i : ℕ) : Mass := ML613.getD i (fun _ => 0)
private theorem pk2_29_13_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 2) i k = pk2_29_13_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 2) pk2_29_13_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_pointLimit_eq : pk2_29_13_8_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 2) (fun _ => pk2_29_13_8_0.initialMass) pk2_29_13_8_0_pointTab pk2_29_13_8_0_pointRun]; decide +kernel
theorem pk2_29_13_8_0_valid : pk2_29_13_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_8_0 W197 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_8_0

section Prof_pk2_29_16_0_0
def pk2_29_16_0_0 : Profile := ⟨HS302, ML617, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_16_0_0_seedTab (i : ℕ) : Mass := ML574.getD i (fun _ => 0)
private theorem pk2_29_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 0) i k = pk2_29_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_seedLimit_eq : pk2_29_16_0_0.seedLimit = (8566132000702037348198575608150742848884233115153 / 7141602873798295014810189561717612018600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0.history pk2_29_16_0_0_seedTab pk2_29_16_0_0_seedRun]; decide +kernel
private def pk2_29_16_0_0_pointTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_29_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 2) i k = pk2_29_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 2) pk2_29_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_pointLimit_eq : pk2_29_16_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 2) (fun _ => pk2_29_16_0_0.initialMass) pk2_29_16_0_0_pointTab pk2_29_16_0_0_pointRun]; decide +kernel
theorem pk2_29_16_0_0_valid : pk2_29_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_16_0_0 W198 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_16_0_0

section Prof_pk2_29_16_16_0
def pk2_29_16_16_0 : Profile := ⟨HS303, ML618, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_29_16_16_0_seedTab (i : ℕ) : Mass := ML619.getD i (fun _ => 0)
private theorem pk2_29_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 0) i k = pk2_29_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_seedLimit_eq : pk2_29_16_16_0.seedLimit = (8540434092418921044081496819630779523383471434153 / 7141602873798295014810189561717612018600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0.history pk2_29_16_16_0_seedTab pk2_29_16_16_0_seedRun]; decide +kernel
private def pk2_29_16_16_0_pointTab (i : ℕ) : Mass := ML620.getD i (fun _ => 0)
private theorem pk2_29_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 2) i k = pk2_29_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 2) pk2_29_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_pointLimit_eq : pk2_29_16_16_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 2) (fun _ => pk2_29_16_16_0.initialMass) pk2_29_16_16_0_pointTab pk2_29_16_16_0_pointRun]; decide +kernel
theorem pk2_29_16_16_0_valid : pk2_29_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_16_16_0 W199 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_16_16_0

section Prof_pk2_29_17_0_0
def pk2_29_17_0_0 : Profile := ⟨HS304, ML621, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_17_0_0_seedTab (i : ℕ) : Mass := ML574.getD i (fun _ => 0)
private theorem pk2_29_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 0) i k = pk2_29_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_seedLimit_eq : pk2_29_17_0_0.seedLimit = (8504528934242414188105343742361982183798062556753 / 7141602873798295014810189561717612018600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0.history pk2_29_17_0_0_seedTab pk2_29_17_0_0_seedRun]; decide +kernel
private def pk2_29_17_0_0_pointTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_29_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 2) i k = pk2_29_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 2) pk2_29_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_pointLimit_eq : pk2_29_17_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 2) (fun _ => pk2_29_17_0_0.initialMass) pk2_29_17_0_0_pointTab pk2_29_17_0_0_pointRun]; decide +kernel
theorem pk2_29_17_0_0_valid : pk2_29_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_0_0 W198 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_0_0

section Prof_pk2_29_17_16_0
def pk2_29_17_16_0 : Profile := ⟨HS305, ML622, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_29_17_16_0_seedTab (i : ℕ) : Mass := ML619.getD i (fun _ => 0)
private theorem pk2_29_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 0) i k = pk2_29_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_seedLimit_eq : pk2_29_17_16_0.seedLimit = (8478831025959297883988264953842018858297300875753 / 7141602873798295014810189561717612018600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0.history pk2_29_17_16_0_seedTab pk2_29_17_16_0_seedRun]; decide +kernel
private def pk2_29_17_16_0_pointTab (i : ℕ) : Mass := ML620.getD i (fun _ => 0)
private theorem pk2_29_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 2) i k = pk2_29_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 2) pk2_29_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_pointLimit_eq : pk2_29_17_16_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 2) (fun _ => pk2_29_17_16_0.initialMass) pk2_29_17_16_0_pointTab pk2_29_17_16_0_pointRun]; decide +kernel
theorem pk2_29_17_16_0_valid : pk2_29_17_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_16_0 W199 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_16_0

section Prof_pk2_29_17_1_0
def pk2_29_17_1_0 : Profile := ⟨HS306, ML621, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_17_1_0_seedTab (i : ℕ) : Mass := ML574.getD i (fun _ => 0)
private theorem pk2_29_17_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 0) i k = pk2_29_17_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_seedLimit_eq : pk2_29_17_1_0.seedLimit = (8504528934242414188105343742361982183798062556753 / 7141602873798295014810189561717612018600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0.history pk2_29_17_1_0_seedTab pk2_29_17_1_0_seedRun]; decide +kernel
private def pk2_29_17_1_0_pointTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_29_17_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 2) i k = pk2_29_17_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 2) pk2_29_17_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_pointLimit_eq : pk2_29_17_1_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 2) (fun _ => pk2_29_17_1_0.initialMass) pk2_29_17_1_0_pointTab pk2_29_17_1_0_pointRun]; decide +kernel
theorem pk2_29_17_1_0_valid : pk2_29_17_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_1_0 W198 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_1_0

section Prof_pk2_29_1_0_0
def pk2_29_1_0_0 : Profile := ⟨HS307, ML623, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_1_0_0_seedTab (i : ℕ) : Mass := ML565.getD i (fun _ => 0)
private theorem pk2_29_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 0) i k = pk2_29_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_seedLimit_eq : pk2_29_1_0_0.seedLimit = (8530703262537301825509516609943846403824183281953 / 7141602873798295014810189561717612018600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0.history pk2_29_1_0_0_seedTab pk2_29_1_0_0_seedRun]; decide +kernel
private def pk2_29_1_0_0_pointTab (i : ℕ) : Mass := ML566.getD i (fun _ => 0)
private theorem pk2_29_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 2) i k = pk2_29_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 2) pk2_29_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_pointLimit_eq : pk2_29_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 2) (fun _ => pk2_29_1_0_0.initialMass) pk2_29_1_0_0_pointTab pk2_29_1_0_0_pointRun]; decide +kernel
theorem pk2_29_1_0_0_valid : pk2_29_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_1_0_0 W194 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_1_0_0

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

namespace pk2_21_20_20_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![603721531326,21519497288,8731655805,0],
![0,0,0,0],
![0,0,0,0],
![1008867332091,167093492015,0,1043109334],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1576958817],
![0,81618870168,4495106881,0],
![7287239196720,313248535383,81995575749,0],
![37375201195254,0,0,0],
![0,735308442520,26605045481,0],
![37615316822010,230460374469,19052705526,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1081207624335,102855438410,20736818488,559874685]
  | some i => match i.val with
    | 1 => ![379917954011,95436243477,13952204051,451680044]
    | 3 => ![375235368612,95436243477,13952204051,457173446]
    | 4 => ![375235368612,95436243477,13952204051,457173446]
    | 5 => ![943316139879,97930875560,18092156169,649898897]
    | 7 => ![1184147842607,99012612308,18714480581,623955207]
    | 9 => ![955009734599,98320731104,18316427683,642076806]
    | 10 => ![1413858824829,99556296812,19027253438,613073111]
    | 12 => ![978219304599,99196570808,18761571568,626551811]
    | 13 => ![1064393732599,102180958248,20414336759,568909231]
    | 15 => ![2253232883599,97163119118,17584618509,665462075]
    | 16 => ![3000364166263,189981183948,35846639878,548721521]
    | 17 => ![1763884146725,97933803020,18093869733,645547743]
    | 18 => ![1721988165295,97439198726,17789564703,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 131882852, 131882852, 124636542, 65709527, 65709527, 65709527, 129133695, 65709527, 65709527, 65709527, 131882852, 65560191, 54194227, 113134153, 113134187, 139497828, 172035335],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 2954538, 2954538, 3140945, 6127106, 6127106, 6127106, 3014949, 6127106, 6127106, 6127106, 2954538, 6140670, 7475964, 3477023, 3477022, 2787206, 2212690]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 131882852, 131882852, 124636542, 65569433, 65569433, 65569433, 129133695, 65569433, 65569433, 65569433, 131882852, 65560191, 54078683, 113134153, 113134187, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 2954538, 2954538, 3140945, 6139831, 6139831, 6139831, 3014949, 6139831, 6139831, 6139831, 2954538, 6140670, 7492467, 3477023, 3477022, 2787512, 2212690]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 131882852, 131882852, 124636542, 65569433, 65569433, 65569433, 129133695, 65569433, 65569433, 65569433, 131882852, 65560191, 54078683, 113134153, 113134187, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 2954538, 2954538, 3140945, 6139831, 6139831, 6139831, 3014949, 6139831, 6139831, 6139831, 2954538, 6140670, 7492467, 3477023, 3477022, 2787512, 2212690]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 155952342, 155952342, 147383532, 76469153, 76469153, 76469153, 155952342, 76469153, 76469153, 76469153, 155952342, 76469153, 63068276, 116520194, 117424293, 140568441, 172777315],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 2473464, 2473464, 2616252, 5241507, 5241507, 5241507, 2473464, 5241507, 5241507, 5241507, 2473464, 5241507, 6396662, 3368341, 3343011, 2763680, 2203723]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 159570507, 159570507, 150802896, 83674505, 83674505, 83674505, 146945235, 83674505, 83674505, 83674505, 129133695, 79323996, 69010923, 117523108, 118069189, 141285394, 173267807],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2413172, 2413172, 2559273, 4774505, 4774505, 4774505, 2623556, 4774505, 4774505, 4774505, 3014949, 5043899, 5827253, 3340242, 3324943, 2747926, 2197795]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 157256246, 157256246, 148615793, 76819004, 76819004, 76819004, 157256246, 76819004, 76819004, 76819004, 129133695, 76819004, 63356817, 116881622, 117656699, 140603252, 172801131],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 2451736, 2451736, 2595718, 5217290, 5217290, 5217290, 2451736, 5217290, 5217290, 5217290, 3014949, 5217290, 6367020, 3358215, 3336499, 2762915, 2203435]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 161388953, 161388953, 152521428, 85940790, 85940790, 85940790, 146945235, 85940790, 85940790, 85940790, 146945235, 80227963, 74679158, 118027160, 118393306, 141969241, 173735650],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2382870, 2382870, 2530636, 4639631, 4639631, 4639631, 2623556, 4639631, 4639631, 4639631, 2623556, 4981328, 5366268, 3326120, 3315862, 2732899, 2192141]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 159844291, 159844291, 151061637, 77513403, 77513403, 77513403, 159844291, 77513403, 77513403, 77513403, 146945235, 77513403, 63929526, 117693626, 118117988, 140672347, 172848401],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2408610, 2408610, 2554962, 5169225, 5169225, 5169225, 2408610, 5169225, 5169225, 5169225, 2623556, 5169225, 6308187, 3335465, 3323575, 2761397, 2202864]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 169453392, 169453392, 160142766, 80091622, 80091622, 80091622, 129133695, 80091622, 80091622, 80091622, 146945235, 80091622, 66055924, 118927498, 119830698, 140928887, 173023909],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2248487, 2248487, 2403636, 4990765, 4990765, 4990765, 3014949, 4990765, 4990765, 4990765, 2623556, 4990765, 6095645, 3300895, 3275591, 2755760, 2200743]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 153001541, 153001541, 144594863, 81474429, 81474429, 81474429, 153001541, 81474429, 81474429, 81474429, 153001541, 76058498, 95391146, 115808433, 116898347, 144468047, 175445170],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 2522636, 2522636, 2675203, 4905438, 4905438, 4905438, 2522636, 4905438, 4905438, 4905438, 2522636, 5269931, 4158504, 3388282, 3357746, 2677990, 2171480]⟩,
⟨0,189980403605,0,0,0,0,0,[202924353, 208410642, 208410642, 208410642, 208410642, 208410642, 208410642, 202924353, 146945235, 146945235, 129133695, 138013194, 138013194, 138013194, 115173298, 138013194, 138013194, 138013194, 129133695, 128838906, 113826999, 135822687, 135822722, 146692248, 176966822],[1839373, 1794164, 1794164, 1794164, 1794164, 1794164, 1794164, 1839373, 2623556, 2623556, 3014949, 2819830, 2819830, 2819830, 3406077, 2819830, 2819830, 2819830, 3014949, 3023208, 3452918, 2867964, 2867963, 2629115, 2153089]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 155962303, 155962303, 147392945, 83051057, 83051057, 83051057, 146945235, 83051057, 83051057, 83051057, 115173298, 77530322, 83316216, 116522956, 117426069, 143011262, 174448533],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 2473298, 2473298, 2616096, 4811608, 4811608, 4811608, 2623556, 4811608, 4811608, 4811608, 3406077, 5168054, 4795827, 3368263, 3342961, 2710002, 2183525]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 129133695, 129133695, 145720941, 82108937, 82108937, 82108937, 146945235, 82108937, 82108937, 82108937, 129133695, 76650828, 82282411, 116064337, 117110727, 142886538, 174363205],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3014949, 3014949, 2650459, 4867676, 4867676, 4867676, 2623556, 4867676, 4867676, 4867676, 3014949, 5228931, 4857352, 3381113, 3351796, 2712742, 2184556]⟩,
⟨58839,102854653324,20483649965,0,0,0,0,[120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 146945235, 146945235, 126946493, 80594675, 80594675, 80594675, 146945235, 80594675, 80594675, 80594675, 129133695, 80594675, 66470819, 119128182, 120164876, 140978942, 173058153],[3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 2623556, 2623556, 3076227, 4957795, 4957795, 4957795, 2623556, 4957795, 4957795, 4957795, 3014949, 4957795, 6057961, 3295273, 3266228, 2754660, 2200329]⟩]
private theorem success : checkAll pk2_21_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_20_0 lg mn ≤ 96018108034302375 := by decide +kernel
theorem cert : Cert pk2_21_20_20_0 ![5000000000000,1490000000000,0,0] 96018108034302375 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_20_0 96018108034302375 ≤ 98356241813410386 := by decide +kernel
end pk2_21_20_20_0_v

namespace pk2_21_21_17_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722740197347,160342068844,10354807927,0],
![0,0,0,0],
![776035718024,0,0,0],
![0,0,0,912892842],
![0,0,0,127927343],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1294996881,0],
![0,5309137358,0,0],
![0,406891809378,0,242872366],
![7112304632096,0,85010067185,1321243742],
![0,0,0,0],
![37375201195254,731209881974,45657751006,0],
![37615316822010,230489865619,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1345186063269,110599791720,19342262170,602113443]
  | some i => match i.val with
    | 1 => ![379918035611,110417174712,10598993238,451680121]
    | 3 => ![375235371463,110550742517,10569040675,457173444]
    | 4 => ![375235371463,110550742517,10569040675,457173444]
    | 5 => ![1391689655269,111436955562,20010929970,581130433]
    | 7 => ![1581402726269,112900908108,20923696450,554638519]
    | 9 => ![1401735781419,111668610564,20155381785,576164319]
    | 10 => ![1761091541269,113556185724,21332253325,543191919]
    | 12 => ![1416971387501,112020007002,20374454167,570026671]
    | 13 => ![1551577506489,115165749346,22309937285,516398233]
    | 15 => ![2221132801269,109209169380,18127726288,644369887]
    | 16 => ![3106573521973,143947395858,34150009001,477487995]
    | 17 => ![1677678988269,111986502786,20353552255,570612331]
    | 18 => ![1632714681269,111557868600,20086325028,578099368]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 133136155, 133136155, 125820981, 70895966, 70895966, 70895966, 133136155, 70895966, 70895966, 70895966, 140665206, 69925994, 58510828, 113165192, 113165226, 139497828, 172044872],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 2926998, 2926998, 3107761, 5667622, 5667622, 5667622, 2926998, 5667622, 5667622, 5667622, 2761554, 5744886, 6905892, 3475943, 3475942, 2787206, 2212575]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 113134153, 113134187, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3477023, 3477022, 2787512, 2212690]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 113134153, 113134187, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3477023, 3477022, 2787512, 2212690]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 176544917, 176544917, 166844646, 86478740, 86478740, 86478740, 176544917, 86478740, 86478740, 86478740, 170456466, 86478740, 71323728, 118901670, 120902332, 141043645, 173102419],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2158188, 2158188, 2291958, 4607616, 4607616, 4607616, 2158188, 4607616, 4607616, 4607616, 2231772, 4607616, 5633548, 3301619, 3245567, 2753238, 2199794]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 181851698, 181851698, 171859846, 92154694, 92154694, 92154694, 170456466, 92154694, 92154694, 92154694, 189380749, 92154694, 76004996, 120258891, 121848204, 141608419, 173488800],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2094052, 2094052, 2214811, 4316364, 4316364, 4316364, 2231772, 4316364, 4316364, 4316364, 2003058, 4316364, 5273635, 3263594, 3219066, 2740828, 2195124]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 170456466, 177384751, 167638336, 86779306, 86779306, 86779306, 146945235, 86779306, 86779306, 86779306, 146945235, 86779306, 71571621, 119116459, 121052023, 141073553, 173122879],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2231772, 2148038, 2278733, 4589728, 4589728, 4589728, 2623556, 4589728, 4589728, 4589728, 2623556, 4589728, 5613802, 3295601, 3241373, 2752581, 2199546]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 184227028, 184227028, 174104663, 97530735, 97530735, 97530735, 170456466, 97530735, 97530735, 97530735, 170456466, 95323769, 80438911, 120866387, 122271579, 142143350, 173854765],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2065344, 2065344, 2187681, 4067999, 4067999, 4067999, 2231772, 4067999, 4067999, 4067999, 2231772, 4161354, 4967065, 3246574, 3207204, 2729073, 2190701]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 178658430, 178658430, 168842032, 87235138, 87235138, 87235138, 178658430, 87235138, 87235138, 87235138, 186187481, 87235138, 71947571, 119442206, 121279041, 141118909, 173153909],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2132645, 2132645, 2258674, 4565000, 4565000, 4565000, 2132645, 4565000, 4565000, 4565000, 2041651, 4565000, 5583855, 3286475, 3235012, 2751584, 2199171]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 170456466, 189911237, 179476553, 91262366, 91262366, 91262366, 189911237, 91262366, 91262366, 91262366, 197440288, 91262366, 75269045, 121295927, 123284723, 141519630, 173428056],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2231772, 1996646, 2122757, 4361463, 4361463, 4361463, 1996646, 4361463, 4361463, 4361463, 1905652, 4361463, 5324576, 3234539, 3178819, 2742779, 2195858]⟩,
⟨42118,109208382724,5611666356,0,0,0,0,[105393686, 105393686, 105393686, 105393686, 105393686, 105393686, 105393686, 105393686, 165596058, 146945235, 156497373, 88181116, 88181116, 88181116, 165596058, 88181116, 88181116, 88181116, 170456466, 86062131, 91790668, 116836303, 118950825, 143512888, 174791712],[3746332, 3746332, 3746332, 3746332, 3746332, 3746332, 3746332, 3746332, 2312764, 2623556, 2464382, 4517190, 4517190, 4517190, 2312764, 4517190, 4517190, 4517190, 2231772, 4632409, 4334762, 3359484, 3300242, 2698979, 2179377]⟩,
⟨0,143946607163,0,0,0,0,0,[170456466, 198546491, 198546491, 198546491, 170456466, 170456466, 198546491, 170456466, 146945235, 170456466, 146945235, 137785705, 137785705, 137785705, 250671239, 137785705, 137785705, 137785705, 250671239, 132369305, 113639377, 135554193, 135554227, 146148834, 176595054],[2231772, 1892283, 1892283, 1892283, 2231772, 2231772, 1892283, 2231772, 2623556, 2231772, 2623556, 2824828, 2824828, 2824828, 1445925, 2824828, 2824828, 2824828, 1445925, 2943849, 3459445, 2873864, 2873863, 2641056, 2157583]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 178536906, 178536906, 168727186, 95035147, 95035147, 95035147, 178536906, 95035147, 95035147, 95035147, 186065957, 92495153, 78380663, 119411126, 121257381, 141895032, 173684882],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2134114, 2134114, 2260588, 4173562, 4173562, 4173562, 2134114, 4173562, 4173562, 4173562, 2043120, 4299157, 5109195, 3287346, 3235619, 2734530, 2192754]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 170456466, 170456466, 123372335, 93689874, 93689874, 93689874, 115173298, 93689874, 93689874, 93689874, 129133695, 91722821, 77271143, 119013777, 120980461, 141761174, 173593305],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2231772, 2231772, 3176365, 4238775, 4238775, 4238775, 3406077, 4238775, 4238775, 4238775, 3014949, 4338191, 5185994, 3298478, 3243378, 2737471, 2193861]⟩,
⟨45487,110599004535,9470697325,0,0,0,0,[112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 129133695, 129133695, 163170647, 85087419, 85087419, 85087419, 172657313, 85087419, 85087419, 85087419, 170456466, 85087419, 70176230, 118125557, 120209412, 140905205, 173007707],[3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3014949, 3014949, 2353181, 4690417, 4690417, 4690417, 2205173, 4690417, 4690417, 4690417, 2231772, 4690417, 5724954, 3323363, 3264980, 2756280, 2200938]⟩]
private theorem success : checkAll pk2_21_21_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_17_0 lg mn ≤ 99692762990666594 := by decide +kernel
theorem cert : Cert pk2_21_21_17_0 ![5000000000000,1490000000000,0,0] 99692762990666594 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_17_0 99692762990666594 ≤ 101968406063201337 := by decide +kernel
end pk2_21_21_17_0_v

namespace pk2_21_21_21_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![603721531326,184989722181,8731655805,0],
![1008867332091,0,0,0],
![0,0,0,0],
![0,0,0,1043569193],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3623267122,0,122376474],
![0,81618870168,17648393,256470460],
![7287239196721,313248535383,86473034237,1183568647],
![0,0,0,0],
![37375201195254,965768816989,45657751006,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![905069142598,96858737468,17358602458,675022695]
  | some i => match i.val with
    | 1 => ![379917954010,95436243477,13952204051,451680044]
    | 3 => ![375235368612,95436243477,13952204051,457173446]
    | 4 => ![375235368612,95436243477,13952204051,457173446]
    | 5 => ![943316139879,97930875560,18092156159,649439038]
    | 7 => ![1184147842607,99012612308,18714480581,623955207]
    | 9 => ![955009734598,98320731104,18316427683,641616947]
    | 10 => ![1413858824828,99556296812,19027253438,613073111]
    | 12 => ![978219304598,99196570808,18761571568,626091952]
    | 13 => ![1064393732598,102180958248,20414336759,579383292]
    | 15 => ![1710934941548,97372184054,17739858785,658895459]
    | 16 => ![2356984129598,125071282387,29629197344,585846027]
    | 17 => ![1308888293468,97933803020,18093869733,645547743]
    | 18 => ![1273886247598,97439198726,17789564703,656793662]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 131882852, 131882852, 124636542, 65709527, 65709527, 65709527, 131882852, 65709527, 65709527, 65709527, 129133695, 65560191, 54194227, 113134153, 113134187, 139497828, 172035335],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 2954538, 2954538, 3140945, 6127106, 6127106, 6127106, 2954538, 6127106, 6127106, 6127106, 3014949, 6140670, 7475964, 3477023, 3477022, 2787206, 2212690]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 131882852, 131882852, 124636542, 65569433, 65569433, 65569433, 115173298, 65569433, 65569433, 65569433, 129133695, 65560191, 54078683, 113134153, 113134187, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 2954538, 2954538, 3140945, 6139831, 6139831, 6139831, 3406077, 6139831, 6139831, 6139831, 3014949, 6140670, 7492467, 3477023, 3477022, 2787512, 2212690]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 131882852, 131882852, 124636542, 65569433, 65569433, 65569433, 131882852, 65569433, 65569433, 65569433, 129133695, 65560191, 54078683, 113134153, 113134187, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 2954538, 2954538, 3140945, 6139831, 6139831, 6139831, 2954538, 6139831, 6139831, 6139831, 3014949, 6140670, 7492467, 3477023, 3477022, 2787512, 2212690]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 155952342, 155952342, 146945235, 76469153, 76469153, 76469153, 155952342, 76469153, 76469153, 76469153, 155952342, 76469153, 63068276, 116520194, 117424293, 140568441, 172777315],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 2473464, 2473464, 2623556, 5241507, 5241507, 5241507, 2473464, 5241507, 5241507, 5241507, 2473464, 5241507, 6396662, 3368341, 3343011, 2763680, 2203723]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 159570507, 159570507, 150802896, 83674505, 83674505, 83674505, 159570507, 83674505, 83674505, 83674505, 129133695, 79323996, 69010923, 117523108, 118069189, 141285394, 173267807],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2413172, 2413172, 2559273, 4774505, 4774505, 4774505, 2413172, 4774505, 4774505, 4774505, 3014949, 5043899, 5827253, 3340242, 3324943, 2747926, 2197795]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 157256246, 157256246, 148615793, 76819004, 76819004, 76819004, 129133695, 76819004, 76819004, 76819004, 129133695, 76819004, 63356817, 116881622, 117656699, 140603252, 172801131],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 2451736, 2451736, 2595718, 5217290, 5217290, 5217290, 3014949, 5217290, 5217290, 5217290, 3014949, 5217290, 6367020, 3358215, 3336499, 2762915, 2203435]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 161388953, 146945235, 152521428, 85940790, 85940790, 85940790, 146945235, 85940790, 85940790, 85940790, 129133695, 80227963, 74679158, 118027160, 118393306, 141969241, 173735650],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2382870, 2623556, 2530636, 4639631, 4639631, 4639631, 2623556, 4639631, 4639631, 4639631, 3014949, 4981328, 5366268, 3326120, 3315862, 2732899, 2192141]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 159844291, 159844291, 151061637, 77513403, 77513403, 77513403, 129133695, 77513403, 77513403, 77513403, 146945235, 77513403, 63929526, 117693626, 118117988, 140672347, 172848401],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2408610, 2408610, 2554962, 5169225, 5169225, 5169225, 3014949, 5169225, 5169225, 5169225, 2623556, 5169225, 6308187, 3335465, 3323575, 2761397, 2202864]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 169453392, 169453392, 160142766, 80091622, 80091622, 80091622, 129133695, 80091622, 80091622, 80091622, 146945235, 80091622, 66055924, 118927498, 119830698, 140928887, 173023909],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2248487, 2248487, 2403636, 4990765, 4990765, 4990765, 3014949, 4990765, 4990765, 4990765, 2623556, 4990765, 6095645, 3300895, 3275591, 2755760, 2200743]⟩,
⟨42118,97371396733,8179394910,0,0,0,0,[103138660, 103138660, 103138660, 103138660, 103138660, 103138660, 103138660, 103138660, 153904101, 153904101, 145447832, 81955049, 81955049, 81955049, 153904101, 81955049, 81955049, 81955049, 153904101, 76507170, 82009666, 116002273, 117059218, 142853633, 174340693],[3830783, 3830783, 3830783, 3830783, 3830783, 3830783, 3830783, 3830783, 2507596, 2507596, 2656460, 4876835, 4876835, 4876835, 2507596, 4876835, 4876835, 4876835, 2507596, 5238875, 4873584, 3382851, 3353239, 2713465, 2184828]⟩,
⟨0,125070498260,0,0,0,0,0,[172262720, 172262720, 172262720, 172262720, 172262720, 172262720, 172262720, 170456466, 115173298, 146945235, 129133695, 118764145, 118764145, 118764145, 146945235, 118764145, 118764145, 118764145, 115173298, 110869419, 97951261, 129379742, 129379776, 144776913, 175656476],[2209942, 2209942, 2209942, 2209942, 2209942, 2209942, 2209942, 2231772, 3406077, 2623556, 3014949, 3305472, 3305472, 3305472, 2623556, 3305472, 3305472, 3305472, 3406077, 3555819, 4050210, 3009542, 3009541, 2671203, 2168926]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 155962303, 155962303, 147392945, 83051057, 83051057, 83051057, 155962303, 83051057, 83051057, 83051057, 146945235, 77530322, 72088955, 116522956, 117426069, 141656745, 173521861],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 2473298, 2473298, 2616096, 4811608, 4811608, 4811608, 2473298, 4811608, 4811608, 4811608, 2623556, 5168054, 5572593, 3368263, 3342961, 2739766, 2194724]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 146945235, 146945235, 145720941, 82108937, 82108937, 82108937, 129133695, 82108937, 82108937, 82108937, 146945235, 76650828, 71225260, 116064337, 117110727, 141552544, 173450574],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 2623556, 2623556, 2650459, 4867676, 4867676, 4867676, 3014949, 4867676, 4867676, 4867676, 2623556, 5228931, 5641392, 3381113, 3351796, 2742056, 2195586]⟩,
⟨45487,96857914461,12256954019,0,0,0,0,[100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 146945235, 146945235, 129133695, 75324851, 75324851, 75324851, 146945235, 75324851, 75324851, 75324851, 146945235, 75324851, 62124508, 115526220, 116664134, 140454580, 172699419],[3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 2623556, 2623556, 3014949, 5320713, 5320713, 5320713, 2623556, 5320713, 5320713, 5320713, 2623556, 5320713, 6493614, 3396189, 3364308, 2766182, 2204664]⟩]
private theorem success : checkAll pk2_21_21_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_21_0 lg mn ≤ 93593342267068919 := by decide +kernel
theorem cert : Cert pk2_21_21_21_0 ![5000000000000,1490000000000,0,0] 93593342267068919 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_21_0 93593342267068919 ≤ 95868985339603662 := by decide +kernel
end pk2_21_21_21_0_v

namespace pk2_21_21_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1612588863416,21519497288,8731655805,0],
![0,163470224893,0,0],
![0,0,0,0],
![0,0,0,1047381753],
![0,3623267122,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,119997748],
![0,81618870168,451458168,1438605274],
![7287239196720,313248535383,86039224462,0],
![0,0,0,0],
![39502767798654,710256469181,51010658506,0],
![38408058643611,239518410913,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![998784579220,99780076594,19155999709,608593887]
  | some i => match i.val with
    | 1 => ![379917954012,95436323747,13952204399,451680044]
    | 3 => ![375235368612,95436323747,13952204399,457173446]
    | 4 => ![375235368612,95436323747,13952204399,457173446]
    | 5 => ![943316139880,97930875560,18092156169,646183469]
    | 7 => ![1184147842608,99012612308,18714480581,623955207]
    | 9 => ![955009734599,98320731104,18316427671,637804475]
    | 10 => ![1413858824830,99556296812,19027253269,613073111]
    | 12 => ![978219304599,99196570808,18761571399,622316907]
    | 13 => ![1064393732599,102180958248,20414336759,579383291]
    | 15 => ![1765363990599,97372184054,17739858785,658895459]
    | 16 => ![2422107914599,126910322632,30258535604,548721521]
    | 17 => ![1354943569930,97933803020,18093869564,645547743]
    | 18 => ![1319243726950,97439198726,17789564643,656793661]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 131882852, 131882852, 124636542, 65709527, 65709527, 65709527, 131882852, 65709527, 65709527, 65709527, 129133695, 65560191, 54194227, 113134153, 113134169, 145831568, 177983010],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 2954538, 2954538, 3140945, 6127106, 6127106, 6127106, 2954538, 6127106, 6127106, 6127106, 3014949, 6140670, 7475964, 3477023, 3477023, 2648028, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 131882852, 131882852, 124636542, 65569433, 65569433, 65569433, 129133695, 65569433, 65569433, 65569433, 131882852, 65560191, 54078683, 113134153, 113134169, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 2954538, 2954538, 3140945, 6139831, 6139831, 6139831, 3014949, 6139831, 6139831, 6139831, 2954538, 6140670, 7492467, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 131882852, 131882852, 124636542, 65569433, 65569433, 65569433, 131882852, 65569433, 65569433, 65569433, 131882852, 65560191, 54078683, 113134153, 113134169, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 2954538, 2954538, 3140945, 6139831, 6139831, 6139831, 2954538, 6139831, 6139831, 6139831, 2954538, 6140670, 7492467, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 155952342, 155952342, 147383532, 76469153, 76469153, 76469153, 155952342, 76469153, 76469153, 76469153, 155952342, 76469153, 63068276, 116520194, 117424274, 146902181, 178724990],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 2473464, 2473464, 2616252, 5241507, 5241507, 5241507, 2473464, 5241507, 5241507, 5241507, 2473464, 5241507, 6396662, 3368341, 3343011, 2624502, 2131841]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 159570507, 159570507, 150802896, 83674505, 83674505, 83674505, 129133695, 83674505, 83674505, 83674505, 159570507, 79323996, 69010923, 117523108, 118069170, 147619134, 179215482],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2413172, 2413172, 2559273, 4774505, 4774505, 4774505, 3014949, 4774505, 4774505, 4774505, 2413172, 5043899, 5827253, 3340242, 3324943, 2612326, 2125913]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 157256246, 157256246, 148615793, 76819004, 76819004, 76819004, 157256246, 76819004, 76819004, 76819004, 157256246, 76819004, 63356817, 116881622, 117656680, 146936992, 178748806],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 2451736, 2451736, 2595718, 5217290, 5217290, 5217290, 2451736, 5217290, 5217290, 5217290, 2451736, 5217290, 6367020, 3358215, 3336500, 2623737, 2131553]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 161388953, 129133695, 129133695, 85940790, 85940790, 85940790, 146945235, 85940790, 85940790, 85940790, 161388953, 80227963, 74679158, 118027160, 118393287, 148302981, 179683325],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2382870, 3014949, 3014949, 4639631, 4639631, 4639631, 2623556, 4639631, 4639631, 4639631, 2382870, 4981328, 5366268, 3326120, 3315862, 2600931, 2120258]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 159844291, 159844291, 151061637, 77513403, 77513403, 77513403, 146945235, 77513403, 77513403, 77513403, 129133695, 77513403, 63929526, 117693626, 118117969, 147006087, 178796076],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2408610, 2408610, 2554962, 5169225, 5169225, 5169225, 2623556, 5169225, 5169225, 5169225, 3014949, 5169225, 6308187, 3335465, 3323576, 2622542, 2130982]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 169453392, 169453392, 160142766, 80091622, 80091622, 80091622, 146945235, 80091622, 80091622, 80091622, 146945235, 80091622, 66055924, 118927498, 119830679, 147262627, 178971584],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2248487, 2248487, 2403636, 4990765, 4990765, 4990765, 2623556, 4990765, 4990765, 4990765, 2623556, 4990765, 6095645, 3300895, 3275591, 2618267, 2128860]⟩,
⟨42118,97371396733,8179394910,0,0,0,0,[103138660, 103138660, 103138660, 103138660, 103138660, 103138660, 103138660, 103138660, 153904101, 153904101, 145447832, 81955049, 81955049, 81955049, 153904101, 81955049, 81955049, 81955049, 153904101, 76507170, 83352730, 116002273, 117059199, 149349407, 180399222],[3830783, 3830783, 3830783, 3830783, 3830783, 3830783, 3830783, 3830783, 2507596, 2507596, 2656460, 4876835, 4876835, 4876835, 2507596, 4876835, 4876835, 4876835, 2507596, 5238875, 4793654, 3382851, 3353240, 2583494, 2111606]⟩,
⟨0,126909537702,0,0,0,0,0,[175921663, 175921663, 175921663, 175921663, 175921663, 175921663, 175921663, 175921663, 129133695, 129133695, 129133695, 120712561, 120712561, 120712561, 146945235, 120712561, 120712561, 120712561, 146945235, 112688316, 99558225, 130031906, 130031921, 151304526, 181736786],[2165721, 2165721, 2165721, 2165721, 2165721, 2165721, 2165721, 2165721, 3014949, 3014949, 3014949, 3250883, 3250883, 3250883, 2623556, 3250883, 3250883, 3250883, 2623556, 3492535, 3982236, 2995211, 2995211, 2550914, 2095441]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 155962303, 155962303, 147392945, 83051057, 83051057, 83051057, 115173298, 83051057, 83051057, 83051057, 129133695, 77530322, 73225394, 116522956, 117426050, 148127591, 179563335],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 2473298, 2473298, 2616096, 4811608, 4811608, 4811608, 3406077, 4811608, 4811608, 4811608, 3014949, 5168054, 5482069, 3368263, 3342961, 2603854, 2121709]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 146945235, 146945235, 145720941, 82108937, 82108937, 82108937, 129133695, 82108937, 82108937, 82108937, 154193089, 76650828, 72344480, 116064337, 117110708, 148021313, 179490626],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 2623556, 2623556, 2650459, 4867676, 4867676, 4867676, 3014949, 4867676, 4867676, 4867676, 2502780, 5228931, 5552239, 3381113, 3351796, 2605625, 2122587]⟩,
⟨52591,99779287367,16691622650,0,0,0,0,[111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 162137478, 146945235, 153228825, 78128688, 78128688, 78128688, 162137478, 78128688, 78128688, 78128688, 162137478, 78128688, 64436985, 118144424, 118526703, 147067310, 178837960],[3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 2370397, 2623556, 2518848, 5126636, 5126636, 5126636, 2370397, 5126636, 5126636, 5126636, 2370397, 5126636, 6256056, 3322835, 3312125, 2621522, 2130475]⟩]
private theorem success : checkAll pk2_21_21_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_4_0 lg mn ≤ 95757320230632374 := by decide +kernel
theorem cert : Cert pk2_21_21_4_0 ![5000000000000,1490000000000,0,0] 95757320230632374 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_4_0 95757320230632374 ≤ 98032963303167117 := by decide +kernel
end pk2_21_21_4_0_v

namespace pk2_21_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722740197347,24753903308,10354807927,0],
![0,135588165536,0,0],
![776035718024,0,0,0],
![0,0,0,904469915],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1294996881,0],
![0,5309137358,0,136350269],
![0,71185818554,85760541919,242872366],
![7400046525708,342757027950,0,1305246793],
![106452449926,0,0,0],
![41094901996277,684279600460,55257744272,0],
![39148176997450,239442976496,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1470188864858,113247305572,21139659291,548587903]
  | some i => match i.val with
    | 1 => ![379918035610,110417135874,10598993238,451680121]
    | 3 => ![375235371463,110550757911,10569040675,457173444]
    | 4 => ![375235371463,110550757911,10569040675,457173444]
    | 5 => ![1391689655268,111436974208,20010929931,583791523]
    | 7 => ![1581402726268,112900858553,20923696263,554638519]
    | 9 => ![1401735781418,111668610012,20155381379,578013699]
    | 10 => ![1761091541268,113556135068,21332253036,543191919]
    | 12 => ![1416971387501,112020001318,20374454167,570026671]
    | 13 => ![1551577506488,115165771494,22309936971,516398378]
    | 15 => ![2365550587568,109209193002,18127726288,644369887]
    | 16 => ![3279368213408,148720865381,35819847050,477487995]
    | 17 => ![1799878583259,111986448972,20353552069,570612331]
    | 18 => ![1753062709268,111557881192,20086325028,578099513]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 133136155, 133136155, 125820981, 70895966, 70895966, 70895966, 133136155, 70895966, 70895966, 70895966, 140665206, 69925994, 58510828, 113942884, 113942884, 151744844, 183545392],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 2926998, 2926998, 3107761, 5667622, 5667622, 5667622, 2926998, 5667622, 5667622, 5667622, 2761554, 5744886, 6905892, 3448886, 3448886, 2543577, 2073582]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 113911845, 113911845, 151730904, 183535855],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 113911845, 113911845, 151730904, 183535855],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 176544917, 176544917, 166844646, 86478740, 86478740, 86478740, 170456466, 86478740, 86478740, 86478740, 115173298, 86478740, 71323728, 119487358, 119487358, 153290661, 184602939],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2158188, 2158188, 2291958, 4607616, 4607616, 4607616, 2231772, 4607616, 4607616, 4607616, 3406077, 4607616, 5633548, 3285210, 3285210, 2517818, 2060801]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 170456466, 181851698, 171859846, 92154694, 92154694, 92154694, 181851698, 92154694, 92154694, 92154694, 189380749, 92154694, 76004996, 120917148, 120917148, 153855435, 184989320],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2231772, 2094052, 2214811, 4316364, 4316364, 4316364, 2094052, 4316364, 4316364, 4316364, 2003058, 4316364, 5273635, 3245151, 3245151, 2508407, 2056131]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 177384751, 177384751, 167638336, 86779306, 86779306, 86779306, 115173298, 86779306, 86779306, 86779306, 115173298, 86779306, 71571621, 119713632, 119713632, 153320569, 184623399],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2148038, 2148038, 2278733, 4589728, 4589728, 4589728, 3406077, 4589728, 4589728, 4589728, 3406077, 4589728, 5613802, 3278870, 3278870, 2517319, 2060554]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 184227028, 184227028, 174104663, 97530735, 97530735, 97530735, 170456466, 97530735, 97530735, 97530735, 191756079, 95323769, 80438911, 121557125, 121557125, 154390366, 185355285],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2065344, 2065344, 2187681, 4067999, 4067999, 4067999, 2231772, 4067999, 4067999, 4067999, 1974350, 4161354, 4967065, 3227221, 3227221, 2499493, 2051709]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 170456466, 178658430, 168842032, 87235138, 87235138, 87235138, 178658430, 87235138, 87235138, 87235138, 186187481, 87235138, 71947571, 120056795, 120056795, 153365925, 184654429],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2231772, 2132645, 2258674, 4565000, 4565000, 4565000, 2132645, 4565000, 4565000, 4565000, 2041651, 4565000, 5583855, 3269256, 3269256, 2516564, 2060179]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 189911237, 189911237, 179476553, 91262366, 91262366, 91262366, 170456466, 91262366, 91262366, 91262366, 170456466, 91262366, 75269045, 121887609, 123129211, 153766646, 184928576],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 1996646, 1996646, 2122757, 4361463, 4361463, 4361463, 2231772, 4361463, 4361463, 4361463, 2231772, 4361463, 5324576, 3217962, 3183176, 2509886, 2056866]⟩,
⟨42118,109208382724,5611666356,0,0,0,0,[105393686, 105393686, 105393686, 105393686, 105393686, 105393686, 105393686, 105393686, 165596058, 165596058, 156497373, 88181116, 88181116, 88181116, 165596058, 88181116, 88181116, 88181116, 173125109, 86062131, 95354252, 117311560, 117311560, 156189834, 186586362],[3746332, 3746332, 3746332, 3746332, 3746332, 3746332, 3746332, 3746332, 2312764, 2312764, 2464382, 4517190, 4517190, 4517190, 2312764, 4517190, 4517190, 4517190, 2199519, 4632409, 4160064, 3346169, 3346169, 2469507, 2036830]⟩,
⟨0,148720080319,0,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 208254854, 202924353, 146945235, 146945235, 146945235, 142955483, 142955483, 142955483, 202924353, 142955483, 142955483, 142955483, 250671239, 137195428, 117903175, 138062287, 138062287, 158910258, 188447498],[1839373, 1839373, 1839373, 2231772, 1839373, 1839373, 1795448, 1839373, 2623556, 2623556, 2623556, 2711227, 2711227, 2711227, 1839373, 2711227, 2711227, 2711227, 1445925, 2837799, 3329594, 2818751, 2818751, 2424175, 2014337]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 178536906, 178536906, 168727186, 95072217, 95072217, 95072217, 178536906, 95072217, 95072217, 95072217, 186065957, 92495153, 81396004, 120024053, 120024053, 154505835, 185434281],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2134114, 2134114, 2260588, 4171994, 4171994, 4171994, 2134114, 4171994, 4171994, 4171994, 2043120, 4299157, 4910105, 3270173, 3270173, 2497569, 2050754]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 146945235, 170456466, 146945235, 94244889, 94244889, 94244889, 170456466, 94244889, 94244889, 94244889, 170456466, 91722821, 80240797, 119605459, 119605459, 154366465, 185338933],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2623556, 2231772, 2623556, 4210725, 4210725, 4210725, 2231772, 4210725, 4210725, 4210725, 2231772, 4338191, 4980439, 3281901, 3281901, 2499891, 2051906]⟩,
⟨52591,113246443560,13966007059,0,0,0,0,[122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 170456466, 146945235, 173046456, 88827328, 88827328, 88827328, 183107297, 88827328, 88827328, 88827328, 190636348, 88827328, 73260736, 120938336, 121255440, 153524353, 184762815],[3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 2231772, 2623556, 2200470, 4484531, 4484531, 4484531, 2078877, 4484531, 4484531, 4484531, 1987883, 4484531, 5479254, 3244558, 3235674, 2513924, 2058869]⟩]
private theorem success : checkAll pk2_21_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_0_0 lg mn ≤ 104019447721035461 := by decide +kernel
theorem cert : Cert pk2_21_5_0_0 ![5000000000000,1490000000000,0,0] 104019447721035461 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_0_0 104019447721035461 ≤ 106295090793570204 := by decide +kernel
end pk2_21_5_0_0_v

namespace pk2_21_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1612588863416,21519497288,8731655805,0],
![0,163470224893,0,0],
![0,0,0,0],
![0,0,0,1047381753],
![0,3623267122,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,119997748],
![0,81618870168,513886030,1424559805],
![7574981090332,320387136704,86727271335,0],
![88755772860,0,0,0],
![41112598673343,688265730757,55257744272,0],
![39148176997450,239438351399,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![998784579219,99780098651,19155999551,608593887]
  | some i => match i.val with
    | 1 => ![379917954011,95436492389,13952204051,451680044]
    | 3 => ![375235368612,95436492389,13952204051,457173446]
    | 4 => ![375235368612,95436492389,13952204051,457173446]
    | 5 => ![943316139880,97930859511,18092156169,646183469]
    | 7 => ![1184147842608,99012624735,18714480581,623955207]
    | 9 => ![955009734599,98320748617,18316427671,637804475]
    | 10 => ![1413858824829,99556316787,19027253251,613073111]
    | 12 => ![978219304599,99196538317,18761571387,622316907]
    | 13 => ![1064393732599,102180958248,20414337073,575972875]
    | 15 => ![1766853879249,97304170499,17689306039,661033763]
    | 16 => ![2422107914599,126910322632,30258535603,548721521]
    | 17 => ![1354943569929,97933880967,18093869451,645547743]
    | 18 => ![1319243726949,97439192895,17789564643,656793555]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 131882852, 131882852, 124636542, 65709527, 65709527, 65709527, 131882852, 65709527, 65709527, 65709527, 129133695, 65560191, 54194227, 113911845, 113911845, 151744844, 183535855],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 2954538, 2954538, 3140945, 6127106, 6127106, 6127106, 2954538, 6127106, 6127106, 6127106, 3014949, 6140670, 7475964, 3449966, 3449966, 2543577, 2073698]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 131882852, 131882852, 124636542, 65569433, 65569433, 65569433, 129133695, 65569433, 65569433, 65569433, 131882852, 65560191, 54078683, 113911845, 113911845, 151730904, 183535855],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 2954538, 2954538, 3140945, 6139831, 6139831, 6139831, 3014949, 6139831, 6139831, 6139831, 2954538, 6140670, 7492467, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 131882852, 131882852, 124636542, 65569433, 65569433, 65569433, 131882852, 65569433, 65569433, 65569433, 131882852, 65560191, 54078683, 113911845, 113911845, 151730904, 183535855],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 2954538, 2954538, 3140945, 6139831, 6139831, 6139831, 2954538, 6139831, 6139831, 6139831, 2954538, 6140670, 7492467, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 155952342, 155952342, 147383532, 76469153, 76469153, 76469153, 155952342, 76469153, 76469153, 76469153, 155952342, 76469153, 63068276, 117064071, 117064071, 152815457, 184277835],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 2473464, 2473464, 2616252, 5241507, 5241507, 5241507, 2473464, 5241507, 5241507, 5241507, 2473464, 5241507, 6396662, 3353103, 3353103, 2525736, 2064730]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 159570507, 159570507, 150802896, 83674505, 83674505, 83674505, 129133695, 83674505, 83674505, 83674505, 159570507, 79323996, 69010923, 118120608, 118120608, 153532410, 184768327],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2413172, 2413172, 2559273, 4774505, 4774505, 4774505, 3014949, 4774505, 4774505, 4774505, 2413172, 5043899, 5827253, 3323502, 3323502, 2513789, 2058802]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 157256246, 157256246, 148615793, 76819004, 76819004, 76819004, 157256246, 76819004, 76819004, 76819004, 157256246, 76819004, 63356817, 117444823, 117444823, 152850268, 184301651],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 2451736, 2451736, 2595718, 5217290, 5217290, 5217290, 2451736, 5217290, 5217290, 5217290, 2451736, 5217290, 6367020, 3342436, 3342436, 2525156, 2064442]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 161388953, 129133695, 129133695, 85940790, 85940790, 85940790, 146945235, 85940790, 85940790, 85940790, 161388953, 80227963, 74679158, 118651611, 118651611, 154216257, 185236170],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2382870, 3014949, 3014949, 4639631, 4639631, 4639631, 2623556, 4639631, 4639631, 4639631, 2382870, 4981328, 5366268, 3308625, 3308625, 2502394, 2053148]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 159844291, 159844291, 151061637, 77513403, 77513403, 77513403, 146945235, 77513403, 77513403, 77513403, 129133695, 77513403, 63929526, 118300244, 118300244, 152919363, 184348921],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2408610, 2408610, 2554962, 5169225, 5169225, 5169225, 2623556, 5169225, 5169225, 5169225, 3014949, 5169225, 6308187, 3318469, 3318469, 2524005, 2063871]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 169453392, 169453392, 160142766, 80091622, 80091622, 80091622, 146945235, 80091622, 80091622, 80091622, 146945235, 80091622, 66055924, 119573158, 120608356, 153175903, 184524429],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2248487, 2248487, 2403636, 4990765, 4990765, 4990765, 2623556, 4990765, 4990765, 4990765, 2623556, 4990765, 6095645, 3282806, 3253803, 2519730, 2061750]⟩,
⟨42118,97303311373,8194164271,0,0,0,0,[102844749, 102844749, 102844749, 102844749, 102844749, 102844749, 102844749, 102844749, 153610189, 153610189, 145170069, 81798539, 81798539, 81798539, 153610189, 81798539, 81798539, 81798539, 153610189, 76361063, 83389495, 116451959, 116451959, 155267119, 185955101],[3843215, 3843215, 3843215, 3843215, 3843215, 3843215, 3843215, 3843215, 2512493, 2512493, 2662564, 4886149, 4886149, 4886149, 2512493, 4886149, 4886149, 4886149, 2512493, 5248988, 4791466, 3370253, 3370253, 2484883, 2044459]⟩,
⟨0,126909537702,0,0,0,0,0,[175921663, 175921663, 175921663, 175921663, 175921663, 175921663, 175921663, 175921663, 129133695, 129133695, 129133695, 120712561, 120712561, 120712561, 146945235, 120712561, 120712561, 120712561, 146945235, 112688316, 99558225, 130809598, 130809598, 157217802, 187289631],[2165721, 2165721, 2165721, 2165721, 2165721, 2165721, 2165721, 2165721, 3014949, 3014949, 3014949, 3250883, 3250883, 3250883, 2623556, 3250883, 3250883, 3250883, 2623556, 3492535, 3982236, 2978122, 2978122, 2452377, 2028330]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 155962303, 155962303, 147392945, 83051057, 83051057, 83051057, 115173298, 83051057, 83051057, 83051057, 129133695, 77530322, 73225394, 117066980, 117066980, 154040867, 185116180],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 2473298, 2473298, 2616096, 4811608, 4811608, 4811608, 3406077, 4811608, 4811608, 4811608, 3014949, 5168054, 5482069, 3353022, 3353022, 2505317, 2054598]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 146945235, 146945235, 145720941, 82108937, 82108937, 82108937, 129133695, 82108937, 82108937, 82108937, 154193089, 76650828, 72344480, 116583840, 116583840, 153934589, 185043471],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 2623556, 2623556, 2650459, 4867676, 4867676, 4867676, 3014949, 4867676, 4867676, 4867676, 2502780, 5228931, 5552239, 3366558, 3366558, 2507088, 2055477]⟩,
⟨52591,99779287367,16691622650,0,0,0,0,[111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 162137478, 146945235, 153228825, 78128688, 78128688, 78128688, 162137478, 78128688, 78128688, 78128688, 162137478, 78128688, 64436985, 118807930, 118870187, 152980586, 184390805],[3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 2370397, 2623556, 2518848, 5126636, 5126636, 5126636, 2370397, 5126636, 5126636, 5126636, 2370397, 5126636, 6256056, 3304245, 3302501, 2522985, 2063365]⟩]
private theorem success : checkAll pk2_21_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_4_0 lg mn ≤ 97570923051095761 := by decide +kernel
theorem cert : Cert pk2_21_5_4_0 ![5000000000000,1490000000000,0,0] 97570923051095761 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_4_0 97570923051095761 ≤ 99846566123630504 := by decide +kernel
end pk2_21_5_4_0_v

namespace pk2_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1204359363448,20739559481,5368559976,324031346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![465440624400,18559450483,9125180396,0],
![0,0,0,0],
![0,0,0,0],
![0,77777287627,0,943776641],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8805534598,0,258479481],
![0,0,0,0],
![0,439881943970,14579903592,613737244],
![6637350673965,0,61104397549,1085021313],
![40299213726966,0,0,0],
![0,949045057133,60183893502,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2978084804139,142830571354,28641852584,395141543]
  | some i => match i.val with
    | 1 => ![379917954011,113882765403,9823266326,451680741]
    | 3 => ![375235384582,113882765403,9823266326,457173569]
    | 4 => ![375235384582,113882765403,9823266326,457173569]
    | 5 => ![2475287326119,134841951802,23806180142,483519615]
    | 7 => ![2629926517809,136737481065,25293427967,450938687]
    | 9 => ![2473890948249,134824936310,25430284792,483814767]
    | 10 => ![2692105969058,137825673999,25891440922,440973523]
    | 12 => ![2450175539058,134535823917,25261055318,488826675]
    | 13 => ![2709564732429,138131224780,26059350922,438175599]
    | 15 => ![5217439568259,132422180869,21588602862,550916302]
    | 16 => ![6580111564058,311074493224,72786337217,316372939]
    | 17 => ![4155748649949,136130941484,24823104862,461173547]
    | 18 => ![4064585027319,135885175571,24629215572,465434159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 114611824, 114611824, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 103628210, 103628226, 145831568, 177983010],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 3425612, 3425612, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3810075, 3810074, 2648028, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 114349997, 114349997, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 3434721, 3434721, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 114349997, 114349997, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 3434721, 3434721, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,134841161443,6214528462,0,0,0,0,[138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 164433450, 164433450, 146945235, 101954590, 101954590, 101954590, 164433450, 101954590, 101954590, 101954590, 146945235, 95177262, 72563978, 112555002, 112555017, 148484094, 179807231],[2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2332138, 2332138, 2623556, 3880869, 3880869, 3880869, 2332138, 3880869, 3880869, 3880869, 2623556, 4167551, 5534755, 3497173, 3497173, 2597913, 2118761]⟩,
⟨50434,136736689061,5020191132,0,0,0,0,[147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 173080239, 173080239, 173080239, 106559072, 106559072, 106559072, 173080239, 106559072, 106559072, 106559072, 173080239, 99475666, 76379780, 114096191, 114096207, 148944453, 180122178],[2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2200062, 2200062, 2200062, 3705786, 3705786, 3705786, 2200062, 3705786, 3705786, 3705786, 2200062, 3985728, 5247693, 3443552, 3443551, 2590242, 2114955]⟩,
⟨53259,134824139692,7560709454,0,0,0,0,[138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 164355374, 164355374, 164355374, 106982779, 106982779, 106982779, 164355374, 106982779, 106982779, 106982779, 164355374, 99871207, 72529524, 114238012, 114238027, 148479937, 179804387],[2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2333439, 2333439, 2333439, 3691044, 3691044, 3691044, 2333439, 3691044, 3691044, 3691044, 2333439, 3968996, 5537499, 3438618, 3438617, 2597982, 2118795]⟩,
⟨49792,137824887298,5236392059,0,0,0,0,[150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 176557061, 170456466, 170456466, 108410507, 108410507, 108410507, 170456466, 108410507, 108410507, 108410507, 170456466, 101204028, 77914091, 114715894, 114715909, 149129560, 180248817],[2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2158042, 2231772, 2231772, 3641370, 3641370, 3641370, 2231772, 3641370, 3641370, 3641370, 2231772, 3912618, 5141490, 3421991, 3421990, 2587157, 2113424]⟩,
⟨56174,134535034378,11444152493,0,0,0,0,[137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 163029295, 163029295, 163029295, 106458849, 106458849, 106458849, 163029295, 106458849, 106458849, 106458849, 163029295, 99382104, 71944329, 114018983, 114062660, 148409336, 179756087],[2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2355536, 2355536, 2355536, 3709273, 3709273, 3709273, 2355536, 3709273, 3709273, 3709273, 2355536, 3989686, 5584114, 3446238, 3444718, 2599159, 2119379]⟩,
⟨60565,138130430635,12639526110,0,0,0,0,[151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 177533280, 177533280, 177533280, 108930351, 108930351, 108930351, 170456466, 108930351, 108930351, 108930351, 177533280, 101689316, 78344893, 114889894, 114889909, 149181535, 180284374],[2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2146243, 2146243, 2146243, 3623283, 3623283, 3623283, 2231772, 3623283, 3623283, 3623283, 2146243, 3892090, 5111671, 3415937, 3415937, 2586291, 2112994]⟩,
⟨24463,132421388357,1202578793,0,0,0,0,[125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 170456466, 178568400, 168756950, 95089026, 95089026, 95089026, 178568400, 95089026, 95089026, 95089026, 170456466, 88768079, 140228005, 110256994, 110257010, 156647448, 185090540],[3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 2231772, 2133733, 2260092, 4171283, 4171283, 4171283, 2133733, 4171283, 4171283, 4171283, 2231772, 4487525, 2771161, 3577126, 3577126, 2461881, 2054908]⟩,
⟨0,311073712881,0,0,0,0,0,[327800809, 327800809, 327800809, 327800809, 250671239, 250671239, 327800809, 327800809, 202924353, 250671239, 250671239, 253595944, 253595944, 202924353, 170456466, 250671239, 253595944, 202924353, 250671239, 202924353, 173852635, 163311641, 163311657, 160704105, 188167362],[1050459, 1050459, 1050459, 1050459, 1445925, 1445925, 1050459, 1050459, 1839373, 1445925, 1445925, 1430929, 1430929, 1839373, 2231772, 1445925, 1430929, 1839373, 1445925, 1839373, 2190727, 2350831, 2350831, 2394282, 2017722]⟩,
⟨42357,136130143976,3228760714,0,0,0,0,[144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 197373644, 197373644, 186528939, 105102964, 105102964, 105102964, 197373644, 105102964, 105102964, 105102964, 197373644, 98116351, 114030232, 113608810, 113608825, 153486807, 183229759],[2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 1906458, 1906458, 2037524, 3756447, 3756447, 3756447, 1906458, 3756447, 3756447, 3756447, 1906458, 4043227, 3445847, 3460509, 3460508, 2514549, 2077397]⟩,
⟨35161,135884383781,2304731396,0,0,0,0,[143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 170456466, 146945235, 185463614, 104502688, 104502688, 104502688, 129133695, 104502688, 104502688, 104502688, 196246382, 97555978, 111780723, 113407888, 113407904, 153215414, 183044090],[2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2231772, 2623556, 2050399, 3777332, 3777332, 3777332, 3014949, 3777332, 3777332, 3777332, 1920081, 4066931, 3524112, 3467500, 3467499, 2519072, 2079641]⟩,
⟨66735,142829780352,17985204334,0,0,0,0,[166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 192547826, 192547826, 192547826, 116925713, 116925713, 116925713, 192547826, 116925713, 116925713, 116925713, 146945235, 109153195, 84970767, 117566061, 117566077, 149980916, 180831258],[2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 1964781, 1964781, 1964781, 3356979, 3356979, 3356979, 1964781, 3356979, 3356979, 3356979, 2623556, 3615530, 4697360, 3339039, 3339038, 2572970, 2106385]⟩]
private theorem success : checkAll pk2_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_16_0_0 lg mn ≤ 120603900434271110 := by decide +kernel
theorem cert : Cert pk2_24_16_0_0 ![5000000000000,1490000000000,0,0] 120603900434271110 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_16_0_0 120603900434271110 ≤ 123026179271206973 := by decide +kernel
end pk2_24_16_0_0_v

namespace pk2_24_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1204359363448,20739559481,5368559975,340505104],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11475771861,6039534895,0],
![0,0,0,26217334],
![0,0,0,0],
![0,32283678048,0,1160003393],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5960530594,0,297216411],
![0,0,0,0],
![0,284578399699,13955897962,2094142718],
![5785555588244,211878355219,49696438701,0],
![41616449437086,0,0,0],
![0,708374127478,59884650067,0],
![38408058643611,239518410913,15416853413,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2978084804140,142830571354,28641852591,395141543]
  | some i => match i.val with
    | 1 => ![379917954012,113882765402,9823265980,451680681]
    | 3 => ![375235385294,113882765402,9823265980,457173444]
    | 4 => ![375235385294,113882765402,9823265980,457173444]
    | 5 => ![2475287326120,134841951802,23806180216,485413861]
    | 7 => ![2629926517810,136737481065,25293427601,450938693]
    | 9 => ![2473890948250,134824936310,25430284866,485726173]
    | 10 => ![2692105969059,137825673999,25891441033,440973523]
    | 12 => ![2450175539059,134535823917,25261055329,491029471]
    | 13 => ![2709564732430,138131224780,26059350996,438175599]
    | 15 => ![5217439568260,132422180869,21588602936,536010059]
    | 16 => ![6046914559930,282123772434,79205845724,316372939]
    | 17 => ![4155748649950,136130940261,24823104936,461173547]
    | 18 => ![4064585027320,135885175571,24629215646,465434159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88586291, 88586291, 88586291, 65731714, 65731714, 65731714, 88586291, 65731714, 65731714, 65731714, 88586291, 61362265, 39092859, 87962293, 87962308, 145831568, 177983010],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4496713, 4496713, 4496713, 6125091, 6125091, 6125091, 4496713, 6125091, 6125091, 6125091, 4496713, 6576939, 10435105, 4528250, 4528249, 2648028, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 65731714, 65731714, 65731714, 88324464, 65731714, 65731714, 65731714, 88324464, 61362265, 38977316, 87906405, 87962308, 145817628, 177983010],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 6125091, 6125091, 6125091, 4509945, 6125091, 6125091, 6125091, 4509945, 6576939, 10467688, 4531074, 4528249, 2648334, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 65731714, 65731714, 65731714, 88324464, 65731714, 65731714, 65731714, 88324464, 61362265, 38977316, 87906405, 87962308, 145817628, 177983010],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 6125091, 6125091, 6125091, 4509945, 6125091, 6125091, 6125091, 4509945, 6576939, 10467688, 4531074, 4528249, 2648334, 2140808]⟩,
⟨51339,134841161443,6214528462,0,0,0,0,[138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 92401540, 92401540, 92401540, 138407917, 92401540, 92401540, 92401540, 115173298, 86259241, 61078990, 96889085, 96889100, 148484094, 179807231],[2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 4303888, 4303888, 4303888, 2811156, 4303888, 4303888, 4303888, 3406077, 4620679, 6609619, 4095141, 4095140, 2597913, 2118761]⟩,
⟨50434,136736689061,5020191132,0,0,0,0,[147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 97006022, 97006022, 97006022, 147054706, 97006022, 97006022, 97006022, 115173298, 90557645, 64894792, 98430274, 98430289, 148944453, 180122178],[2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 4090194, 4090194, 4090194, 2621732, 4090194, 4090194, 4090194, 3406077, 4397080, 6209026, 4029948, 4029947, 2590242, 2114955]⟩,
⟨53259,134824139692,7560709454,0,0,0,0,[138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 93189636, 93189636, 93189636, 138329841, 93189636, 93189636, 93189636, 138329841, 90953186, 61044536, 98572095, 98572110, 148479937, 179804387],[2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 4264058, 4264058, 4264058, 2812872, 4264058, 4264058, 4264058, 2812872, 4377089, 6613593, 4023949, 4023948, 2597982, 2118795]⟩,
⟨49792,137824887298,5236392059,0,0,0,0,[150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 98857457, 98857457, 98857457, 150531528, 98857457, 98857457, 98857457, 129133695, 92286008, 66429103, 99049977, 99049992, 149129560, 180248817],[2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 4011878, 4011878, 4011878, 2563795, 4011878, 4011878, 4011878, 3014949, 4309727, 6061750, 4003735, 4003734, 2587157, 2113424]⟩,
⟨56174,134535034378,11444152493,0,0,0,0,[137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 92216916, 92216916, 92216916, 137003762, 92216916, 92216916, 92216916, 137003762, 90464084, 60459341, 98297178, 98396743, 148409336, 179756087],[2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 4313219, 4313219, 4313219, 2842011, 4313219, 4313219, 4313219, 2842011, 4401808, 6681104, 4035578, 4031366, 2599159, 2119379]⟩,
⟨60565,138130430635,12639526110,0,0,0,0,[151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 99377301, 99377301, 99377301, 151507747, 99377301, 99377301, 99377301, 146945235, 92771296, 66859905, 99223977, 99223992, 149181535, 180284374],[2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 3989889, 3989889, 3989889, 2547528, 3989889, 3989889, 3989889, 2623556, 4285201, 6022622, 3996374, 3996374, 2586291, 2112994]⟩,
⟨24463,132421388357,1202578793,0,0,0,0,[125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 160628601, 160628601, 151802854, 83185592, 83185592, 83185592, 160628601, 83185592, 83185592, 83185592, 146945235, 79850059, 128743017, 94591077, 94591093, 156647448, 185090540],[3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 2395541, 2395541, 2542610, 4803601, 4803601, 4803601, 2395541, 4803601, 4803601, 4803601, 2623556, 5007486, 3025894, 4193228, 4193227, 2461881, 2054908]⟩,
⟨0,282122986100,0,0,0,0,0,[327800809, 327800809, 327800809, 327800809, 327800809, 327800809, 202924353, 327800809, 250671239, 250671239, 327800809, 202924353, 250671239, 263917534, 170456466, 263917534, 263917534, 250671239, 202924353, 170456466, 149210739, 141225890, 154298080, 159116785, 187081421],[1050459, 1050459, 1050459, 1050459, 1050459, 1050459, 1839373, 1050459, 1445925, 1445925, 1050459, 1839373, 1445925, 1378007, 2231772, 1378007, 1378007, 1445925, 1839373, 2231772, 2585804, 2749234, 2501030, 2420733, 2030847]⟩,
⟨42357,136130143976,3228760714,0,0,0,0,[144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 179433845, 179433845, 169574842, 95549914, 95549914, 95549914, 179433845, 95549914, 95549914, 95549914, 179433845, 89198330, 102545244, 97942893, 97942908, 153486807, 183229759],[2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2123274, 2123274, 2246463, 4151788, 4151788, 4151788, 2123274, 4151788, 4151788, 4151788, 2123274, 4465780, 3855884, 4050564, 4050564, 2514549, 2077397]⟩,
⟨35161,135884383781,2304731396,0,0,0,0,[143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 178306583, 170456466, 168509518, 94949638, 94949638, 94949638, 115173298, 94949638, 94949638, 94949638, 178306583, 88637957, 100295735, 97741971, 97741987, 153215414, 183044090],[2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2136897, 2231772, 2264215, 4177180, 4177180, 4177180, 3406077, 4177180, 4177180, 4177180, 2136897, 4494101, 3951039, 4059063, 4059063, 2519072, 2079641]⟩,
⟨66735,142829780352,17985204334,0,0,0,0,[166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 107372663, 107372663, 107372663, 146945235, 107372663, 107372663, 107372663, 129133695, 100235174, 73485779, 101900144, 101900160, 149980916, 180831258],[2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 3677479, 3677479, 3677479, 2623556, 3677479, 3677479, 3677479, 3014949, 3953601, 5461328, 3883172, 3883171, 2572970, 2106385]⟩]
private theorem success : checkAll pk2_24_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_24_8_0 lg mn ≤ 117783404687929633 := by decide +kernel
theorem cert : Cert pk2_24_24_8_0 ![5000000000000,1490000000000,0,0] 117783404687929633 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_24_8_0 117783404687929633 ≤ 120205683524865496 := by decide +kernel
end pk2_24_24_8_0_v

namespace pk2_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1204359363448,20739559481,5368559975,337648014],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![8287351141,15298905077,7704889075,0],
![0,0,0,24811954],
![0,58356728022,0,0],
![0,0,0,1016718797],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7564436997,0,0],
![0,0,0,274480662],
![101667768216,228143487193,70921774005,1046692830],
![6641314011986,239868161971,0,786227948],
![203063893711,0,0,0],
![42434000541438,690467006536,56656169884,0],
![39148176997450,239438351399,14708102573,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2978084804138,142830571354,28641852833,395141543]
  | some i => match i.val with
    | 1 => ![379917954010,113882934044,9823265902,451680861]
    | 3 => ![375235373651,113882934044,9823265902,457173504]
    | 4 => ![375235373651,113882934044,9823265902,457173504]
    | 5 => ![2475287326118,134841951802,23806179933,484965935]
    | 7 => ![2629926517808,136737481065,25293427488,450938687]
    | 9 => ![2473890948248,134824936310,25430284709,485278247]
    | 10 => ![2692105969058,137825673999,25891440955,440973523]
    | 12 => ![2450175539058,134535823917,25261055428,490581545]
    | 13 => ![2709564732428,138131224780,26059350713,438175599]
    | 15 => ![5217439571311,132422204290,21588602863,536010059]
    | 16 => ![6540608159058,308929598263,73261943845,316372939]
    | 17 => ![4155748649948,136130937545,24823104653,461173547]
    | 18 => ![4064585027318,135885175571,24629215888,465434159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 89049686, 89049686, 89049686, 70887592, 70887592, 70887592, 89049686, 70887592, 70887592, 70887592, 89049686, 66175411, 41806058, 97221142, 97221142, 151744844, 183535855],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4473292, 4473292, 4473292, 5668289, 5668289, 5668289, 4473292, 5668289, 5668289, 5668289, 4473292, 6084792, 9747562, 4081095, 4081095, 2543577, 2073698]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88787859, 88787859, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 97166528, 97221142, 151730904, 183535855],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4486525, 4486525, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4083405, 4081095, 2543809, 2073698]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88787859, 88787859, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 97166528, 97221142, 151730904, 183535855],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4486525, 4486525, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4083405, 4081095, 2543809, 2073698]⟩,
⟨51339,134841161443,6214528462,0,0,0,0,[138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138871312, 138871312, 138871312, 97557418, 97557418, 97557418, 115173298, 97557418, 97557418, 97557418, 138871312, 91072388, 63792190, 106147934, 106147934, 154397370, 185360076],[2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2800973, 2800973, 2800973, 4066870, 4066870, 4066870, 3406077, 4066870, 4066870, 4066870, 2800973, 4371064, 6322295, 3720090, 3720090, 2499376, 2051651]⟩,
⟨50434,136736689061,5020191132,0,0,0,0,[147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147518101, 147518101, 147518101, 102161900, 102161900, 102161900, 147518101, 102161900, 102161900, 102161900, 147518101, 95370791, 67607991, 107689123, 107689123, 154857729, 185675023],[2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2614010, 2614010, 2614010, 3872100, 3872100, 3872100, 2614010, 3872100, 3872100, 3872100, 2614010, 4159365, 5954676, 3666469, 3666469, 2491705, 2047844]⟩,
⟨53259,134824139692,7560709454,0,0,0,0,[138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138793236, 138793236, 138793236, 102585607, 102585607, 102585607, 138793236, 102585607, 102585607, 102585607, 138793236, 95766332, 63757735, 107597097, 107830944, 154393213, 185357232],[2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2802689, 2802689, 2802689, 3854177, 3854177, 3854177, 2802689, 3854177, 3854177, 3854177, 2802689, 4142633, 6325834, 3669670, 3661534, 2499445, 2051685]⟩,
⟨49792,137824887298,5236392059,0,0,0,0,[150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150994923, 150994923, 150994923, 104013335, 104013335, 104013335, 150994923, 104013335, 104013335, 104013335, 150994923, 97099154, 69142302, 108308826, 108308826, 155042836, 185801662],[2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2556073, 2556073, 2556073, 3794358, 3794358, 3794358, 2556073, 3794358, 3794358, 3794358, 2556073, 4086255, 5815320, 3644908, 3644908, 2488620, 2046314]⟩,
⟨56174,134535034378,11444152493,0,0,0,0,[137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137467157, 137467157, 137467157, 102061677, 102061677, 102061677, 137467157, 102061677, 102061677, 102061677, 137467157, 95277230, 63172541, 107320492, 107655577, 154322612, 185308932],[2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2831828, 2831828, 2831828, 3876339, 3876339, 3876339, 2831828, 3876339, 3876339, 3876339, 2831828, 4163322, 6385951, 3679294, 3667636, 2500622, 2052269]⟩,
⟨60565,138130430635,12639526110,0,0,0,0,[151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151971142, 151971142, 151971142, 104533179, 104533179, 104533179, 151971142, 104533179, 104533179, 104533179, 151971142, 97584442, 69573105, 108482826, 108482826, 155094811, 185837219],[2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2539806, 2539806, 2539806, 3776271, 3776271, 3776271, 2539806, 3776271, 3776271, 3776271, 2539806, 4065727, 5776192, 3638854, 3638854, 2487754, 2045884]⟩,
⟨24463,132421388357,1202578793,0,0,0,0,[125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 170310893, 170310893, 160953151, 90691854, 90691854, 90691854, 170310893, 90691854, 90691854, 90691854, 146945235, 84663205, 131456217, 103849926, 103849926, 162560724, 190643385],[3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 2234198, 2234198, 2390132, 4390297, 4390297, 4390297, 2234198, 4390297, 4390297, 4390297, 2623556, 4715664, 2963913, 3800696, 3800696, 2363344, 1987798]⟩,
⟨0,308928817920,0,0,0,0,0,[327800809, 327800809, 250671239, 250671239, 250671239, 202924353, 327800809, 202924353, 250671239, 327800809, 250671239, 250671239, 202924353, 250671239, 202924353, 250671239, 250671239, 202924353, 202924353, 202924353, 164106081, 155029007, 157397430, 166499780, 193639752],[1050459, 1050459, 1445925, 1445925, 1445925, 1839373, 1050459, 1839373, 1445925, 1050459, 1445925, 1445925, 1839373, 1445925, 1839373, 1445925, 1445925, 1839373, 1839373, 1839373, 2337593, 2488851, 2449384, 2297705, 1951584]⟩,
⟨42357,136130143976,3228760714,0,0,0,0,[144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 189116137, 189116137, 178725140, 100705792, 100705792, 100705792, 189116137, 100705792, 100705792, 100705792, 189116137, 94011476, 105258443, 107201742, 107201742, 159400083, 188782604],[2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2006256, 2006256, 2131839, 3933693, 3933693, 3933693, 2006256, 3933693, 3933693, 3933693, 2006256, 4222521, 3751038, 3683426, 3683426, 2416012, 2010287]⟩,
⟨35161,135884383781,2304731396,0,0,0,0,[143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 170456466, 146945235, 177659816, 100105516, 100105516, 100105516, 115173298, 100105516, 100105516, 100105516, 146945235, 93451103, 103008935, 107000821, 107000821, 159128690, 188596935],[2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2231772, 2623556, 2144714, 3959085, 3959085, 3959085, 3406077, 3959085, 3959085, 3959085, 2623556, 4250843, 3836270, 3690416, 3690416, 2420535, 2012531]⟩,
⟨66735,142829780352,17985204334,0,0,0,0,[166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166985688, 166985688, 166985688, 112528541, 112528541, 112528541, 166985688, 112528541, 112528541, 112528541, 166985688, 105048320, 76198978, 111158994, 111158994, 155894192, 186384103],[2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2289608, 2289608, 2289608, 3498094, 3498094, 3498094, 2289608, 3498094, 3498094, 3498094, 2289608, 3758348, 5260208, 3545744, 3545744, 2474433, 2039274]⟩]
private theorem success : checkAll pk2_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_0_0 lg mn ≤ 121044163090872688 := by decide +kernel
theorem cert : Cert pk2_24_8_0_0 ![5000000000000,1490000000000,0,0] 121044163090872688 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_0_0 121044163090872688 ≤ 123466441927808551 := by decide +kernel
end pk2_24_8_0_0_v

namespace pk2_24_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1204359363448,20739559481,5368559975,340505104],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11475771861,6039534895,26217334],
![0,32283678048,0,0],
![0,0,0,0],
![0,0,0,1160003393],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5960530594,0,297216411],
![0,0,0,0],
![0,1429556715147,13955897962,1099948894],
![6024002462264,0,50445684309,956326729],
![43345917861666,0,0,0],
![0,0,64788818359,0],
![39141097520010,0,14714272013,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2978084804140,142830571354,28641852832,395141543]
  | some i => match i.val with
    | 1 => ![379917954012,113882692189,9823265980,451680211]
    | 3 => ![375235385294,113882692189,9823265980,457173558]
    | 4 => ![375235385294,113882692189,9823265980,457173558]
    | 5 => ![2475287326120,134841951802,23806179932,485413861]
    | 7 => ![2629926517810,136737481065,25293427488,450938693]
    | 9 => ![2473890948250,134824936310,25430284621,485726173]
    | 10 => ![2692105969060,137825673999,25891441033,440973523]
    | 12 => ![2450175539060,134535823917,25261055427,491029471]
    | 13 => ![2709564732430,138131224780,26059350712,438175599]
    | 15 => ![5217439568260,132422180869,21588602862,536010059]
    | 16 => ![5987014497060,284492248865,79927023907,248699883]
    | 17 => ![4155748649950,136130940261,24823104652,461173547]
    | 18 => ![3837733247470,135885175571,24629215887,465434159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88586291, 88586291, 88586291, 65731714, 65731714, 65731714, 88586291, 65731714, 65731714, 65731714, 88586291, 61362265, 39092859, 88738711, 88738711, 151690028, 183483935],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4496713, 4496713, 4496713, 6125091, 6125091, 6125091, 4496713, 6125091, 6125091, 6125091, 4496713, 6576939, 10435105, 4489009, 4489009, 2544490, 2074325]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 65731714, 65731714, 65731714, 88324464, 65731714, 65731714, 65731714, 88324464, 61362265, 38977316, 88684097, 88738711, 151676088, 183483935],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 6125091, 6125091, 6125091, 4509945, 6125091, 6125091, 6125091, 4509945, 6576939, 10467688, 4491769, 4489009, 2544723, 2074325]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 65731714, 65731714, 65731714, 88324464, 65731714, 65731714, 65731714, 88324464, 61362265, 38977316, 88684097, 88738711, 151676088, 183483935],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 6125091, 6125091, 6125091, 4509945, 6125091, 6125091, 6125091, 4509945, 6576939, 10467688, 4491769, 4489009, 2544723, 2074325]⟩,
⟨51339,134841161443,6214528462,0,0,0,0,[138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 92401540, 92401540, 92401540, 129133695, 92401540, 92401540, 92401540, 138407917, 86259241, 61078990, 97665503, 97665503, 154342554, 185308156],[2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 4303888, 4303888, 4303888, 3014949, 4303888, 4303888, 4303888, 2811156, 4620679, 6609619, 4062298, 4062298, 2500289, 2052278]⟩,
⟨50434,136736689061,5020191132,0,0,0,0,[147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 97006022, 97006022, 97006022, 147054706, 97006022, 97006022, 97006022, 146945235, 90557645, 64894792, 99206692, 99206692, 154802913, 185623103],[2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 4090194, 4090194, 4090194, 2621732, 4090194, 4090194, 4090194, 2623556, 4397080, 6209026, 3997106, 3997106, 2492618, 2048472]⟩,
⟨53259,134824139692,7560709454,0,0,0,0,[138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 93189636, 93189636, 93189636, 138329841, 93189636, 93189636, 93189636, 129133695, 90953186, 61044536, 99114666, 99348513, 154338397, 185305312],[2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 4264058, 4264058, 4264058, 2812872, 4264058, 4264058, 4264058, 3014949, 4377089, 6613593, 4000998, 3991106, 2500359, 2052312]⟩,
⟨49792,137824887298,5236392059,0,0,0,0,[150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 98857457, 98857457, 98857457, 150531528, 98857457, 98857457, 98857457, 129133695, 92286008, 66429103, 99826395, 99826395, 154988020, 185749742],[2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 4011878, 4011878, 4011878, 2563795, 4011878, 4011878, 4011878, 3014949, 4309727, 6061750, 3970892, 3970892, 2489534, 2046941]⟩,
⟨56174,134535034378,11444152493,0,0,0,0,[137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 92216916, 92216916, 92216916, 137003762, 92216916, 92216916, 92216916, 137003762, 90464084, 60459341, 98838061, 99173146, 154267796, 185257012],[2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 4313219, 4313219, 4313219, 2842011, 4313219, 4313219, 4313219, 2842011, 4401808, 6681104, 4012699, 3998525, 2501535, 2052896]⟩,
⟨60565,138130430635,12639526110,0,0,0,0,[151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 99377301, 99377301, 99377301, 151507747, 99377301, 99377301, 99377301, 115173298, 92771296, 66859905, 100000395, 100000395, 155039995, 185785299],[2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 3989889, 3989889, 3989889, 2547528, 3989889, 3989889, 3989889, 3406077, 4285201, 6022622, 3963532, 3963532, 2488667, 2046511]⟩,
⟨24463,132421388357,1202578793,0,0,0,0,[125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 160628601, 160628601, 151802854, 83185592, 83185592, 83185592, 160628601, 83185592, 83185592, 83185592, 160628601, 79850059, 128743017, 95367495, 95367495, 162505908, 190591465],[3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 2395541, 2395541, 2542610, 4803601, 4803601, 4803601, 2395541, 4803601, 4803601, 4803601, 2395541, 5007486, 3025894, 4159504, 4159504, 2364258, 1988425]⟩,
⟨0,284491463093,0,0,0,0,0,[327800809, 250671239, 327800809, 327800809, 327800809, 250671239, 250671239, 327800809, 327800809, 250671239, 250671239, 202924353, 202924353, 266150283, 202924353, 266150283, 266150283, 202924353, 170456466, 202924353, 147732671, 140089769, 155821818, 164796923, 192460350],[1050459, 1445925, 1050459, 1050459, 1050459, 1445925, 1445925, 1050459, 1050459, 1445925, 1445925, 1839373, 1839373, 1366559, 1839373, 1366559, 1366559, 1839373, 2231772, 1839373, 2610434, 2774199, 2475639, 2326081, 1965838]⟩,
⟨42357,136130143976,3228760714,0,0,0,0,[144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 179433845, 179433845, 169574842, 95549914, 95549914, 95549914, 179433845, 95549914, 95549914, 95549914, 115173298, 89198330, 102545244, 98719311, 98719311, 159345267, 188730684],[2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2123274, 2123274, 2246463, 4151788, 4151788, 4151788, 2123274, 4151788, 4151788, 4151788, 3406077, 4465780, 3855884, 4017722, 4017722, 2416926, 2010914]⟩,
⟨35161,135884383781,2304731396,0,0,0,0,[143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 178306583, 178306583, 168509518, 94949638, 94949638, 94949638, 129133695, 94949638, 94949638, 94949638, 115173298, 88637957, 94698049, 98518390, 98518390, 158398539, 183483935],[2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2136897, 2136897, 2264215, 4177180, 4177180, 4177180, 3014949, 4177180, 4177180, 4177180, 3406077, 4494101, 4187822, 4026221, 4026221, 2432702, 2074325]⟩,
⟨66735,142829780352,17985204334,0,0,0,0,[166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 157375081, 166522293, 165452645, 107372663, 107372663, 107372663, 166522293, 107372663, 107372663, 107372663, 166522293, 100235174, 73485779, 102676563, 102676563, 155839376, 186332183],[2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2449756, 2297330, 2315154, 3677479, 3677479, 3677479, 2297330, 3677479, 3677479, 3677479, 2297330, 3953601, 5461328, 3850330, 3850330, 2475347, 2039902]⟩]
private theorem success : checkAll pk2_24_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_8_0 lg mn ≤ 119614089561152789 := by decide +kernel
theorem cert : Cert pk2_24_8_8_0 ![5000000000000,1490000000000,0,0] 119614089561152789 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_8_0 119614089561152789 ≤ 122036368398088652 := by decide +kernel
end pk2_24_8_8_0_v

namespace pk2_25_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1204359363448,20739559481,5368559976,324031346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![465440624400,96336738109,9125180396,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,943776641],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,258479481],
![0,8805534598,0,0],
![0,143979634342,7514811148,613737244],
![6637350673965,295902309628,68169489993,1085021313],
![38171647123566,0,0,0],
![0,965038994028,54830986002,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2770361776622,139195226894,26644070121,428431971]
  | some i => match i.val with
    | 1 => ![379917954011,113882685134,9823265889,451680741]
    | 3 => ![375235384582,113882685134,9823265889,457173569]
    | 4 => ![375235384582,113882685134,9823265889,457173569]
    | 5 => ![2475287326119,134841951802,23806180142,483519615]
    | 7 => ![2629926517809,136737481065,25293427550,450938687]
    | 9 => ![2473890948249,134824936310,25430284792,483814767]
    | 10 => ![2692105969059,137825673999,25891440922,440973523]
    | 12 => ![2450175539059,134535823917,25261055318,488826675]
    | 13 => ![2709564732429,138131224780,26059350922,438175599]
    | 15 => ![4331000286969,132422180869,21588602570,550916302]
    | 16 => ![5540250421899,209718632560,62286943577,316372939]
    | 17 => ![3405684616059,136130928089,24823104862,461173547]
    | 18 => ![3325885497832,135885175571,24629215741,465434159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 114611824, 114611824, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 103628210, 103628244, 139497828, 172035335],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 3425612, 3425612, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3810075, 3810073, 2787206, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 114349997, 114349997, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628244, 139483888, 172035335],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 3434721, 3434721, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 114349997, 114349997, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628244, 139483888, 172035335],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 3434721, 3434721, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,134841161443,6214528462,0,0,0,0,[138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 164433450, 164433450, 164433450, 101954590, 101954590, 101954590, 164433450, 101954590, 101954590, 101954590, 146945235, 95177262, 72563978, 112555002, 112555036, 142150354, 173859556],[2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2332138, 2332138, 2332138, 3880869, 3880869, 3880869, 2332138, 3880869, 3880869, 3880869, 2623556, 4167551, 5534755, 3497173, 3497172, 2728919, 2190643]⟩,
⟨50434,136736689061,5020191132,0,0,0,0,[147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 173080239, 173080239, 173080239, 106559072, 106559072, 106559072, 170456466, 106559072, 106559072, 106559072, 170456466, 99475666, 76379780, 114096191, 114096225, 142610713, 174174503],[2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2200062, 2200062, 2200062, 3705786, 3705786, 3705786, 2231772, 3705786, 3705786, 3705786, 2231772, 3985728, 5247693, 3443552, 3443551, 2718803, 2186837]⟩,
⟨53259,134824139692,7560709454,0,0,0,0,[138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 164355374, 164355374, 164355374, 106982779, 106982779, 106982779, 164355374, 106982779, 106982779, 106982779, 164355374, 99871207, 72529524, 114238012, 114238046, 142146197, 173856712],[2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2333439, 2333439, 2333439, 3691044, 3691044, 3691044, 2333439, 3691044, 3691044, 3691044, 2333439, 3968996, 5537499, 3438618, 3438616, 2729011, 2190677]⟩,
⟨49792,137824887298,5236392059,0,0,0,0,[150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 176557061, 176557061, 176557061, 108410507, 108410507, 108410507, 176557061, 108410507, 108410507, 108410507, 176557061, 101204028, 77914091, 114715894, 114715928, 142795820, 174301142],[2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2158042, 2158042, 2158042, 3641370, 3641370, 3641370, 2158042, 3641370, 3641370, 3641370, 2158042, 3912618, 5141490, 3421991, 3421990, 2714736, 2185306]⟩,
⟨56174,134535034378,11444152493,0,0,0,0,[137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 163029295, 163029295, 163029295, 106458849, 106458849, 106458849, 163029295, 106458849, 106458849, 106458849, 115173298, 99382104, 71944329, 114018983, 114062679, 142075596, 173808412],[2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2355536, 2355536, 2355536, 3709273, 3709273, 3709273, 2355536, 3709273, 3709273, 3709273, 3406077, 3989686, 5584114, 3446238, 3444718, 2730562, 2191261]⟩,
⟨60565,138130430635,12639526110,0,0,0,0,[151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 177533280, 177533280, 177533280, 108930351, 108930351, 108930351, 177533280, 108930351, 108930351, 108930351, 177533280, 101689316, 78344893, 114889894, 114889928, 142847795, 174336699],[2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2146243, 2146243, 2146243, 3623283, 3623283, 3623283, 2146243, 3623283, 3623283, 3623283, 2146243, 3892090, 5111671, 3415937, 3415936, 2713594, 2184876]⟩,
⟨24463,132421388357,1202578793,0,0,0,0,[125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 178568400, 178568400, 168756950, 95089026, 95089026, 95089026, 178568400, 95089026, 95089026, 95089026, 170456466, 88768079, 118354654, 110256994, 110257028, 147674789, 177639012],[3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 2133733, 2133733, 2260092, 4171283, 4171283, 4171283, 2133733, 4171283, 4171283, 4171283, 2231772, 4487525, 3316945, 3577126, 3577125, 2611399, 2144966]⟩,
⟨0,209717848519,0,0,0,0,0,[250671239, 309788099, 250671239, 250671239, 250671239, 250671239, 250671239, 309788099, 202924353, 250671239, 327800809, 221090082, 221090082, 221090082, 250671239, 221090082, 221090082, 146945235, 202924353, 206393342, 148193529, 150900430, 152431475, 151274712, 180101843],[1445925, 1142815, 1445925, 1445925, 1445925, 1445925, 1445925, 1142815, 1839373, 1445925, 1050459, 1689682, 1689682, 1689682, 1445925, 1689682, 1689682, 2623556, 1839373, 1810788, 2602755, 2557648, 2532135, 2551411, 2115200]⟩,
⟨42357,136130143976,3228760714,0,0,0,0,[144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 197373644, 197373644, 186528939, 105102964, 105102964, 105102964, 170456466, 105102964, 105102964, 105102964, 197373644, 98116351, 95522011, 113608810, 113608844, 144920135, 175754459],[2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 1906458, 1906458, 2037524, 3756447, 3756447, 3756447, 2231772, 3756447, 3756447, 3756447, 1906458, 4043227, 4152968, 3460509, 3460508, 2668056, 2167742]⟩,
⟨35161,135884383781,2304731396,0,0,0,0,[143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 196246382, 196246382, 170456466, 104502688, 104502688, 104502688, 129133695, 104502688, 104502688, 104502688, 129133695, 97555978, 93552931, 113407888, 113407923, 144682574, 175591935],[2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 1920081, 1920081, 2231772, 3777332, 3777332, 3777332, 3014949, 3777332, 3777332, 3777332, 3014949, 4066931, 4245697, 3467500, 3467498, 2673276, 2169706]⟩,
⟨58839,139194437521,13138167254,0,0,0,0,[154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 180932810, 170456466, 170456466, 110740627, 110740627, 110740627, 180932810, 110740627, 110740627, 110740627, 170456466, 103379256, 79845096, 115495820, 115495855, 143028787, 174460522],[2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2105157, 2231772, 2231772, 3560300, 3560300, 3560300, 2105157, 3560300, 3560300, 3560300, 2231772, 3820605, 5007829, 3397041, 3397040, 2709616, 2183380]⟩]
private theorem success : checkAll pk2_25_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_16_16_0 lg mn ≤ 115052935861040248 := by decide +kernel
theorem cert : Cert pk2_25_16_16_0 ![5000000000000,1490000000000,0,0] 115052935861040248 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_16_16_0 115052935861040248 ≤ 117391069640148259 := by decide +kernel
end pk2_25_16_16_0_v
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

namespace pk2_25_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1204359363448,20739559481,5368559975,337648014],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![8287351141,73655633098,7704889076,10278874],
![0,0,0,0],
![0,0,0,14533080],
![0,0,0,1016718797],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7564436997,0,0],
![0,0,0,274480662],
![101667768216,228143487193,70172528397,1864613889],
![6386292467792,232533278457,0,0],
![40905757438182,0,0,0],
![0,712654027153,49152546886,0],
![38408058643610,239518410913,17963410680,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2770361764791,139195226894,26644070026,428431971]
  | some i => match i.val with
    | 1 => ![379917954011,113882765403,9823265961,451680280]
    | 3 => ![375235373651,113882765403,9823265901,457173444]
    | 4 => ![375235373651,113882765403,9823265901,457173444]
    | 5 => ![2475287326119,134841951802,23806180216,484965935]
    | 7 => ![2629926517809,136737481065,25293427601,450938687]
    | 9 => ![2473890948249,134824936310,25430284866,485278247]
    | 10 => ![2692105969059,137825673999,25891440996,440973541]
    | 12 => ![2450175539059,134535823917,25261055318,490581545]
    | 13 => ![2709564732429,138131224780,26059350996,438175599]
    | 15 => ![4331000286969,132422237665,21588603001,536010059]
    | 16 => ![5605255843553,314639095002,61504300341,316372939]
    | 17 => ![3405684616059,136130928089,24823104936,461173547]
    | 18 => ![3325885482031,135885175571,24629215646,465434159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 89049686, 89049686, 89049686, 70887592, 70887592, 70887592, 89049686, 70887592, 70887592, 70887592, 89049686, 66175411, 41806058, 96444724, 96444739, 145831568, 177983010],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4473292, 4473292, 4473292, 5668289, 5668289, 5668289, 4473292, 5668289, 5668289, 5668289, 4473292, 6084792, 9747562, 4113937, 4113937, 2648028, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88787859, 88787859, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96444739, 145817628, 177983010],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4486525, 4486525, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4113937, 2648334, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88787859, 88787859, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96444739, 145817628, 177983010],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4486525, 4486525, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4113937, 2648334, 2140808]⟩,
⟨51339,134841161443,6214528462,0,0,0,0,[138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138871312, 138871312, 138871312, 97557418, 97557418, 97557418, 129133695, 97557418, 97557418, 97557418, 138871312, 91072388, 63792190, 105371516, 105371531, 148484094, 179807231],[2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2800973, 2800973, 2800973, 4066870, 4066870, 4066870, 3014949, 4066870, 4066870, 4066870, 2800973, 4371064, 6322295, 3747104, 3747103, 2597913, 2118761]⟩,
⟨50434,136736689061,5020191132,0,0,0,0,[147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147518101, 147518101, 147518101, 102161900, 102161900, 102161900, 147518101, 102161900, 102161900, 102161900, 147518101, 95370791, 67607991, 106912705, 106912720, 148944453, 180122178],[2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2614010, 2614010, 2614010, 3872100, 3872100, 3872100, 2614010, 3872100, 3872100, 3872100, 2614010, 4159365, 5954676, 3693482, 3693482, 2590242, 2114955]⟩,
⟨53259,134824139692,7560709454,0,0,0,0,[138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138793236, 138793236, 138793236, 102585607, 102585607, 102585607, 138793236, 102585607, 102585607, 102585607, 138793236, 95766332, 63757735, 107054526, 107054541, 148479937, 179804387],[2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2802689, 2802689, 2802689, 3854177, 3854177, 3854177, 2802689, 3854177, 3854177, 3854177, 2802689, 4142633, 6325834, 3688548, 3688547, 2597982, 2118795]⟩,
⟨49792,137824887298,5236392059,0,0,0,0,[150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 146945235, 150994923, 150994923, 104013335, 104013335, 104013335, 150994923, 104013335, 104013335, 104013335, 150994923, 97099154, 69142302, 107532408, 107532423, 149129560, 180248817],[2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2623556, 2556073, 2556073, 3794358, 3794358, 3794358, 2556073, 3794358, 3794358, 3794358, 2556073, 4086255, 5815320, 3671921, 3671921, 2587157, 2113424]⟩,
⟨56174,134535034378,11444152493,0,0,0,0,[137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137467157, 137467157, 137467157, 102061677, 102061677, 102061677, 137467157, 102061677, 102061677, 102061677, 129133695, 95277230, 63172541, 106779609, 106879174, 148409336, 179756087],[2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2831828, 2831828, 2831828, 3876339, 3876339, 3876339, 2831828, 3876339, 3876339, 3876339, 3014949, 4163322, 6385951, 3698113, 3694649, 2599159, 2119379]⟩,
⟨60565,138130430635,12639526110,0,0,0,0,[151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151971142, 151971142, 151971142, 104533179, 104533179, 104533179, 151971142, 104533179, 104533179, 104533179, 151971142, 97584442, 69573105, 107706408, 107706423, 149181535, 180284374],[2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2539806, 2539806, 2539806, 3776271, 3776271, 3776271, 2539806, 3776271, 3776271, 3776271, 2539806, 4065727, 5776192, 3665867, 3665867, 2586291, 2112994]⟩,
⟨24463,132421388357,1202578793,0,0,0,0,[125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 170310893, 170310893, 160953151, 90691854, 90691854, 90691854, 170310893, 90691854, 90691854, 90691854, 170310893, 84663205, 109582865, 103073508, 103073524, 154008529, 183586687],[3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 2234198, 2234198, 2390132, 4390297, 4390297, 4390297, 2234198, 4390297, 4390297, 4390297, 2234198, 4715664, 3600581, 3833539, 3833538, 2505855, 2073083]⟩,
⟨0,314638314659,0,0,0,0,0,[250671239, 313422938, 202924353, 313422938, 313422938, 313422938, 313422938, 313422938, 313886332, 250671239, 313886332, 146945235, 202924353, 214269865, 250671239, 214269865, 214269865, 202924353, 250671239, 200026493, 141025784, 144436925, 144436941, 157801972, 186181912],[1445925, 1124178, 1839373, 1124178, 1124178, 1124178, 1124178, 1124178, 1121802, 1445925, 1121802, 2623556, 1839373, 1745883, 1445925, 1745883, 1745883, 1839373, 1445925, 1874396, 2753631, 2678674, 2678674, 2442643, 2041718]⟩,
⟨42357,136130143976,3228760714,0,0,0,0,[144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 189116137, 189116137, 178725140, 100705792, 100705792, 100705792, 146945235, 100705792, 100705792, 100705792, 189116137, 94011476, 86750223, 106425324, 106425339, 151253875, 181702134],[2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2006256, 2006256, 2131839, 3933693, 3933693, 3933693, 2623556, 3933693, 3933693, 3933693, 2006256, 4222521, 4591459, 3710439, 3710439, 2551758, 2095860]⟩,
⟨35161,135884383781,2304731396,0,0,0,0,[143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 170456466, 186433282, 177659816, 100105516, 100105516, 100105516, 146945235, 100105516, 100105516, 100105516, 146945235, 93451103, 84781142, 106224402, 106224418, 151016314, 181539610],[2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2231772, 2038680, 2144714, 3959085, 3959085, 3959085, 2623556, 3959085, 3959085, 3959085, 2623556, 4250843, 4708645, 3717430, 3717429, 2555717, 2097824]⟩,
⟨58839,139194437521,13138167254,0,0,0,0,[154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 155370672, 155370672, 155370672, 106343455, 106343455, 106343455, 155370672, 106343455, 106343455, 106343455, 146945235, 99274382, 71073307, 108312334, 108312350, 149362527, 180408197],[2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2483157, 2483157, 2483157, 3713288, 3713288, 3713288, 2483157, 3713288, 3713288, 3713288, 2623556, 3994242, 5653496, 3644786, 3644785, 2583275, 2111498]⟩]
private theorem success : checkAll pk2_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_0_0 lg mn ≤ 115549057234926504 := by decide +kernel
theorem cert : Cert pk2_25_24_0_0 ![5000000000000,1490000000000,0,0] 115549057234926504 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_0_0 115549057234926504 ≤ 117887191014034515 := by decide +kernel
end pk2_25_24_0_0_v

namespace pk2_25_24_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1204359363448,20739559481,5368559976,340505104],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11475771861,6039534895,0],
![0,0,0,26217334],
![0,0,0,0],
![0,32283678048,0,1160003393],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5960530594,0,0],
![0,0,0,297216411],
![0,284578399699,63652336662,1099948894],
![5785555588244,211878355219,0,994193824],
![39488882833686,0,0,0],
![0,963886475285,69948595980,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2770361777334,139195226894,26644069700,428431971]
  | some i => match i.val with
    | 1 => ![379917954012,113882685133,9823265979,451680681]
    | 3 => ![375235385294,113882685133,9823265979,457173558]
    | 4 => ![375235385294,113882685133,9823265979,457173558]
    | 5 => ![2475287326120,134841951802,23806180217,485413861]
    | 7 => ![2629926517810,136737481065,25293427602,450938693]
    | 9 => ![2473890948250,134824936310,25430284867,485726173]
    | 10 => ![2692105969060,137825673999,25891441033,440973523]
    | 12 => ![2450175539060,134535823917,25261055356,491029471]
    | 13 => ![2709564732430,138131224780,26059350997,438175599]
    | 15 => ![4331000286970,132422180869,21588602679,536010059]
    | 16 => ![5605255841076,314639095002,61504300511,248699883]
    | 17 => ![3405684616060,136130940261,24823104937,461173547]
    | 18 => ![3325885498544,135885175571,24629215816,465434159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88586291, 88586291, 88586291, 65731714, 65731714, 65731714, 88586291, 65731714, 65731714, 65731714, 88586291, 61362265, 39092859, 87962293, 87962327, 139497828, 172035335],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4496713, 4496713, 4496713, 6125091, 6125091, 6125091, 4496713, 6125091, 6125091, 6125091, 4496713, 6576939, 10435105, 4528250, 4528248, 2787206, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 65731714, 65731714, 65731714, 88324464, 65731714, 65731714, 65731714, 88324464, 61362265, 38977316, 87906405, 87962327, 139483888, 172035335],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 6125091, 6125091, 6125091, 4509945, 6125091, 6125091, 6125091, 4509945, 6576939, 10467688, 4531074, 4528248, 2787512, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 65731714, 65731714, 65731714, 88324464, 65731714, 65731714, 65731714, 88324464, 61362265, 38977316, 87906405, 87962327, 139483888, 172035335],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 6125091, 6125091, 6125091, 4509945, 6125091, 6125091, 6125091, 4509945, 6576939, 10467688, 4531074, 4528248, 2787512, 2212690]⟩,
⟨51339,134841161443,6214528462,0,0,0,0,[138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 92401540, 92401540, 92401540, 115173298, 92401540, 92401540, 92401540, 138407917, 86259241, 61078990, 96889085, 96889119, 142150354, 173859556],[2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 4303888, 4303888, 4303888, 3406077, 4303888, 4303888, 4303888, 2811156, 4620679, 6609619, 4095141, 4095139, 2728919, 2190643]⟩,
⟨50434,136736689061,5020191132,0,0,0,0,[147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 97006022, 97006022, 97006022, 147054706, 97006022, 97006022, 97006022, 115173298, 90557645, 64894792, 98430274, 98430308, 142610713, 174174503],[2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 4090194, 4090194, 4090194, 2621732, 4090194, 4090194, 4090194, 3406077, 4397080, 6209026, 4029948, 4029947, 2718803, 2186837]⟩,
⟨53259,134824139692,7560709454,0,0,0,0,[138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 93189636, 93189636, 93189636, 138329841, 93189636, 93189636, 93189636, 138329841, 90953186, 61044536, 98572095, 98572129, 142146197, 173856712],[2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 4264058, 4264058, 4264058, 2812872, 4264058, 4264058, 4264058, 2812872, 4377089, 6613593, 4023949, 4023948, 2729011, 2190677]⟩,
⟨49792,137824887298,5236392059,0,0,0,0,[150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 98857457, 98857457, 98857457, 150531528, 98857457, 98857457, 98857457, 129133695, 92286008, 66429103, 99049977, 99050011, 142795820, 174301142],[2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 4011878, 4011878, 4011878, 2563795, 4011878, 4011878, 4011878, 3014949, 4309727, 6061750, 4003735, 4003733, 2714736, 2185306]⟩,
⟨56174,134535034378,11444152493,0,0,0,0,[137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 92216916, 92216916, 92216916, 137003762, 92216916, 92216916, 92216916, 137003762, 90464084, 60459341, 98297178, 98396762, 142075596, 173808412],[2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 4313219, 4313219, 4313219, 2842011, 4313219, 4313219, 4313219, 2842011, 4401808, 6681104, 4035578, 4031366, 2730562, 2191261]⟩,
⟨60565,138130430635,12639526110,0,0,0,0,[151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 99377301, 99377301, 99377301, 151507747, 99377301, 99377301, 99377301, 146945235, 92771296, 66859905, 99223977, 99224011, 142847795, 174336699],[2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 3989889, 3989889, 3989889, 2547528, 3989889, 3989889, 3989889, 2623556, 4285201, 6022622, 3996374, 3996373, 2713594, 2184876]⟩,
⟨24463,132421388357,1202578793,0,0,0,0,[125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 160628601, 160628601, 151802854, 83185592, 83185592, 83185592, 160628601, 83185592, 83185592, 83185592, 129133695, 79850059, 106869666, 94591077, 94591111, 147674789, 177639012],[3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 2395541, 2395541, 2542610, 4803601, 4803601, 4803601, 2395541, 4803601, 4803601, 4803601, 3014949, 5007486, 3694979, 4193228, 4193226, 2611399, 2144966]⟩,
⟨0,314638314659,0,0,0,0,0,[313422938, 313422938, 313422938, 313422938, 250671239, 313422938, 313422938, 313422938, 313422938, 313422938, 313422938, 209113987, 209113987, 209113987, 202924353, 209113987, 209113987, 202924353, 202924353, 195213346, 138312584, 135954494, 135954529, 151468232, 180234237],[1124178, 1124178, 1124178, 1124178, 1445925, 1124178, 1124178, 1124178, 1124178, 1124178, 1124178, 1788369, 1788369, 1788369, 1839373, 1788369, 1788369, 1839373, 1839373, 1932566, 2813251, 2865068, 2865067, 2548186, 2113600]⟩,
⟨42357,136130143976,3228760714,0,0,0,0,[144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 179433845, 179433845, 169574842, 95549914, 95549914, 95549914, 179433845, 95549914, 95549914, 95549914, 129133695, 89198330, 84037023, 97942893, 97942927, 144920135, 175754459],[2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2123274, 2123274, 2246463, 4151788, 4151788, 4151788, 2123274, 4151788, 4151788, 4151788, 3014949, 4465780, 4752930, 4050564, 4050563, 2668056, 2167742]⟩,
⟨35161,135884383781,2304731396,0,0,0,0,[143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 170456466, 170456466, 168509518, 94949638, 94949638, 94949638, 170456466, 94949638, 94949638, 94949638, 146945235, 88637957, 82067943, 97741971, 97742006, 144682574, 175591935],[2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2231772, 2231772, 2264215, 4177180, 4177180, 4177180, 2231772, 4177180, 4177180, 4177180, 2623556, 4494101, 4870116, 4059063, 4059062, 2673276, 2169706]⟩,
⟨58839,139194437521,13138167254,0,0,0,0,[154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 101187577, 101187577, 101187577, 115173298, 101187577, 101187577, 101187577, 146945235, 94461235, 68360108, 99829903, 99829937, 143028787, 174460522],[2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 3913314, 3913314, 3913314, 3406077, 3913314, 3913314, 3913314, 2623556, 4199790, 5886364, 3970744, 3970742, 2709616, 2183380]⟩]
private theorem success : checkAll pk2_25_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_24_0 lg mn ≤ 112177898249014839 := by decide +kernel
theorem cert : Cert pk2_25_24_24_0 ![5000000000000,1490000000000,0,0] 112177898249014839 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_24_0 112177898249014839 ≤ 114516032028122850 := by decide +kernel
end pk2_25_24_24_0_v

namespace pk2_25_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1204359363448,20739559481,5368559976,340505104],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11475771861,6039534895,0],
![0,0,0,26217334],
![0,0,0,0],
![0,32283678048,0,1160003393],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5960530594,0,297216411],
![0,0,0,0],
![0,284578399699,6890805519,2094142718],
![5785555588244,211878355219,56761531144,0],
![41616449437086,0,0,0],
![0,708374127478,57338092801,0],
![38408058643611,239518410913,17963410680,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2770361777334,139195226894,26644070026,428431971]
  | some i => match i.val with
    | 1 => ![379917954012,113882765402,9823265979,451680681]
    | 3 => ![375235385294,113882765402,9823265979,457173444]
    | 4 => ![375235385294,113882765402,9823265979,457173444]
    | 5 => ![2475287326120,134841951802,23806180216,485413861]
    | 7 => ![2629926517810,136737481065,25293427601,450938693]
    | 9 => ![2473890948250,134824936310,25430284866,485726173]
    | 10 => ![2692105969059,137825673999,25891441033,440973523]
    | 12 => ![2450175539059,134535823917,25261055329,491029471]
    | 13 => ![2709564732430,138131224780,26059350996,438175599]
    | 15 => ![4331000286970,132422180869,21588603001,536010059]
    | 16 => ![4667513372059,311038114439,72794403726,316372939]
    | 17 => ![3405684616059,136130940261,24823104936,461173547]
    | 18 => ![3325885498544,135885175571,24629215646,465434159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88586291, 88586291, 88586291, 65731714, 65731714, 65731714, 88586291, 65731714, 65731714, 65731714, 88586291, 61362265, 39092859, 87962293, 87962308, 145831568, 177983010],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4496713, 4496713, 4496713, 6125091, 6125091, 6125091, 4496713, 6125091, 6125091, 6125091, 4496713, 6576939, 10435105, 4528250, 4528249, 2648028, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 65731714, 65731714, 65731714, 88324464, 65731714, 65731714, 65731714, 88324464, 61362265, 38977316, 87906405, 87962308, 145817628, 177983010],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 6125091, 6125091, 6125091, 4509945, 6125091, 6125091, 6125091, 4509945, 6576939, 10467688, 4531074, 4528249, 2648334, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 65731714, 65731714, 65731714, 88324464, 65731714, 65731714, 65731714, 88324464, 61362265, 38977316, 87906405, 87962308, 145817628, 177983010],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 6125091, 6125091, 6125091, 4509945, 6125091, 6125091, 6125091, 4509945, 6576939, 10467688, 4531074, 4528249, 2648334, 2140808]⟩,
⟨51339,134841161443,6214528462,0,0,0,0,[138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 92401540, 92401540, 92401540, 138407917, 92401540, 92401540, 92401540, 115173298, 86259241, 61078990, 96889085, 96889100, 148484094, 179807231],[2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 4303888, 4303888, 4303888, 2811156, 4303888, 4303888, 4303888, 3406077, 4620679, 6609619, 4095141, 4095140, 2597913, 2118761]⟩,
⟨50434,136736689061,5020191132,0,0,0,0,[147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 97006022, 97006022, 97006022, 147054706, 97006022, 97006022, 97006022, 115173298, 90557645, 64894792, 98430274, 98430289, 148944453, 180122178],[2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 4090194, 4090194, 4090194, 2621732, 4090194, 4090194, 4090194, 3406077, 4397080, 6209026, 4029948, 4029947, 2590242, 2114955]⟩,
⟨53259,134824139692,7560709454,0,0,0,0,[138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 93189636, 93189636, 93189636, 138329841, 93189636, 93189636, 93189636, 138329841, 90953186, 61044536, 98572095, 98572110, 148479937, 179804387],[2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 4264058, 4264058, 4264058, 2812872, 4264058, 4264058, 4264058, 2812872, 4377089, 6613593, 4023949, 4023948, 2597982, 2118795]⟩,
⟨49792,137824887298,5236392059,0,0,0,0,[150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 98857457, 98857457, 98857457, 150531528, 98857457, 98857457, 98857457, 129133695, 92286008, 66429103, 99049977, 99049992, 149129560, 180248817],[2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 4011878, 4011878, 4011878, 2563795, 4011878, 4011878, 4011878, 3014949, 4309727, 6061750, 4003735, 4003734, 2587157, 2113424]⟩,
⟨56174,134535034378,11444152493,0,0,0,0,[137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 92216916, 92216916, 92216916, 137003762, 92216916, 92216916, 92216916, 137003762, 90464084, 60459341, 98297178, 98396743, 148409336, 179756087],[2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 4313219, 4313219, 4313219, 2842011, 4313219, 4313219, 4313219, 2842011, 4401808, 6681104, 4035578, 4031366, 2599159, 2119379]⟩,
⟨60565,138130430635,12639526110,0,0,0,0,[151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 99377301, 99377301, 99377301, 151507747, 99377301, 99377301, 99377301, 146945235, 92771296, 66859905, 99223977, 99223992, 149181535, 180284374],[2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 3989889, 3989889, 3989889, 2547528, 3989889, 3989889, 3989889, 2623556, 4285201, 6022622, 3996374, 3996374, 2586291, 2112994]⟩,
⟨24463,132421388357,1202578793,0,0,0,0,[125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 160628601, 160628601, 151802854, 83185592, 83185592, 83185592, 160628601, 83185592, 83185592, 83185592, 146945235, 79850059, 106869666, 94591077, 94591093, 154008529, 183586687],[3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 2395541, 2395541, 2542610, 4803601, 4803601, 4803601, 2395541, 4803601, 4803601, 4803601, 2623556, 5007486, 3694979, 4193228, 4193227, 2505855, 2073083]⟩,
⟨0,311037334096,0,0,0,0,0,[260988208, 260988208, 260988208, 260988208, 260988208, 260988208, 202924353, 260988208, 250671239, 250671239, 260988208, 202924353, 244067868, 244067868, 170456466, 244067868, 244067868, 244067868, 202924353, 170456466, 115173298, 124762110, 147654099, 155010324, 184272050],[1393027, 1393027, 1393027, 1393027, 1393027, 1393027, 1839373, 1393027, 1445925, 1445925, 1393027, 1839373, 1500338, 1500338, 2231772, 1500338, 1500338, 1500338, 1839373, 2231772, 3406077, 3137427, 2611744, 2489162, 2064800]⟩,
⟨42357,136130143976,3228760714,0,0,0,0,[144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 179433845, 179433845, 169574842, 95549914, 95549914, 95549914, 179433845, 95549914, 95549914, 95549914, 179433845, 89198330, 84037023, 97942893, 97942908, 151253875, 181702134],[2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2123274, 2123274, 2246463, 4151788, 4151788, 4151788, 2123274, 4151788, 4151788, 4151788, 2123274, 4465780, 4752930, 4050564, 4050564, 2551758, 2095860]⟩,
⟨35161,135884383781,2304731396,0,0,0,0,[143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 178306583, 170456466, 168509518, 94949638, 94949638, 94949638, 115173298, 94949638, 94949638, 94949638, 178306583, 88637957, 82067943, 97741971, 97741987, 151016314, 181539610],[2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2136897, 2231772, 2264215, 4177180, 4177180, 4177180, 3406077, 4177180, 4177180, 4177180, 2136897, 4494101, 4870116, 4059063, 4059063, 2555717, 2097824]⟩,
⟨58839,139194437521,13138167254,0,0,0,0,[154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 154907277, 101187577, 101187577, 101187577, 146945235, 101187577, 101187577, 101187577, 129133695, 94461235, 68360108, 99829903, 99829919, 149362527, 180408197],[2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 2490879, 3913314, 3913314, 3913314, 2623556, 3913314, 3913314, 3913314, 3014949, 4199790, 5886364, 3970744, 3970743, 2583275, 2111498]⟩]
private theorem success : checkAll pk2_25_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_8_0 lg mn ≤ 114130099230216871 := by decide +kernel
theorem cert : Cert pk2_25_24_8_0 ![5000000000000,1490000000000,0,0] 114130099230216871 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_8_0 114130099230216871 ≤ 116468233009324882 := by decide +kernel
end pk2_25_24_8_0_v

namespace pk2_25_25_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1204359363448,20739559481,5368559976,340216852],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43759449908,6039534895,0],
![0,0,0,26505586],
![0,0,0,0],
![0,0,0,1160003393],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5960530594,0,297216411],
![0,496456754917,63652336662,2094142718],
![5785555588244,0,0,0],
![39488882833686,0,0,0],
![0,733426100816,69948595980,0],
![37615316822010,230460374469,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2605993407060,136435324558,25063250977,455896591]
  | some i => match i.val with
    | 1 => ![379917954012,113882685135,9823265979,451680681]
    | 3 => ![375235385294,113882685135,9823265979,457173444]
    | 4 => ![375235385294,113882685135,9823265979,457173444]
    | 5 => ![2475287326120,134841951802,23806180217,485125609]
    | 7 => ![2629926517810,136737481065,25293427602,450938687]
    | 9 => ![2473890948250,134824936310,25430284867,485437921]
    | 10 => ![2692105969060,137825673999,25891441033,440973523]
    | 12 => ![2450175539060,134535823917,25261055356,490741219]
    | 13 => ![2709564732430,138131224780,26059350997,438175599]
    | 15 => ![3680388636640,132422180869,21588602679,536010059]
    | 16 => ![4888070081060,201627403582,53243960341,248699883]
    | 17 => ![2855167069060,136130928089,24823104937,461173547]
    | 18 => ![2783709143356,135885175571,24629215816,465434159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88586291, 88586291, 88586291, 65731714, 65731714, 65731714, 88586291, 65731714, 65731714, 65731714, 88586291, 61362265, 39092859, 87962293, 87962327, 139497828, 172035335],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4496713, 4496713, 4496713, 6125091, 6125091, 6125091, 4496713, 6125091, 6125091, 6125091, 4496713, 6576939, 10435105, 4528250, 4528248, 2787206, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 65731714, 65731714, 65731714, 88324464, 65731714, 65731714, 65731714, 88324464, 61362265, 38977316, 87906405, 87962327, 139483888, 172035335],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 6125091, 6125091, 6125091, 4509945, 6125091, 6125091, 6125091, 4509945, 6576939, 10467688, 4531074, 4528248, 2787512, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 65731714, 65731714, 65731714, 88324464, 65731714, 65731714, 65731714, 88324464, 61362265, 38977316, 87906405, 87962327, 139483888, 172035335],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 6125091, 6125091, 6125091, 4509945, 6125091, 6125091, 6125091, 4509945, 6576939, 10467688, 4531074, 4528248, 2787512, 2212690]⟩,
⟨51339,134841161443,6214528462,0,0,0,0,[138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 92401540, 92401540, 92401540, 129133695, 92401540, 92401540, 92401540, 115173298, 86259241, 61078990, 96889085, 96889119, 142150354, 173859556],[2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 4303888, 4303888, 4303888, 3014949, 4303888, 4303888, 4303888, 3406077, 4620679, 6609619, 4095141, 4095139, 2728919, 2190643]⟩,
⟨50434,136736689061,5020191132,0,0,0,0,[147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 97006022, 97006022, 97006022, 147054706, 97006022, 97006022, 97006022, 129133695, 90557645, 64894792, 98430274, 98430308, 142610713, 174174503],[2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 4090194, 4090194, 4090194, 2621732, 4090194, 4090194, 4090194, 3014949, 4397080, 6209026, 4029948, 4029947, 2718803, 2186837]⟩,
⟨53259,134824139692,7560709454,0,0,0,0,[138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 93189636, 93189636, 93189636, 138329841, 93189636, 93189636, 93189636, 138329841, 90953186, 61044536, 98572095, 98572129, 142146197, 173856712],[2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 4264058, 4264058, 4264058, 2812872, 4264058, 4264058, 4264058, 2812872, 4377089, 6613593, 4023949, 4023948, 2729011, 2190677]⟩,
⟨49792,137824887298,5236392059,0,0,0,0,[150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 98857457, 98857457, 98857457, 150531528, 98857457, 98857457, 98857457, 129133695, 92286008, 66429103, 99049977, 99050011, 142795820, 174301142],[2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 4011878, 4011878, 4011878, 2563795, 4011878, 4011878, 4011878, 3014949, 4309727, 6061750, 4003735, 4003733, 2714736, 2185306]⟩,
⟨56174,134535034378,11444152493,0,0,0,0,[137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 92216916, 92216916, 92216916, 137003762, 92216916, 92216916, 92216916, 129133695, 90464084, 60459341, 98297178, 98396762, 142075596, 173808412],[2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 4313219, 4313219, 4313219, 2842011, 4313219, 4313219, 4313219, 3014949, 4401808, 6681104, 4035578, 4031366, 2730562, 2191261]⟩,
⟨60565,138130430635,12639526110,0,0,0,0,[151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 99377301, 99377301, 99377301, 151507747, 99377301, 99377301, 99377301, 129133695, 92771296, 66859905, 99223977, 99224011, 142847795, 174336699],[2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 3989889, 3989889, 3989889, 2547528, 3989889, 3989889, 3989889, 3014949, 4285201, 6022622, 3996374, 3996373, 2713594, 2184876]⟩,
⟨24463,132421388357,1202578793,0,0,0,0,[125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 160628601, 160628601, 151802854, 83185592, 83185592, 83185592, 160628601, 83185592, 83185592, 83185592, 146945235, 79850059, 90815488, 94591077, 94591111, 145737926, 176313937],[3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 2395541, 2395541, 2542610, 4803601, 4803601, 4803601, 2395541, 4803601, 4803601, 4803601, 2623556, 5007486, 4384048, 4193228, 4193226, 2650086, 2160980]⟩,
⟨0,201626622512,0,0,0,0,0,[273320845, 250671239, 273320845, 273320845, 273320845, 273320845, 273320845, 273320845, 273320845, 273320845, 250671239, 183540179, 183540179, 183540179, 202924353, 183540179, 183540179, 183540179, 250671239, 171339531, 120615653, 127394556, 127394591, 149333179, 178773574],[1329794, 1445925, 1329794, 1329794, 1329794, 1329794, 1329794, 1329794, 1329794, 1329794, 1445925, 2073645, 2073645, 2073645, 1839373, 2073645, 2073645, 2073645, 1445925, 2221100, 3253598, 3063674, 3063673, 2583764, 2131253]⟩,
⟨42357,136130143976,3228760714,0,0,0,0,[144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 159649235, 159649235, 159649235, 95549914, 95549914, 95549914, 159649235, 95549914, 95549914, 95549914, 146945235, 89198330, 70452719, 97942893, 97942927, 143281251, 174633242],[2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2411860, 2411860, 2411860, 4151788, 4151788, 4151788, 2411860, 4151788, 4151788, 4151788, 2623556, 4465780, 5702930, 4050564, 4050563, 2704069, 2181293]⟩,
⟨35161,135884383781,2304731396,0,0,0,0,[143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 155653608, 155653608, 155653608, 94949638, 94949638, 94949638, 146945235, 94949638, 94949638, 94949638, 129133695, 88637957, 68689461, 97741971, 97742006, 143068522, 174487706],[2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2478442, 2478442, 2478442, 4177180, 4177180, 4177180, 2623556, 4177180, 4177180, 4177180, 3014949, 4494101, 5856450, 4059063, 4059062, 2708743, 2183051]⟩,
⟨52591,136434536512,9272972630,0,0,0,0,[145716469, 145716469, 145716469, 145716469, 145716469, 145716469, 145716469, 145716469, 145716469, 145716469, 145716469, 96293401, 96293401, 96293401, 129133695, 96293401, 96293401, 96293401, 145716469, 89892394, 64304232, 98191749, 98191783, 142539464, 174125760],[2650557, 2650557, 2650557, 2650557, 2650557, 2650557, 2650557, 2650557, 2650557, 2650557, 2650557, 4120338, 4120338, 4120338, 3014949, 4120338, 4120338, 4120338, 2650557, 4430702, 6269693, 4040038, 4040036, 2720369, 2187426]⟩]
private theorem success : checkAll pk2_25_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_24_0 lg mn ≤ 109518838276101198 := by decide +kernel
theorem cert : Cert pk2_25_25_24_0 ![5000000000000,1490000000000,0,0] 109518838276101198 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_24_0 109518838276101198 ≤ 111794481348635941 := by decide +kernel
end pk2_25_25_24_0_v

namespace pk2_25_25_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1204359363448,20739559481,5368559975,340216852],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43759449908,6039534896,0],
![0,0,0,26505586],
![0,0,0,0],
![0,0,0,1160003393],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5960530594,0,297216411],
![0,284578399699,63652336662,1099948894],
![5785555588244,211878355219,0,994193824],
![0,0,0,0],
![41616449437086,947892538390,75301503480,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2605993407059,136435324558,25063250976,455896591]
  | some i => match i.val with
    | 1 => ![379917954012,113882765404,9823265979,451680681]
    | 3 => ![375235385294,113882765404,9823265979,457173558]
    | 4 => ![375235385294,113882765404,9823265979,457173558]
    | 5 => ![2475287326120,134841951802,23806180216,485125609]
    | 7 => ![2629926517810,136737481065,25293427601,450938687]
    | 9 => ![2473890948250,134824936310,25430284866,485437921]
    | 10 => ![2692105969059,137825673999,25891441032,440973523]
    | 12 => ![2450175539059,134535823917,25261055328,490741219]
    | 13 => ![2709564732430,138131224780,26059350996,438175599]
    | 15 => ![3680388636640,132422180869,21588602936,536010059]
    | 16 => ![4483004600620,290534789202,58120811652,316372939]
    | 17 => ![2855167069059,136130928089,24823104936,461173547]
    | 18 => ![2783709143356,135885175571,24629215646,465434159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88586291, 88586291, 88586291, 65731714, 65731714, 65731714, 88586291, 65731714, 65731714, 65731714, 88586291, 61362265, 39092859, 87962293, 87962308, 145831568, 177983010],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4496713, 4496713, 4496713, 6125091, 6125091, 6125091, 4496713, 6125091, 6125091, 6125091, 4496713, 6576939, 10435105, 4528250, 4528249, 2648028, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 65731714, 65731714, 65731714, 88324464, 65731714, 65731714, 65731714, 88324464, 61362265, 38977316, 87906405, 87962308, 145817628, 177983010],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 6125091, 6125091, 6125091, 4509945, 6125091, 6125091, 6125091, 4509945, 6576939, 10467688, 4531074, 4528249, 2648334, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 65731714, 65731714, 65731714, 88324464, 65731714, 65731714, 65731714, 88324464, 61362265, 38977316, 87906405, 87962308, 145817628, 177983010],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 6125091, 6125091, 6125091, 4509945, 6125091, 6125091, 6125091, 4509945, 6576939, 10467688, 4531074, 4528249, 2648334, 2140808]⟩,
⟨51339,134841161443,6214528462,0,0,0,0,[138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 92401540, 92401540, 92401540, 129133695, 92401540, 92401540, 92401540, 138407917, 86259241, 61078990, 96889085, 96889100, 148484094, 179807231],[2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 4303888, 4303888, 4303888, 3014949, 4303888, 4303888, 4303888, 2811156, 4620679, 6609619, 4095141, 4095140, 2597913, 2118761]⟩,
⟨50434,136736689061,5020191132,0,0,0,0,[147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 97006022, 97006022, 97006022, 147054706, 97006022, 97006022, 97006022, 115173298, 90557645, 64894792, 98430274, 98430289, 148944453, 180122178],[2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 4090194, 4090194, 4090194, 2621732, 4090194, 4090194, 4090194, 3406077, 4397080, 6209026, 4029948, 4029947, 2590242, 2114955]⟩,
⟨53259,134824139692,7560709454,0,0,0,0,[138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 93189636, 93189636, 93189636, 138329841, 93189636, 93189636, 93189636, 138329841, 90953186, 61044536, 98572095, 98572110, 148479937, 179804387],[2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 4264058, 4264058, 4264058, 2812872, 4264058, 4264058, 4264058, 2812872, 4377089, 6613593, 4023949, 4023948, 2597982, 2118795]⟩,
⟨49792,137824887298,5236392059,0,0,0,0,[150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 98857457, 98857457, 98857457, 150531528, 98857457, 98857457, 98857457, 129133695, 92286008, 66429103, 99049977, 99049992, 149129560, 180248817],[2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 4011878, 4011878, 4011878, 2563795, 4011878, 4011878, 4011878, 3014949, 4309727, 6061750, 4003735, 4003734, 2587157, 2113424]⟩,
⟨56174,134535034378,11444152493,0,0,0,0,[137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 92216916, 92216916, 92216916, 137003762, 92216916, 92216916, 92216916, 129133695, 90464084, 60459341, 98297178, 98396743, 148409336, 179756087],[2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 4313219, 4313219, 4313219, 2842011, 4313219, 4313219, 4313219, 3014949, 4401808, 6681104, 4035578, 4031366, 2599159, 2119379]⟩,
⟨60565,138130430635,12639526110,0,0,0,0,[151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 99377301, 99377301, 99377301, 151507747, 99377301, 99377301, 99377301, 115173298, 92771296, 66859905, 99223977, 99223992, 149181535, 180284374],[2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 3989889, 3989889, 3989889, 2547528, 3989889, 3989889, 3989889, 3406077, 4285201, 6022622, 3996374, 3996374, 2586291, 2112994]⟩,
⟨24463,132421388357,1202578793,0,0,0,0,[125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 160628601, 160628601, 151802854, 83185592, 83185592, 83185592, 160628601, 83185592, 83185592, 83185592, 160628601, 79850059, 90815488, 94591077, 94591093, 152071666, 182261612],[3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 2395541, 2395541, 2542610, 4803601, 4803601, 4803601, 2395541, 4803601, 4803601, 4803601, 2395541, 5007486, 4384048, 4193228, 4193227, 2538131, 2089098]⟩,
⟨0,290534008859,0,0,0,0,0,[250671239, 250671239, 250671239, 202924353, 250671239, 250671239, 250671239, 250671239, 250671239, 250671239, 250671239, 170456466, 198638790, 198638790, 250671239, 198638790, 198638790, 198638790, 250671239, 185434478, 110620452, 122559916, 132448304, 154461044, 183896268],[1445925, 1445925, 1445925, 1839373, 1445925, 1445925, 1445925, 1445925, 1445925, 1445925, 1445925, 2231772, 1891167, 1891167, 1445925, 1891167, 1891167, 1891167, 1445925, 2050751, 3564481, 3199126, 2942113, 2498315, 2069342]⟩,
⟨42357,136130143976,3228760714,0,0,0,0,[144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 159649235, 159649235, 159649235, 95549914, 95549914, 95549914, 159649235, 95549914, 95549914, 95549914, 146945235, 89198330, 70452719, 97942893, 97942908, 149614991, 180580917],[2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2411860, 2411860, 2411860, 4151788, 4151788, 4151788, 2411860, 4151788, 4151788, 4151788, 2623556, 4465780, 5702930, 4050564, 4050564, 2579068, 2109410]⟩,
⟨35161,135884383781,2304731396,0,0,0,0,[143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 155653608, 146945235, 155653608, 94949638, 94949638, 94949638, 146945235, 94949638, 94949638, 94949638, 146945235, 88637957, 68689461, 97741971, 97741987, 149402262, 180435381],[2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2478442, 2623556, 2478442, 4177180, 4177180, 4177180, 2623556, 4177180, 4177180, 4177180, 2623556, 4494101, 5856450, 4059063, 4059063, 2582613, 2111169]⟩,
⟨52591,136434536512,9272972630,0,0,0,0,[145716469, 145716469, 145716469, 145716469, 145716469, 145716469, 145716469, 145716469, 145716469, 145716469, 145716469, 96293401, 96293401, 96293401, 129133695, 96293401, 96293401, 96293401, 145716469, 89892394, 64304232, 98191749, 98191764, 148873204, 180073435],[2650557, 2650557, 2650557, 2650557, 2650557, 2650557, 2650557, 2650557, 2650557, 2650557, 2650557, 4120338, 4120338, 4120338, 3014949, 4120338, 4120338, 4120338, 2650557, 4430702, 6269693, 4040038, 4040037, 2591429, 2115544]⟩]
private theorem success : checkAll pk2_25_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_8_0 lg mn ≤ 111471039504855345 := by decide +kernel
theorem cert : Cert pk2_25_25_8_0 ![5000000000000,1490000000000,0,0] 111471039504855345 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_8_0 111471039504855345 ≤ 113746682577390088 := by decide +kernel
end pk2_25_25_8_0_v

namespace pk2_28_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![733255172568,20382615496,8742632945,0],
![0,0,0,0],
![0,0,0,0],
![0,94881157741,0,1004658965],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9892303178,0,281020712],
![0,0,0,0],
![0,439749077665,78334099320,668991932],
![7066471756426,0,0,870825597],
![233245230833,0,0,0],
![41783129756304,927280958418,64430979267,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2228913933419,130304503910,26410400943,432325707]
  | some i => match i.val with
    | 1 => ![379918035610,113882570788,9823265946,451680206]
    | 3 => ![375235374035,114009576172,9794834088,457173444]
    | 4 => ![375235374035,114009576172,9794834088,457173444]
    | 5 => ![1826965633568,121996596998,21647719678,558500670]
    | 7 => ![1962443050779,123679672425,22808244369,505448830]
    | 9 => ![1833410278389,122087294478,21724081426,555977195]
    | 10 => ![2088561803919,124512055795,23298508750,494675191]
    | 12 => ![1835623589379,122118443129,21750306898,555110625]
    | 13 => ![2019322792240,125579039640,23926958968,483174700]
    | 15 => ![4298205738306,119584662060,19438252783,622367265]
    | 16 => ![5286831491419,292642862195,62840663586,383865567]
    | 17 => ![3405964329838,122784770365,22281150503,523455730]
    | 18 => ![3331082255419,122469146819,22045552021,531653405]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 130184903, 130184903, 123330220, 69492530, 69492530, 69492530, 130184903, 69492530, 69492530, 69492530, 130184903, 64873084, 46630904, 104435365, 104435365, 151744844, 183545392],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2991849, 2991849, 3177544, 5783510, 5783510, 5783510, 2991849, 5783510, 5783510, 5783510, 2991849, 6211256, 8719835, 3779674, 3779674, 2543577, 2073582]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 104405902, 104405902, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 104405902, 104405902, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 176372332, 176372332, 166979878, 94087693, 94087693, 94087693, 176372332, 94087693, 94087693, 94087693, 176372332, 87833309, 63174770, 112280348, 112667736, 153740785, 184910884],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2160274, 2160274, 2289705, 4218669, 4218669, 4218669, 2160274, 4218669, 4218669, 4218669, 2160274, 4534769, 6385722, 3506729, 3493251, 2510317, 2057079]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 183435247, 183435247, 173356388, 97680649, 97680649, 97680649, 170456466, 97680649, 97680649, 97680649, 146945235, 91187427, 66517743, 113860479, 113870352, 154144100, 185186805],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2074914, 2074914, 2196724, 4061657, 4061657, 4061657, 2231772, 4061657, 4061657, 4061657, 2623556, 4365250, 6053699, 3451753, 3451409, 2503596, 2053745]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 176816296, 176816296, 167399448, 94324108, 94324108, 94324108, 129133695, 94324108, 94324108, 94324108, 170456466, 88054008, 63333794, 112355514, 112746867, 153759971, 184924009],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2154909, 2154909, 2282713, 4206721, 4206721, 4206721, 3014949, 4206721, 4206721, 4206721, 2231772, 4523614, 6369385, 3504114, 3490498, 2509997, 2056921]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 186285621, 186285621, 176050148, 99198496, 99198496, 99198496, 186285621, 99198496, 99198496, 99198496, 186285621, 92604376, 69629789, 114378398, 114378398, 154519554, 185443666],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2040465, 2040465, 2164168, 3997452, 3997452, 3997452, 2040465, 3997452, 3997452, 3997452, 2040465, 4293637, 5771044, 3433733, 3433733, 2497340, 2050640]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 176968769, 176968769, 167543544, 94405301, 94405301, 94405301, 176968769, 94405301, 94405301, 94405301, 170456466, 88129804, 63388408, 112381328, 112774044, 153766560, 184928517],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2153066, 2153066, 2280312, 4202617, 4202617, 4202617, 2153066, 4202617, 4202617, 4202617, 2231772, 4519784, 6363775, 3503216, 3489552, 2509888, 2056866]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 189623722, 189623722, 179503169, 101144161, 101144161, 101144161, 170456466, 101144161, 101144161, 101144161, 189623722, 94420705, 67921283, 114523894, 115029642, 154313430, 185302650],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2000121, 2000121, 2122436, 3915150, 3915150, 3915150, 2231772, 3915150, 3915150, 3915150, 2000121, 4201839, 5926221, 3428671, 3411075, 2500775, 2052345]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 163842271, 163842271, 154839949, 87247238, 87247238, 87247238, 163842271, 87247238, 87247238, 87247238, 163842271, 81447566, 124153898, 110378133, 110378133, 161097637, 189939413],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2341989, 2341989, 2492001, 4564389, 4564389, 4564389, 2341989, 4564389, 4564389, 4564389, 2341989, 4907037, 3154468, 3572912, 3572912, 2387725, 1996306]⟩,
⟨0,292642081852,0,0,0,0,0,[250671239, 170456466, 250671239, 250671239, 170456466, 202924353, 202924353, 170456466, 202924353, 250671239, 202924353, 221620028, 221620028, 221620028, 250671239, 221620028, 221620028, 202924353, 202924353, 170456466, 148548745, 152634283, 155354724, 164040764, 191957454],[1445925, 2231772, 1445925, 1445925, 2231772, 1839373, 1839373, 2231772, 1839373, 1445925, 1839373, 1685315, 1685315, 1685315, 1445925, 1685315, 1685315, 1839373, 1839373, 2231772, 2596836, 2528755, 2483423, 2338681, 1971916]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 180370747, 180370747, 170460267, 96048779, 96048779, 96048779, 180370747, 96048779, 96048779, 96048779, 180370747, 89664034, 102137380, 113324141, 113324141, 158441445, 188126767],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2111950, 2111950, 2231726, 4130686, 4130686, 4130686, 2111950, 4130686, 4130686, 4130686, 2111950, 4442243, 3873137, 3470413, 3470413, 2431987, 2018213]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 179000989, 179000989, 169165770, 95319373, 95319373, 95319373, 146945235, 95319373, 95319373, 95319373, 146945235, 88983114, 100289623, 113079997, 113079997, 158218522, 187974258],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2128505, 2128505, 2253280, 4161540, 4161540, 4161540, 2623556, 4161540, 4161540, 4161540, 2623556, 4476657, 3951297, 3478908, 3478908, 2435701, 2020056]⟩,
⟨66735,130303715712,20513948393,0,0,0,0,[153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 202924353, 170456466, 193148457, 108832837, 108832837, 108832837, 204062340, 108832837, 108832837, 108832837, 115173298, 101598284, 73093049, 116968446, 117603157, 154937380, 185729516],[2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 1839373, 2231772, 1957522, 3626676, 3626676, 3626676, 1829996, 3626676, 3626676, 3626676, 3406077, 3895941, 5492611, 3355782, 3337999, 2490377, 2047186]⟩]
private theorem success : checkAll pk2_28_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_0_0_0 lg mn ≤ 113918611201608834 := by decide +kernel
theorem cert : Cert pk2_28_0_0_0 ![5000000000000,1490000000000,0,0] 113918611201608834 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_0_0_0 113918611201608834 ≤ 116340890038544697 := by decide +kernel
end pk2_28_0_0_0_v

namespace pk2_28_12_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![490317647931,15792489255,7068345374,0],
![0,92417859913,0,0],
![0,0,0,0],
![0,0,0,1201328630],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,598565954,0],
![0,6527493526,0,245033621],
![331480792216,457834463719,9872544718,758758087],
![6641314011986,0,63711659777,902136660],
![42637064435148,0,0,0],
![0,930744323250,71416975178,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1719068019909,120040444272,24718261120,463477315]
  | some i => match i.val with
    | 1 => ![379918035611,110416965451,10598993237,451680121]
    | 3 => ![375235368612,110550744118,10569040605,457173505]
    | 4 => ![375235368612,110550744118,10569040605,457173505]
    | 5 => ![1391689655269,111436925522,20010930325,583787473]
    | 7 => ![1581402726269,112900858553,20923696290,554638519]
    | 9 => ![1401735781419,111668598236,20155381428,579004933]
    | 10 => ![1761091541269,113556114083,21332253066,543191919]
    | 12 => ![1416971394231,112019964097,20374454510,571751028]
    | 13 => ![1551577506489,115165749346,22309936964,516398628]
    | 15 => ![3651450870269,109258604501,18113238619,644874019]
    | 16 => ![4107495695259,170456282490,59230503278,548721521]
    | 17 => ![2887586639019,111986443543,20353552084,570612331]
    | 18 => ![2824290279077,111557847773,20086325018,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 113923387, 113923387, 107763495, 60721193, 60721193, 60721193, 113923387, 60721193, 60721193, 60721193, 113923387, 58414773, 41806058, 97197567, 97197567, 151744844, 183545392],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 3449564, 3449564, 3663881, 6650895, 6650895, 6650895, 3449564, 6650895, 6650895, 6650895, 3449564, 6916973, 9747562, 4082092, 4082092, 2543577, 2073582]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 97166528, 97166528, 151730904, 183535855],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 97166528, 97166528, 151730904, 183535855],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 157332149, 157332149, 148787160, 83836695, 83836695, 83836695, 157332149, 83836695, 83836695, 83836695, 146945235, 79993695, 54618959, 103277449, 104934673, 153290661, 184602939],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2450472, 2450472, 2592863, 4764852, 4764852, 4764852, 2450472, 4764852, 4764852, 4764852, 2623556, 4997543, 7415299, 3824912, 3762302, 2517818, 2060801]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 162744357, 162744357, 153802360, 86662597, 86662597, 86662597, 129133695, 86662597, 86662597, 86662597, 166224392, 82631748, 59300227, 105490156, 105880544, 153855435, 184989320],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2360284, 2360284, 2509291, 4596674, 4596674, 4596674, 3014949, 4596674, 4596674, 4596674, 2302294, 4836562, 6814824, 3742976, 3729393, 2508407, 2056131]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 158171983, 158171983, 149580849, 84283913, 84283913, 84283913, 158171983, 84283913, 84283913, 84283913, 146945235, 80411185, 54866852, 103394621, 105084363, 153320569, 184623399],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2436477, 2436477, 2579637, 4738237, 4738237, 4738237, 2436477, 4738237, 4738237, 4738237, 2623556, 4968715, 7379892, 3819956, 3757094, 2517319, 2060554]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 165119687, 165119687, 156047177, 87927479, 87927479, 87927479, 165119687, 87927479, 87927479, 87927479, 168599722, 83812548, 63734142, 106303919, 106303919, 154390366, 185355285],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2320703, 2320703, 2471884, 4530009, 4530009, 4530009, 2320703, 4530009, 4530009, 4530009, 2262712, 4766289, 6328258, 3714663, 3714663, 2499493, 2051709]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 159445662, 159445662, 150784546, 84962157, 84962157, 84962157, 159445662, 84962157, 84962157, 84962157, 159445662, 81044343, 55242802, 103572322, 105311382, 153365925, 184654429],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2415253, 2415253, 2559579, 4697872, 4697872, 4697872, 2415253, 4697872, 4697872, 4697872, 2415253, 4931034, 7326194, 3812439, 3749196, 2516564, 2060179]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 170698469, 170456466, 161419067, 90954364, 90954364, 90954364, 170698469, 90954364, 90954364, 90954364, 129133695, 86638224, 58564276, 105142292, 107317063, 153766646, 184928576],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2228847, 2231772, 2382369, 4377029, 4377029, 4377029, 2228847, 4377029, 4377029, 4377029, 3014949, 4598124, 6899726, 3755079, 3679413, 2509886, 2056866]⟩,
⟨42118,109257799158,5600946736,0,0,0,0,[105309456, 105309456, 105309456, 105309456, 105309456, 105309456, 105309456, 105309456, 146404487, 146404487, 138360284, 77961490, 77961490, 77961490, 146404487, 77961490, 77961490, 77961490, 149884521, 74509038, 110379733, 102968153, 102968153, 160017943, 189205304],[3749263, 3749263, 3749263, 3749263, 3749263, 3749263, 3749263, 3749263, 2635438, 2635438, 2812203, 5138209, 5138209, 5138209, 2635438, 5138209, 5138209, 5138209, 2574577, 5379819, 3572856, 3837995, 3837995, 2405716, 2005178]⟩,
⟨0,170455493590,0,0,0,0,0,[250671239, 170456466, 202924353, 202924353, 250671239, 170456466, 170456466, 170456466, 129133695, 202924353, 129133695, 205259523, 205259523, 205259523, 202924353, 205259523, 205259523, 202924353, 202924353, 193345063, 121632880, 134953090, 145576717, 161375583, 190134112],[1445925, 2231772, 1839373, 1839373, 1445925, 2231772, 2231772, 2231772, 3014949, 1839373, 3014949, 1820131, 1820131, 1820131, 1839373, 1820131, 1820131, 1839373, 1839373, 1955146, 3225099, 2887073, 2653628, 2383093, 1993953]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 159429565, 159429565, 150669699, 84897445, 84897445, 84897445, 159429565, 84897445, 84897445, 84897445, 129133695, 80983932, 91530992, 105289721, 105289721, 157743929, 187649572],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2415521, 2415521, 2561493, 4701723, 4701723, 4701723, 2415521, 4701723, 4701723, 4701723, 3014949, 4934629, 4347886, 3749949, 3749949, 2443610, 2023980]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 157875919, 149201418, 84070116, 84070116, 84070116, 157875919, 84070116, 84070116, 84070116, 146945235, 80211600, 89969123, 105012802, 105012802, 157555496, 183535855],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2441410, 2585960, 4750960, 4750960, 4750960, 2441410, 4750960, 4750960, 4750960, 2623556, 4982460, 4426824, 3759584, 3759584, 2446750, 2073698]⟩,
⟨66735,120039657543,22586041813,0,0,0,0,[143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 151564967, 98410476, 98410476, 98410476, 184700353, 98410476, 98410476, 98410476, 184700353, 93598698, 62697192, 107095808, 109812736, 154265263, 185269697],[2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2546574, 4030786, 4030786, 4030786, 2059624, 4030786, 4030786, 4030786, 2059624, 4243383, 6434783, 3687111, 3592583, 2501577, 2052743]⟩]
private theorem success : checkAll pk2_28_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_0_0 lg mn ≤ 106612865300438402 := by decide +kernel
theorem cert : Cert pk2_28_12_0_0 ![5000000000000,1490000000000,0,0] 106612865300438402 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_0_0 106612865300438402 ≤ 109035144137374265 := by decide +kernel
end pk2_28_12_0_0_v

namespace pk2_28_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![265704626256,97979859035,2274817346,2595353],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1536335211],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2929704719,1116276021,191933282],
![0,0,0,0],
![729768195346,273873247293,68236942982,1760119300],
![6029120474122,218758370571,0,0],
![1189236410583,685470653584,0,0],
![42156681451084,0,64595848476,0],
![39141097520010,239463561899,14959944617,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1185371222599,107198839890,25179597784,507066425]
  | some i => match i.val with
    | 1 => ![379918035611,95398032784,13960787258,451680219]
    | 3 => ![375235372764,95436133774,13952203961,457173446]
    | 4 => ![375235372764,95436133774,13952203961,457173446]
    | 5 => ![943316149492,97930827258,18092156249,645607427]
    | 7 => ![1184147856840,99012589393,18714480889,623955207]
    | 9 => ![955009734599,98320670314,18316428039,637804475]
    | 10 => ![1413858824829,99556272475,19027253353,613073111]
    | 12 => ![978219304599,99196513529,18761571371,622316907]
    | 13 => ![1064393732599,102180958248,20414337074,568909187]
    | 15 => ![3169075911429,97163099959,17584618515,665462075]
    | 16 => ![3216673350699,166127183040,57024868169,583250674]
    | 17 => ![2538828434599,97933801533,18093869567,645547743]
    | 18 => ![2485190710870,97439130651,17789565059,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95396977240,13959778985,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 94392995, 94392995, 89206567, 50264976, 50264976, 50264976, 94392995, 50264976, 50264976, 50264976, 94713540, 50149894, 38966569, 88692991, 88692991, 151690028, 183493472],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 4203239, 4203239, 4465364, 8071968, 8071968, 8071968, 4203239, 8071968, 8071968, 8071968, 4187167, 8090113, 10470719, 4491320, 4491320, 2544490, 2074210]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 88684097, 88684097, 151676088, 183483935],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4491769, 4491769, 2544723, 2074325]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 88684097, 88684097, 151676088, 183483935],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4491769, 4491769, 2544723, 2074325]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 118412583, 118412583, 111906397, 63055592, 63055592, 63055592, 118412583, 63055592, 63055592, 63055592, 124902560, 62090267, 47840619, 92933231, 92974203, 152760641, 184225915],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3315322, 3315322, 3519740, 6397965, 6397965, 6397965, 3315322, 6397965, 6397965, 6397965, 3133492, 6497132, 8490562, 4277016, 4274946, 2526650, 2065358]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 122030748, 122030748, 115325762, 64982293, 64982293, 64982293, 115173298, 64982293, 64982293, 64982293, 128520725, 63888892, 53783266, 93619099, 93619099, 153477594, 184716407],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3213952, 3213952, 3401805, 6200037, 6200037, 6200037, 3406077, 6200037, 6200037, 6200037, 3032122, 6312361, 7534662, 4242352, 4242352, 2514703, 2059430]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 119716487, 119716487, 113138658, 63749931, 63749931, 63749931, 119716487, 63749931, 63749931, 63749931, 126206464, 62738450, 48129160, 93069616, 93206609, 152795452, 184249731],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3278790, 3278790, 3476867, 6326636, 6326636, 6326636, 3278790, 6326636, 6326636, 6326636, 3096961, 6430544, 8439919, 4270123, 4263200, 2526070, 2065070]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 123849194, 123849194, 117044293, 65950630, 65950630, 65950630, 123849194, 65950630, 65950630, 65950630, 130339171, 64792860, 59451501, 93943215, 93943215, 154161441, 185184250],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3163004, 3163004, 3353657, 6105208, 6105208, 6105208, 3163004, 6105208, 6105208, 6105208, 2988459, 6219497, 6797372, 4225971, 4225971, 2503307, 2053776]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 122304532, 122304532, 115584503, 65128085, 65128085, 65128085, 122304532, 65128085, 65128085, 65128085, 128794509, 64024993, 48701868, 93340320, 93667897, 152864547, 184297001],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3206281, 3206281, 3394556, 6185060, 6185060, 6185060, 3206281, 6185060, 6185060, 6185060, 3024452, 6298379, 8340710, 4256442, 4239886, 2524918, 2064499]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 131913633, 131913633, 124665631, 70245006, 70245006, 70245006, 129133695, 70245006, 70245006, 70245006, 129133695, 68801771, 50828267, 94345410, 95380608, 153121087, 184472509],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2953862, 2953862, 3140130, 5719475, 5719475, 5719475, 3014949, 5719475, 5719475, 5719475, 3014949, 5846249, 7983158, 4205644, 4158949, 2520644, 2062378]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 115461782, 115461782, 109117728, 61484268, 61484268, 61484268, 115461782, 61484268, 61484268, 61484268, 121951759, 60623395, 102762391, 92448257, 92448257, 159386701, 187519951],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3397994, 3397994, 3616764, 6562864, 6562864, 6562864, 3397994, 6562864, 6562864, 6562864, 3216165, 6662178, 3846699, 4301527, 4301527, 2416235, 2025547]⟩,
⟨0,166126396350,0,0,0,0,0,[250671239, 250671239, 250671239, 250671239, 250671239, 250671239, 202924353, 250671239, 146945235, 115173298, 146945235, 183590304, 183590304, 183590304, 170456466, 146945235, 183590304, 183590304, 129133695, 174612556, 103936881, 119448395, 133318982, 159528398, 188855970],[1445925, 1445925, 1445925, 1445925, 1445925, 1445925, 1839373, 1445925, 2623556, 3406077, 2623556, 2073040, 2073040, 2073040, 2231772, 2623556, 2073040, 2073040, 3014949, 2181543, 3797018, 3286301, 2922981, 2413874, 2009400]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 118422544, 118422544, 111915811, 63060897, 63060897, 63060897, 118422544, 63060897, 63060897, 63060897, 124912521, 62095219, 87210706, 92975978, 92975978, 157510461, 187475431],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3315043, 3315043, 3519412, 6397420, 6397420, 6397420, 3315043, 6397420, 6397420, 6397420, 3133213, 6496623, 4566235, 4274856, 4274856, 2447500, 2026085]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 116653330, 116653330, 108938277, 62118776, 62118776, 62118776, 116653330, 62118776, 62118776, 62118776, 103936881, 61215725, 85887171, 92660637, 92660637, 157350783, 187366189],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3364611, 3364611, 3623008, 6494203, 6494203, 6494203, 3364611, 6494203, 6494203, 6494203, 3797018, 6593844, 4642822, 4290793, 4290793, 2450161, 2027405]⟩,
⟨66735,107198053529,25178486512,0,0,0,0,[132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 146945235, 159618637, 146945235, 84998135, 84998135, 84998135, 129133695, 84998135, 84998135, 84998135, 129133695, 82574201, 53813449, 95756424, 100318702, 153481236, 184718899],[2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2623556, 2412370, 2623556, 4695731, 4695731, 4695731, 3014949, 4695731, 4695731, 4695731, 3014949, 4839987, 7530351, 4143052, 3950067, 2514642, 2059400]⟩]
private theorem success : checkAll pk2_28_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_12_0 lg mn ≤ 99495655317251915 := by decide +kernel
theorem cert : Cert pk2_28_12_12_0 ![5000000000000,1490000000000,0,0] 99495655317251915 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_12_0 99495655317251915 ≤ 101917934154187778 := by decide +kernel
end pk2_28_12_12_0_v

namespace pk2_28_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![733255172568,20382615496,8742632945,0],
![0,0,0,0],
![0,0,0,0],
![0,94881157741,0,1004658965],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9892303178,0,281020712],
![0,0,0,0],
![0,432370239720,77583624586,668991932],
![6797304475436,0,0,896604802],
![0,0,0,0],
![40299213726966,949591992980,60183893501,0],
![38408058643610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2228913933420,130304503910,26410400927,432325707]
  | some i => match i.val with
    | 1 => ![379918035611,113882893146,9823266256,451680206]
    | 3 => ![375235374035,114009576172,9794834461,457173444]
    | 4 => ![375235374035,114009576172,9794834461,457173444]
    | 5 => ![1826965646332,121996596998,21647719549,552666085]
    | 7 => ![1962443050780,123679672425,22808244558,505448635]
    | 9 => ![1833410278390,122087294478,21724081533,550083745]
    | 10 => ![2088561803920,124512055795,23298508948,494675191]
    | 12 => ![1835623589380,122118443129,21750306765,549196910]
    | 13 => ![2019322818412,125579039640,23926958596,480865483]
    | 15 => ![4298205738306,119584600853,19438252783,622698065]
    | 16 => ![5286831491420,292670005255,62840663586,383865567]
    | 17 => ![3405964329838,122784770365,22281150503,523787495]
    | 18 => ![3331082255420,122469146819,22045552021,531984205]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 130184903, 130184903, 123330220, 69492530, 69492530, 69492530, 130184903, 69492530, 69492530, 69492530, 130184903, 64873084, 46630904, 103657673, 103657689, 145831568, 177992547],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2991849, 2991849, 3177544, 5783510, 5783510, 5783510, 2991849, 5783510, 5783510, 5783510, 2991849, 6211256, 8719835, 3808828, 3808828, 2648028, 2140693]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 103628210, 103628226, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 103628210, 103628226, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 176372332, 176372332, 166979878, 94087693, 94087693, 94087693, 176372332, 94087693, 94087693, 94087693, 176372332, 87833309, 63174770, 111686303, 111890059, 147827509, 179358039],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2160274, 2160274, 2289705, 4218669, 4218669, 4218669, 2160274, 4218669, 4218669, 4218669, 2160274, 4534769, 6385722, 3527397, 3520308, 2608854, 2124190]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 183435247, 183435247, 173356388, 97680649, 97680649, 97680649, 170456466, 97680649, 97680649, 97680649, 146945235, 91187427, 66517743, 113092660, 113092676, 148230824, 179633960],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2074914, 2074914, 2196724, 4061657, 4061657, 4061657, 2231772, 4061657, 4061657, 4061657, 2623556, 4365250, 6053699, 3478467, 3478466, 2602133, 2120855]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 176816296, 176816296, 167399448, 94324108, 94324108, 94324108, 129133695, 94324108, 94324108, 94324108, 170456466, 88054008, 63333794, 111763222, 111969191, 147846695, 179371164],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2154909, 2154909, 2282713, 4206721, 4206721, 4206721, 3014949, 4206721, 4206721, 4206721, 2231772, 4523614, 6369385, 3524721, 3517555, 2608534, 2124031]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 186285621, 186285621, 176050148, 99198496, 99198496, 99198496, 186285621, 99198496, 99198496, 99198496, 186285621, 92604376, 69629789, 113600706, 113600722, 148606278, 179890821],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2040465, 2040465, 2164168, 3997452, 3997452, 3997452, 2040465, 3997452, 3997452, 3997452, 2040465, 4293637, 5771044, 3460791, 3460790, 2595877, 2117751]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 176968769, 176968769, 167543544, 94405301, 94405301, 94405301, 176968769, 94405301, 94405301, 94405301, 170456466, 88129804, 63388408, 111789638, 111996367, 147853284, 179375672],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2153066, 2153066, 2280312, 4202617, 4202617, 4202617, 2153066, 4202617, 4202617, 4202617, 2231772, 4519784, 6363775, 3523802, 3516610, 2608425, 2123977]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 189623722, 189623722, 179503169, 101144161, 101144161, 101144161, 170456466, 101144161, 101144161, 101144161, 189623722, 94420705, 67921283, 113982173, 114251965, 148400154, 179749805],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2000121, 2000121, 2122436, 3915150, 3915150, 3915150, 2231772, 3915150, 3915150, 3915150, 2000121, 4201839, 5926221, 3447519, 3438132, 2599312, 2119455]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 163842271, 163842271, 154839949, 87247238, 87247238, 87247238, 163842271, 87247238, 87247238, 87247238, 163842271, 81447566, 124153898, 109600441, 109600456, 155184361, 184386568],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2341989, 2341989, 2492001, 4564389, 4564389, 4564389, 2341989, 4564389, 4564389, 4564389, 2341989, 4907037, 3154468, 3599969, 3599969, 2486262, 2063416]⟩,
⟨0,292669224912,0,0,0,0,0,[250671239, 170456466, 250671239, 250671239, 170456466, 202924353, 202924353, 170456466, 202924353, 250671239, 202924353, 221620028, 221620028, 221620028, 250671239, 221620028, 221620028, 202924353, 202924353, 170456466, 148548745, 152981367, 154577048, 158127488, 186404609],[1445925, 2231772, 1445925, 1445925, 2231772, 1839373, 1839373, 2231772, 1839373, 1445925, 1839373, 1685315, 1685315, 1685315, 1445925, 1685315, 1685315, 1839373, 1839373, 2231772, 2596836, 2522972, 2496382, 2437218, 2039027]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 180370747, 180370747, 170460267, 96048779, 96048779, 96048779, 180370747, 96048779, 96048779, 96048779, 180370747, 89664034, 102137380, 112546449, 112546464, 152528169, 182573922],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2111950, 2111950, 2231726, 4130686, 4130686, 4130686, 2111950, 4130686, 4130686, 4130686, 2111950, 4442243, 3873137, 3497471, 3497470, 2530524, 2085323]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 179000989, 179000989, 169165770, 95319373, 95319373, 95319373, 146945235, 95319373, 95319373, 95319373, 146945235, 88983114, 100289623, 112302305, 112302321, 152305246, 182421413],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2128505, 2128505, 2253280, 4161540, 4161540, 4161540, 2623556, 4161540, 4161540, 4161540, 2623556, 4476657, 3951297, 3505965, 3505965, 2534238, 2087167]⟩,
⟨66735,130303715712,20513948393,0,0,0,0,[153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 202924353, 170456466, 193148457, 108832837, 108832837, 108832837, 204062340, 108832837, 108832837, 108832837, 115173298, 101598284, 73093049, 116483736, 116825480, 149024104, 180176671],[2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 1839373, 2231772, 1957522, 3626676, 3626676, 3626676, 1829996, 3626676, 3626676, 3626676, 3406077, 3895941, 5492611, 3369362, 3359788, 2588914, 2114296]⟩]
private theorem success : checkAll pk2_28_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_16_0_0 lg mn ≤ 112090730167635347 := by decide +kernel
theorem cert : Cert pk2_28_16_0_0 ![5000000000000,1490000000000,0,0] 112090730167635347 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_16_0_0 112090730167635347 ≤ 114513009004571210 := by decide +kernel
end pk2_28_16_0_0_v

namespace pk2_28_20_20_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![427949098442,16964594581,5360462846,0],
![617222059415,139758581168,0,0],
![0,0,0,0],
![0,0,0,1161544435],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,885288204,0],
![0,6023769043,0,744631570],
![163584530736,166306768807,11061828978,0],
![6894626443232,249763691306,68741523412,1018259062],
![38171647123567,0,0,0],
![0,970431806937,54830986001,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1185371222598,107198839890,25179597482,507066864]
  | some i => match i.val with
    | 1 => ![379917954010,95436243478,13952204032,451680044]
    | 3 => ![375235368612,95436243478,13952204032,457173641]
    | 4 => ![375235368612,95436243478,13952204032,457173641]
    | 5 => ![943316144517,97930827258,18092156249,645607427]
    | 7 => ![1184147856839,99012589393,18714480889,623955207]
    | 9 => ![955009734598,98320670314,18316427683,637804475]
    | 10 => ![1413858824828,99556272475,19027253438,613073111]
    | 12 => ![978219304598,99196513529,18761571568,622316907]
    | 13 => ![1064393732598,102180958248,20414336800,568909187]
    | 15 => ![3169075911428,97163178761,17584618526,665462284]
    | 16 => ![3705960192608,192468073228,51134020469,619906817]
    | 17 => ![2538828434598,97933801533,18093869733,645547743]
    | 18 => ![2485190710869,97439130651,17789565059,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44229434, 103628210, 103628244, 139497828, 172035335],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9202093, 3810075, 3810073, 2787206, 2212690]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44113891, 103628210, 103628244, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9225959, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44113891, 103628210, 103628244, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9225959, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 136352383, 136352383, 128860493, 72608642, 72608642, 72608642, 136352383, 72608642, 72608642, 72608642, 141499407, 70340693, 53103484, 107918316, 107918350, 140568441, 172777315],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 2856324, 2856324, 3022603, 5531197, 5531197, 5531197, 2856324, 5531197, 5531197, 5531197, 2743223, 5711853, 7631757, 3658494, 3658493, 2763680, 2203723]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 139970548, 139970548, 132279858, 74535343, 74535343, 74535343, 139970548, 74535343, 74535343, 74535343, 129133695, 72139318, 59046131, 108563212, 108563246, 141285394, 173267807],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2776819, 2776819, 2945815, 5377724, 5377724, 5377724, 2776819, 5377724, 5377724, 5377724, 3014949, 5568582, 6844137, 3636057, 3636056, 2747926, 2197795]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 137656287, 137656287, 130092754, 73302981, 73302981, 73302981, 137656287, 73302981, 73302981, 73302981, 142803311, 70988876, 53392025, 108116008, 108150756, 140603252, 172801131],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 2827672, 2827672, 2993874, 5475889, 5475889, 5475889, 2827672, 5475889, 5475889, 5475889, 2714571, 5660221, 7590544, 3651616, 3650407, 2762915, 2203435]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 141788994, 141788994, 133998390, 75503680, 75503680, 75503680, 141788994, 75503680, 75503680, 75503680, 146936018, 73043285, 64714366, 108887328, 108887363, 141969241, 173735650],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2736860, 2736860, 2908051, 5308335, 5308335, 5308335, 2736860, 5308335, 5308335, 5308335, 2623759, 5496575, 6227561, 3624780, 3624779, 2732899, 2192141]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 140244332, 140244332, 132538599, 74487935, 74487935, 74487935, 140244332, 74487935, 74487935, 74487935, 145391356, 72275419, 53964733, 108393025, 108612045, 140672347, 172848401],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2770802, 2770802, 2940129, 5381500, 5381500, 5381500, 2770802, 5381500, 5381500, 5381500, 2657701, 5557740, 7508743, 3641978, 3634358, 2761397, 2202864]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 149853433, 149853433, 141619728, 77660311, 77660311, 77660311, 149853433, 77660311, 77660311, 77660311, 155000457, 77052197, 56091132, 109421555, 110324755, 140928887, 173023909],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2575095, 2575095, 2740579, 5159057, 5159057, 5159057, 2575095, 5159057, 5159057, 5159057, 2489326, 5201149, 7215574, 3606193, 3574769, 2755760, 2200743]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 133401582, 133401582, 126071825, 71037318, 71037318, 71037318, 133401582, 71037318, 71037318, 71037318, 138548606, 68873821, 108025256, 107388112, 107392404, 147194501, 176071351],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 2921166, 2921166, 3100733, 5656363, 5656363, 5656363, 2921166, 5656363, 5656363, 5656363, 2808064, 5839705, 3654774, 3676942, 3676792, 2619402, 2163912]⟩,
⟨0,192467286670,0,0,0,0,0,[250671239, 250671239, 250671239, 250671239, 250671239, 297290763, 202924353, 250671239, 170456466, 146945235, 115173298, 174905436, 174905436, 170456466, 170456466, 170456466, 174905436, 170456466, 129133695, 165837410, 121273152, 140949849, 142158624, 148792799, 178403881],[1445925, 1445925, 1445925, 1445925, 1445925, 1206893, 1839373, 1445925, 2231772, 2623556, 3406077, 2178003, 2178003, 2231772, 2231772, 2231772, 2178003, 2231772, 3014949, 2308743, 3235177, 2755299, 2728738, 2592769, 2135722]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 136362344, 136362344, 128869907, 72613947, 72613947, 72613947, 129133695, 72613947, 72613947, 72613947, 141509368, 70345644, 92473571, 107920091, 107920126, 145318261, 176026831],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 2856106, 2856106, 3022339, 5530775, 5530775, 5530775, 3014949, 5530775, 5530775, 5530775, 2743004, 5711459, 4300248, 3658433, 3658432, 2659307, 2164450]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 134593130, 129133695, 127197903, 71671826, 71671826, 71671826, 129133695, 71671826, 71671826, 71671826, 129133695, 69466151, 91150036, 107604750, 107604784, 145158583, 175917589],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 2894982, 3014949, 3069184, 5605820, 5605820, 5605820, 3014949, 5605820, 5605820, 5605820, 3014949, 5785906, 4367140, 3669404, 3669403, 2662816, 2165770]⟩,
⟨66735,107198053529,25178486512,0,0,0,0,[132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 170456466, 146945235, 167802479, 82113908, 82113908, 82113908, 146945235, 82113908, 82113908, 82113908, 146945235, 82113908, 59076314, 110865477, 115262849, 141289036, 173270299],[2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2231772, 2623556, 2275997, 4867381, 4867381, 4867381, 2623556, 4867381, 4867381, 4867381, 2623556, 4867381, 6840655, 3555956, 3403568, 2747846, 2197765]⟩]
private theorem success : checkAll pk2_28_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_20_0 lg mn ≤ 98345967919952490 := by decide +kernel
theorem cert : Cert pk2_28_20_20_0 ![5000000000000,1490000000000,0,0] 98345967919952490 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_20_0 98345967919952490 ≤ 100768246756888353 := by decide +kernel
end pk2_28_20_20_0_v

namespace pk2_28_20_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![427949098442,12472940617,5360462846,0],
![0,0,0,0],
![0,144250235132,0,0],
![617222059415,0,0,1161544435],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,885288204,0],
![0,6023769043,0,193533032],
![163584530736,166306768807,79803352390,1569357600],
![6894626443232,249763691306,0,0],
![0,0,0,0],
![40299213726966,954437870043,60183893501,0],
![38408058643610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1185371222599,107198839890,25179597426,507066864]
  | some i => match i.val with
    | 1 => ![379917954011,95436323747,13952204399,451680044]
    | 3 => ![375235368612,95436323747,13952204399,457173446]
    | 4 => ![375235368612,95436323747,13952204399,457173446]
    | 5 => ![943316144517,97930827258,18092156249,645607427]
    | 7 => ![1184147856839,99012589393,18714480889,623955207]
    | 9 => ![955009734599,98320670314,18316427658,637804475]
    | 10 => ![1413858824829,99556272475,19027253284,613073111]
    | 12 => ![978219304599,99196513529,18761571434,622316907]
    | 13 => ![1064393732599,102180959517,20414336800,568909187]
    | 15 => ![3169075911429,97163178761,17584618799,665462284]
    | 16 => ![3705960192609,192468073228,51134020469,585846027]
    | 17 => ![2538828434599,97933801533,18093869564,645547743]
    | 18 => ![2485190710869,97439130651,17789565059,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44229434, 103628210, 103628226, 145831568, 177983010],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9202093, 3810075, 3810074, 2648028, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44113891, 103628210, 103628226, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9225959, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 115173298, 58375513, 44113891, 103628210, 103628226, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3406077, 6921502, 9225959, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 136352383, 136352383, 128860493, 72608642, 72608642, 72608642, 136352383, 72608642, 72608642, 72608642, 141499407, 70340693, 53103484, 107918316, 107918331, 146902181, 178724990],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 2856324, 2856324, 3022603, 5531197, 5531197, 5531197, 2856324, 5531197, 5531197, 5531197, 2743223, 5711853, 7631757, 3658494, 3658494, 2624502, 2131841]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 139970548, 139970548, 132279858, 74535343, 74535343, 74535343, 129133695, 74535343, 74535343, 74535343, 145117572, 72139318, 59046131, 108563212, 108563227, 147619134, 179215482],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2776819, 2776819, 2945815, 5377724, 5377724, 5377724, 3014949, 5377724, 5377724, 5377724, 2663717, 5568582, 6844137, 3636057, 3636057, 2612326, 2125913]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 137656287, 137656287, 130092754, 73302981, 73302981, 73302981, 115173298, 73302981, 73302981, 73302981, 142803311, 70988876, 53392025, 108116008, 108150737, 146936992, 178748806],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 2827672, 2827672, 2993874, 5475889, 5475889, 5475889, 3406077, 5475889, 5475889, 5475889, 2714571, 5660221, 7590544, 3651616, 3650408, 2623737, 2131553]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 141788994, 141788994, 133998390, 75503680, 75503680, 75503680, 141788994, 75503680, 75503680, 75503680, 146936018, 73043285, 64714366, 108887328, 108887344, 148302981, 179683325],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2736860, 2736860, 2908051, 5308335, 5308335, 5308335, 2736860, 5308335, 5308335, 5308335, 2623759, 5496575, 6227561, 3624780, 3624780, 2600931, 2120258]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 140244332, 140244332, 132538599, 74487935, 74487935, 74487935, 129133695, 74487935, 74487935, 74487935, 145391356, 72275419, 53964733, 108393025, 108612026, 147006087, 178796076],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2770802, 2770802, 2940129, 5381500, 5381500, 5381500, 3014949, 5381500, 5381500, 5381500, 2657701, 5557740, 7508743, 3641978, 3634359, 2622542, 2130982]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 149853433, 149853433, 141619728, 77660311, 77660311, 77660311, 146945235, 77660311, 77660311, 77660311, 146945235, 77052197, 56091132, 109421555, 110324736, 147262627, 178971584],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2575095, 2575095, 2740579, 5159057, 5159057, 5159057, 2623556, 5159057, 5159057, 5159057, 2623556, 5201149, 7215574, 3606193, 3574770, 2618267, 2128860]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 133401582, 133401582, 126071825, 71037318, 71037318, 71037318, 133401582, 71037318, 71037318, 71037318, 138548606, 68873821, 108025256, 107388112, 107392386, 153528241, 182019026],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 2921166, 2921166, 3100733, 5656363, 5656363, 5656363, 2921166, 5656363, 5656363, 5656363, 2808064, 5839705, 3654774, 3676942, 3676793, 2513859, 2092030]⟩,
⟨0,192467286670,0,0,0,0,0,[297290763, 297290763, 297290763, 297290763, 297290763, 250671239, 202924353, 250671239, 146945235, 115173298, 170456466, 174905436, 174905436, 170456466, 129133695, 146945235, 174905436, 170456466, 170456466, 165837410, 121273152, 140949849, 142158605, 155126539, 184351556],[1206893, 1206893, 1206893, 1206893, 1206893, 1445925, 1839373, 1445925, 2623556, 3406077, 2231772, 2178003, 2178003, 2231772, 3014949, 2623556, 2178003, 2231772, 2231772, 2308743, 3235177, 2755299, 2728738, 2487225, 2063839]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 136362344, 136362344, 128869907, 72613947, 72613947, 72613947, 115173298, 72613947, 72613947, 72613947, 129133695, 70345644, 92473571, 107920091, 107920107, 151652001, 181974506],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 2856106, 2856106, 3022339, 5530775, 5530775, 5530775, 3406077, 5530775, 5530775, 5530775, 3014949, 5711459, 4300248, 3658433, 3658432, 2545124, 2092568]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 134593130, 115173298, 127197903, 71671826, 71671826, 71671826, 134593130, 71671826, 71671826, 71671826, 139740154, 69466151, 91150036, 107604750, 107604765, 151492323, 181865264],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 2894982, 3406077, 3069184, 5605820, 5605820, 5605820, 2894982, 5605820, 5605820, 5605820, 2781881, 5785906, 4367140, 3669404, 3669404, 2547785, 2093888]⟩,
⟨66735,107198053529,25178486512,0,0,0,0,[132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 146945235, 82113908, 82113908, 82113908, 170456466, 82113908, 82113908, 82113908, 170456466, 82113908, 59076314, 110865477, 115262830, 147622776, 179217974],[2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2623556, 4867381, 4867381, 4867381, 2231772, 4867381, 4867381, 4867381, 2231772, 4867381, 6840655, 3555956, 3403568, 2612266, 2125883]⟩]
private theorem success : checkAll pk2_28_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_4_0 lg mn ≤ 100248021818613234 := by decide +kernel
theorem cert : Cert pk2_28_20_4_0 ![5000000000000,1490000000000,0,0] 100248021818613234 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_4_0 100248021818613234 ≤ 102670300655549097 := by decide +kernel
end pk2_28_20_4_0_v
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

namespace pk2_28_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7753555698,3841482014,414417335],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![304154465580,14528731748,7340729899,0],
![0,0,0,0],
![0,0,0,0],
![0,77192881516,0,1134854348],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8625497443,0,0],
![0,0,0,300729966],
![233569003416,221964104873,72063765536,850350607],
![6386292467792,232499454138,0,817921060],
![0,0,0,0],
![40905757438182,712687851472,50910497635,0],
![38408058643610,239531111227,16214042949,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2228913933420,130304503910,26410401009,432325707]
  | some i => match i.val with
    | 1 => ![379918035611,113882893145,9823266167,451680280]
    | 3 => ![375235368612,113920994006,9814682870,457173505]
    | 4 => ![375235368612,113920994006,9814682870,457173505]
    | 5 => ![1826965646332,121996596998,21647719599,543145890]
    | 7 => ![1962443050780,123679672425,22808244564,505448239]
    | 9 => ![1833410278390,122087294478,21724081381,540563550]
    | 10 => ![2088561803920,124512055795,23298508954,494675191]
    | 12 => ![1835623589380,122118443129,21750306819,539676715]
    | 13 => ![2019322818412,125579039640,23926958889,480865483]
    | 15 => ![4298205937420,119584604544,19438252704,621877345]
    | 16 => ![4892314229590,270695875855,67590515008,383865567]
    | 17 => ![3405964324414,122784773103,22281150424,517030719]
    | 18 => ![3331082255420,122469146819,22045552057,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 100624369, 100624369, 100624369, 65032369, 65032369, 65032369, 100624369, 65032369, 65032369, 65032369, 100624369, 60709408, 41806058, 96444724, 96444739, 145831568, 177992547],[5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 3937138, 3937138, 3937138, 6194893, 6194893, 6194893, 3937138, 6194893, 6194893, 6194893, 3937138, 6652255, 9747562, 4113937, 4113937, 2648028, 2140693]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 96388836, 96435845, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4116301, 4114313, 2648334, 2140808]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 96388836, 96435845, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4116301, 4114313, 2648334, 2140808]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 146811798, 146811798, 146811798, 89747451, 89747451, 89747451, 146811798, 89747451, 89747451, 89747451, 146811798, 83781580, 58349925, 104446929, 104717249, 147827509, 179358039],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2626488, 2626488, 2626488, 4438027, 4438027, 4438027, 2626488, 4438027, 4438027, 4438027, 2626488, 4768132, 6924796, 3779272, 3769867, 2608854, 2124190]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 156144761, 156144761, 156144761, 93340407, 93340407, 93340407, 156144761, 93340407, 93340407, 93340407, 146945235, 87135698, 61692897, 105919850, 105919865, 148230824, 179633960],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2470258, 2470258, 2470258, 4256438, 4256438, 4256438, 2470258, 4256438, 4256438, 4256438, 2623556, 4570026, 6538796, 3728026, 3728025, 2602133, 2120855]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 147255762, 146945235, 147255762, 89983865, 89983865, 89983865, 147255762, 89983865, 89983865, 89983865, 129133695, 84002279, 58508948, 104523848, 104796380, 147846695, 179371164],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2618382, 2623556, 2618382, 4426079, 4426079, 4426079, 2618382, 4426079, 4426079, 4426079, 3014949, 4754998, 6906109, 3776596, 3767114, 2608534, 2124031]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 164833023, 164833023, 164833023, 94858253, 94858253, 94858253, 164833023, 94858253, 94858253, 94858253, 164833023, 88552647, 64804944, 106427896, 106427911, 148606278, 179890821],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2325479, 2325479, 2325479, 4181045, 4181045, 4181045, 2325479, 4181045, 4181045, 4181045, 2325479, 4498413, 6218256, 3710350, 3710349, 2595877, 2117751]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 147408235, 147408235, 147408235, 90065058, 90065058, 90065058, 147408235, 90065058, 90065058, 90065058, 129133695, 84078075, 58563562, 104550264, 104823557, 147853284, 179375672],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2615841, 2615841, 2615841, 4421975, 4421975, 4421975, 2615841, 4421975, 4421975, 4421975, 3014949, 4750487, 6899808, 3775677, 3766168, 2608425, 2123977]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 160063188, 160063188, 160063188, 96803919, 96803919, 96803919, 160063188, 96803919, 96803919, 96803919, 160063188, 90368976, 63096437, 106742799, 107079155, 148400154, 179749805],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2404962, 2404962, 2404962, 4098743, 4098743, 4098743, 2404962, 4098743, 4098743, 4098743, 2404962, 4406615, 6393769, 3699393, 3687691, 2599312, 2119455]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 155691672, 155691672, 147137185, 82906996, 82906996, 82906996, 155691672, 82906996, 82906996, 82906996, 155691672, 77395837, 119329052, 102427630, 102427646, 155184361, 184391115],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2477808, 2477808, 2620357, 4820181, 4820181, 4820181, 2477808, 4820181, 4820181, 4820181, 2477808, 5177363, 3289645, 3860859, 3860859, 2486262, 2063361]⟩,
⟨0,270695095512,0,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 250671239, 202924353, 202924353, 250671239, 202924353, 170456466, 250671239, 231985208, 231985208, 231985208, 170456466, 231985208, 231985208, 202924353, 170456466, 202924353, 133988986, 141033253, 152326363, 156953015, 185601111],[2231772, 2231772, 1839373, 2231772, 1445925, 1839373, 1839373, 1445925, 1839373, 2231772, 1445925, 1599903, 1599903, 1599903, 2231772, 1599903, 1599903, 1839373, 2231772, 1839373, 2908258, 2753467, 2533887, 2456789, 2048738]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 172220148, 172220148, 162757503, 91708537, 91708537, 91708537, 170456466, 91708537, 91708537, 91708537, 172220148, 85612305, 97312534, 105373638, 105373654, 152528169, 182573922],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2210457, 2210457, 2360065, 4338913, 4338913, 4338913, 2231772, 4338913, 4338913, 4338913, 2210457, 4659180, 4077229, 3747030, 3747029, 2530524, 2085323]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 170850390, 170850390, 161463006, 90979130, 90979130, 90979130, 170456466, 90979130, 90979130, 90979130, 146945235, 84931385, 95464777, 105129495, 105129510, 152305246, 182421413],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2227011, 2227011, 2381636, 4375778, 4375778, 4375778, 2231772, 4375778, 4375778, 4375778, 2623556, 4699704, 4155389, 3755524, 3755524, 2534238, 2087167]⟩,
⟨66735,130303715712,20513948393,0,0,0,0,[153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 174501806, 174501806, 174501806, 104492595, 104492595, 104492595, 174501806, 104492595, 104492595, 104492595, 146945235, 97546555, 68268203, 109244362, 109652670, 149024104, 180176671],[2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2182881, 2182881, 2182881, 3777683, 3777683, 3777683, 2182881, 3777683, 3777683, 3777683, 2623556, 4067330, 5894711, 3612358, 3598152, 2588914, 2114296]⟩]
private theorem success : checkAll pk2_28_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_0_0 lg mn ≤ 110758142659989937 := by decide +kernel
theorem cert : Cert pk2_28_24_0_0 ![5000000000000,1490000000000,0,0] 110758142659989937 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_0_0 110758142659989937 ≤ 113180421496925800 := by decide +kernel
end pk2_28_24_0_0_v

namespace pk2_28_24_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7791901190,3824732768,415576691],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12178928880,6300369399,46358142],
![0,0,0,0],
![0,0,0,0],
![0,46798805265,0,1195932000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6587587198,0,317422821],
![422650337782,493559072369,64935329367,960104731],
![5790673600103,0,0,982690574],
![0,0,0,0],
![39488882833686,733426100816,52967235204,0],
![37615316822010,230460374469,16981360777,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2228913933419,130304503910,26410401292,432325707]
  | some i => match i.val with
    | 1 => ![379917954010,113882685133,9823265960,451680682]
    | 3 => ![375235368612,113882685133,9823265889,457173631]
    | 4 => ![375235368612,113882685133,9823265889,457173631]
    | 5 => ![1826965646331,121996596998,21647719565,534353699]
    | 7 => ![1962443050779,123679672425,22808244467,505448239]
    | 9 => ![1833410278389,122087294478,21724081442,532214191]
    | 10 => ![2088561803919,124512055795,23298508857,494675191]
    | 12 => ![1835623589379,122118443129,21750306835,531479407]
    | 13 => ![2019322818411,125579039640,23926958676,480865483]
    | 15 => ![4298205937419,119584600529,19438252547,598773719]
    | 16 => ![4810621925319,233832709069,68574063589,451252415]
    | 17 => ![3405964324414,122784771582,22281150415,517030719]
    | 18 => ![3331082255419,122469146819,22045552248,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79671320, 79671320, 79671320, 61759600, 61759600, 61759600, 79671320, 61759600, 61759600, 61759600, 79671320, 57654193, 38966569, 87962293, 87962327, 139497828, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5019858, 5019858, 5019858, 6531101, 6531101, 6531101, 5019858, 6531101, 6531101, 6531101, 5019858, 7014359, 10470719, 4528250, 4528248, 2787206, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 87906405, 87962327, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4531074, 4528248, 2787512, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 87906405, 87962327, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4531074, 4528248, 2787512, 2212690]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 86526538, 86526538, 86526538, 125858749, 86526538, 86526538, 86526538, 125858749, 80774774, 55510436, 95964498, 96252193, 141493769, 173410364],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 4604771, 4604771, 4604771, 3106703, 4604771, 4604771, 4604771, 3106703, 4947077, 7290328, 4134251, 4122081, 2743347, 2196072]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 135191712, 135191712, 135191712, 90119494, 90119494, 90119494, 135191712, 90119494, 90119494, 90119494, 129133695, 84128892, 58853408, 97454775, 97454810, 141897084, 173686285],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2881829, 2881829, 2881829, 4419224, 4419224, 4419224, 2881829, 4419224, 4419224, 4419224, 3014949, 4747462, 6866371, 4071212, 4071210, 2734485, 2192737]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 86762952, 86762952, 86762952, 126302713, 86762952, 86762952, 86762952, 126302713, 80995473, 55669459, 96041417, 96331325, 141512955, 173423489],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 4590701, 4590701, 4590701, 3094264, 4590701, 4590701, 4590701, 3094264, 4933942, 7269857, 4130997, 4118734, 2742926, 2195913]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 143879974, 143879974, 143879974, 91637340, 91637340, 91637340, 143879974, 91637340, 91637340, 91637340, 143879974, 85545841, 61965455, 97962821, 97962856, 142272538, 173943146],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2690912, 2690912, 2690912, 4342511, 4342511, 4342511, 2690912, 4342511, 4342511, 4342511, 2690912, 4663135, 6509953, 4049721, 4049720, 2726234, 2189633]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 86844145, 86844145, 86844145, 126455186, 86844145, 86844145, 86844145, 126455186, 81071269, 55724073, 96067833, 96358501, 141519544, 173427997],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 4585869, 4585869, 4585869, 3089992, 4585869, 4585869, 4585869, 3089992, 4929431, 7262827, 4129880, 4117584, 2742781, 2195859]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 93583006, 93583006, 93583006, 139110139, 93583006, 93583006, 93583006, 139110139, 87362170, 60256948, 98260368, 98614099, 142066414, 173802130],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 4244177, 4244177, 4244177, 2795725, 4244177, 4244177, 4244177, 2795725, 4558580, 6704453, 4037135, 4022172, 2730764, 2191337]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 146945235, 149643065, 141420918, 79686083, 79686083, 79686083, 149643065, 79686083, 79686083, 79686083, 149643065, 74389031, 116489563, 93962556, 93962590, 148850621, 178443440],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2623556, 2578600, 2744948, 5018836, 5018836, 5018836, 2578600, 5018836, 5018836, 5018836, 2578600, 5389378, 3369199, 4224994, 4224992, 2591805, 2135243]⟩,
⟨0,233831925455,0,0,0,0,0,[250671239, 170456466, 250671239, 202924353, 202924353, 146945235, 170456466, 202924353, 202924353, 250671239, 170456466, 231809337, 170456466, 231809337, 250671239, 231809337, 231809337, 202924353, 146945235, 202924353, 129133695, 131575786, 144880529, 150376078, 179487057],[1445925, 2231772, 1445925, 1839373, 1839373, 2623556, 2231772, 1839373, 1839373, 1445925, 2231772, 1601352, 2231772, 1601352, 1445925, 1601352, 1601352, 1839373, 2623556, 1839373, 3014949, 2961286, 2668926, 2566386, 2122631]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 166171541, 166171541, 157041236, 88487624, 88487624, 88487624, 166171541, 88487624, 88487624, 88487624, 115173298, 82605499, 94473045, 96908564, 96908598, 146194429, 176626247],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2303175, 2303175, 2455319, 4501699, 4501699, 4501699, 2303175, 4501699, 4501699, 4501699, 3406077, 4838124, 4199194, 4094317, 4094315, 2640054, 2157206]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 164801783, 164801783, 146945235, 87758217, 87758217, 87758217, 164801783, 87758217, 87758217, 87758217, 129133695, 81924578, 92625288, 96664421, 96664455, 145971506, 176473738],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2326000, 2326000, 2623556, 4538564, 4538564, 4538564, 2326000, 4538564, 4538564, 4538564, 3014949, 4878648, 4292580, 4104644, 4104643, 2644953, 2159049]⟩,
⟨66735,130303715712,20513948393,0,0,0,0,[153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 101271682, 101271682, 101271682, 129133695, 101271682, 101271682, 101271682, 129133695, 94539749, 65428714, 100761931, 101187615, 142690364, 174228996],[2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 3909756, 3909756, 3909756, 3014949, 3909756, 3909756, 3909756, 3014949, 4195822, 6154177, 3931319, 3913312, 2717053, 2186178]⟩]
private theorem success : checkAll pk2_28_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_24_0 lg mn ≤ 107334430884553517 := by decide +kernel
theorem cert : Cert pk2_28_24_24_0 ![5000000000000,1490000000000,0,0] 107334430884553517 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_24_0 107334430884553517 ≤ 109756709721489380 := by decide +kernel
end pk2_28_24_24_0_v

namespace pk2_28_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7791901190,3824732768,415576691],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12178928880,6300369399,0],
![0,0,0,0],
![0,0,0,46358142],
![0,46798805265,0,1195932000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6587587198,0,317422821],
![422650337782,282979146860,11887548001,1942795305],
![5790673600103,210579925510,53047781366,0],
![0,0,0,0],
![41616449437086,708374127478,75301503480,0],
![38408058643611,239518410913,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2228913933418,130304503910,26410401123,432325707]
  | some i => match i.val with
    | 1 => ![379917954010,113882765401,9823265960,451680682]
    | 3 => ![375235368612,113882765401,9823265889,457173444]
    | 4 => ![375235368612,113882765401,9823265889,457173444]
    | 5 => ![1826965646331,121996596998,21647719858,534353699]
    | 7 => ![1962443050779,123679672425,22808244393,505448239]
    | 9 => ![1833410278389,122087294478,21724081419,532214191]
    | 10 => ![2088561803919,124512055795,23298508747,494675191]
    | 12 => ![1835623589379,122118443129,21750307078,531479407]
    | 13 => ![2019322818411,125579039640,23926958676,480865483]
    | 15 => ![4298205937418,119584600529,19438252547,598773719]
    | 16 => ![4810621925319,266260265065,68574063589,383865567]
    | 17 => ![3405964324414,122784771582,22281150683,517030719]
    | 18 => ![3331082144799,122469146819,22045552248,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79671320, 79671320, 79671320, 61759600, 61759600, 61759600, 79671320, 61759600, 61759600, 61759600, 79671320, 57654193, 38966569, 87962293, 87962308, 145831568, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5019858, 5019858, 5019858, 6531101, 6531101, 6531101, 5019858, 6531101, 6531101, 6531101, 5019858, 7014359, 10470719, 4528250, 4528249, 2648028, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 87906405, 87962308, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4531074, 4528249, 2648334, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 87906405, 87962308, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4531074, 4528249, 2648334, 2140808]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 86526538, 86526538, 86526538, 125858749, 86526538, 86526538, 86526538, 125858749, 80774774, 55510436, 95964498, 96252175, 147827509, 179358039],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 4604771, 4604771, 4604771, 3106703, 4604771, 4604771, 4604771, 3106703, 4947077, 7290328, 4134251, 4122082, 2608854, 2124190]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 135191712, 135191712, 135191712, 90119494, 90119494, 90119494, 135191712, 90119494, 90119494, 90119494, 135191712, 84128892, 58853408, 97454775, 97454791, 148230824, 179633960],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2881829, 2881829, 2881829, 4419224, 4419224, 4419224, 2881829, 4419224, 4419224, 4419224, 2881829, 4747462, 6866371, 4071212, 4071211, 2602133, 2120855]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 86762952, 86762952, 86762952, 126302713, 86762952, 86762952, 86762952, 115173298, 80995473, 55669459, 96041417, 96331306, 147846695, 179371164],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 4590701, 4590701, 4590701, 3094264, 4590701, 4590701, 4590701, 3406077, 4933942, 7269857, 4130997, 4118735, 2608534, 2124031]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 143879974, 143879974, 143879974, 91637340, 91637340, 91637340, 143879974, 91637340, 91637340, 91637340, 129133695, 85545841, 61965455, 97962821, 97962837, 148606278, 179890821],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2690912, 2690912, 2690912, 4342511, 4342511, 4342511, 2690912, 4342511, 4342511, 4342511, 3014949, 4663135, 6509953, 4049721, 4049721, 2595877, 2117751]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 86844145, 86844145, 86844145, 126455186, 86844145, 86844145, 86844145, 126455186, 81071269, 55724073, 96067833, 96358483, 147853284, 179375672],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 4585869, 4585869, 4585869, 3089992, 4585869, 4585869, 4585869, 3089992, 4929431, 7262827, 4129880, 4117585, 2608425, 2123977]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 93583006, 93583006, 93583006, 139110139, 93583006, 93583006, 93583006, 129133695, 87362170, 60256948, 98260368, 98614080, 148400154, 179749805],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 4244177, 4244177, 4244177, 2795725, 4244177, 4244177, 4244177, 3014949, 4558580, 6704453, 4037135, 4022173, 2599312, 2119455]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 149643065, 149643065, 141420918, 79686083, 79686083, 79686083, 149643065, 79686083, 79686083, 79686083, 149643065, 74389031, 116489563, 93962556, 93962571, 155184361, 184391115],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2578600, 2578600, 2744948, 5018836, 5018836, 5018836, 2578600, 5018836, 5018836, 5018836, 2578600, 5389378, 3369199, 4224994, 4224993, 2486262, 2063361]⟩,
⟨0,266259484722,0,0,0,0,0,[170456466, 202924353, 250671239, 202924353, 250671239, 170456466, 170456466, 202924353, 202924353, 170456466, 250671239, 170456466, 202924353, 231809337, 170456466, 231809337, 231809337, 170456466, 250671239, 202924353, 129133695, 131575786, 144880510, 156709818, 185434732],[2231772, 1839373, 1445925, 1839373, 1445925, 2231772, 2231772, 1839373, 1839373, 2231772, 1445925, 2231772, 1839373, 1601352, 2231772, 1601352, 1601352, 2231772, 1445925, 1839373, 3014949, 2961286, 2668927, 2460842, 2050748]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 166171541, 166171541, 157041236, 88487624, 88487624, 88487624, 166171541, 88487624, 88487624, 88487624, 115173298, 82605499, 94473045, 96908564, 96908580, 152528169, 182573922],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2303175, 2303175, 2455319, 4501699, 4501699, 4501699, 2303175, 4501699, 4501699, 4501699, 3406077, 4838124, 4199194, 4094317, 4094316, 2530524, 2085323]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 164801783, 164801783, 155746740, 87758217, 87758217, 87758217, 129133695, 87758217, 87758217, 87758217, 146945235, 81924578, 92625288, 96664421, 96664436, 152305246, 177983010],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2326000, 2326000, 2476890, 4538564, 4538564, 4538564, 3014949, 4538564, 4538564, 4538564, 2623556, 4878648, 4292580, 4104644, 4104643, 2534238, 2140808]⟩,
⟨66735,130303715712,20513948393,0,0,0,0,[153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 101271682, 101271682, 101271682, 146945235, 101271682, 101271682, 101271682, 146945235, 94539749, 65428714, 100761931, 101187596, 149024104, 180176671],[2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 3909756, 3909756, 3909756, 2623556, 3909756, 3909756, 3909756, 2623556, 4195822, 6154177, 3931319, 3913313, 2588914, 2114296]⟩]
private theorem success : checkAll pk2_28_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_8_0 lg mn ≤ 109286631758281333 := by decide +kernel
theorem cert : Cert pk2_28_24_8_0 ![5000000000000,1490000000000,0,0] 109286631758281333 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_8_0 109286631758281333 ≤ 111708910595217196 := by decide +kernel
end pk2_28_24_8_0_v

namespace pk2_28_28_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![265704626256,97979859035,2274817346,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1538930563],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2929704719,1116276021,0],
![0,0,0,191933282],
![729768195346,273873247293,12166069045,587893958],
![5790673600102,210611080130,55320399204,1199678224],
![41616449437086,0,0,0],
![0,947874084085,75355435326,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1185371222599,107198839890,25179597426,507066415]
  | some i => match i.val with
    | 1 => ![379918035611,95398105998,13960787258,451680220]
    | 3 => ![375235372764,95436133774,13952204398,457173632]
    | 4 => ![375235372764,95436133774,13952204398,457173632]
    | 5 => ![943316144518,97930827258,18092156248,645607427]
    | 7 => ![1184147856840,99012589393,18714480888,623955207]
    | 9 => ![955009734599,98320670314,18316427600,637804475]
    | 10 => ![1413858824830,99556272475,19027253353,613073111]
    | 12 => ![978219304599,99196513529,18761571398,622316907]
    | 13 => ![1064393732599,102180958248,20414336729,571504704]
    | 15 => ![3167870330440,97069441562,17625522458,668404214]
    | 16 => ![3164277000599,209706811222,57655703398,451252415]
    | 17 => ![2538828434599,97933801533,18093869567,645547743]
    | 18 => ![2485190710870,97439130651,17789565058,660112934]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95396977240,13959778985,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 94392995, 94392995, 89206567, 50264976, 50264976, 50264976, 94392995, 50264976, 50264976, 50264976, 94713540, 50149894, 38966569, 87915299, 87915315, 145831568, 177992547],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 4203239, 4203239, 4465364, 8071968, 8071968, 8071968, 4203239, 8071968, 8071968, 8071968, 4187167, 8090113, 10470719, 4530625, 4530624, 2648028, 2140693]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 87906405, 87906421, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4531074, 4531074, 2648334, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 87906405, 87906421, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4531074, 4531074, 2648334, 2140808]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 118412583, 118412583, 111906397, 63055592, 63055592, 63055592, 118412583, 63055592, 63055592, 63055592, 124902560, 62090267, 47840619, 92196511, 92196526, 146902181, 178724990],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3315322, 3315322, 3519740, 6397965, 6397965, 6397965, 3315322, 6397965, 6397965, 6397965, 3133492, 6497132, 8490562, 4314251, 4314250, 2624502, 2131841]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 122030748, 122030748, 115325762, 64982293, 64982293, 64982293, 122030748, 64982293, 64982293, 64982293, 128520725, 63888892, 53783266, 92841407, 92841422, 147619134, 179215482],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3213952, 3213952, 3401805, 6200037, 6200037, 6200037, 3213952, 6200037, 6200037, 6200037, 3032122, 6312361, 7534662, 4281657, 4281656, 2612326, 2125913]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 119716487, 119716487, 113138658, 63749931, 63749931, 63749931, 115173298, 63749931, 63749931, 63749931, 126206464, 62738450, 48129160, 92394203, 92428932, 146936992, 178748806],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3278790, 3278790, 3476867, 6326636, 6326636, 6326636, 3406077, 6326636, 6326636, 6326636, 3096961, 6430544, 8439919, 4304259, 4302504, 2623737, 2131553]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 123849194, 123849194, 117044293, 65950630, 65950630, 65950630, 123849194, 65950630, 65950630, 65950630, 115173298, 64792860, 59451501, 93165523, 93165539, 148302981, 179683325],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3163004, 3163004, 3353657, 6105208, 6105208, 6105208, 3163004, 6105208, 6105208, 6105208, 3406077, 6219497, 6797372, 4265276, 4265275, 2600931, 2120258]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 122304532, 122304532, 115584503, 65128085, 65128085, 65128085, 122304532, 65128085, 65128085, 65128085, 128794509, 64024993, 48701868, 92671220, 92890221, 147006087, 178796076],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3206281, 3206281, 3394556, 6185060, 6185060, 6185060, 3206281, 6185060, 6185060, 6185060, 3024452, 6298379, 8340710, 4290259, 4279190, 2622542, 2130982]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 131913633, 131913633, 124665631, 70245006, 70245006, 70245006, 131913633, 70245006, 70245006, 70245006, 138403610, 68801771, 50828267, 93699750, 94602931, 147262627, 178971584],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2953862, 2953862, 3140130, 5719475, 5719475, 5719475, 2953862, 5719475, 5719475, 5719475, 2811251, 5846249, 7983158, 4238276, 4192629, 2618267, 2128860]⟩,
⟨42118,97068658751,8245066100,0,0,0,0,[101831797, 101831797, 101831797, 101831797, 101831797, 101831797, 101831797, 101831797, 115699595, 115699595, 109342474, 61610905, 61610905, 61610905, 115699595, 61610905, 61610905, 61610905, 122189572, 60741614, 102732643, 91712952, 91712968, 153524652, 182064475],[3886063, 3886063, 3886063, 3886063, 3886063, 3886063, 3886063, 3886063, 3391332, 3391332, 3608945, 6548255, 6548255, 6548255, 3391332, 6548255, 6548255, 6548255, 3209502, 6648540, 3847957, 4338690, 4338689, 2513919, 2091480]⟩,
⟨0,209706024897,0,0,0,0,0,[250671239, 250671239, 327800809, 250671239, 327800809, 327800809, 202924353, 170456466, 170456466, 146945235, 202924353, 185543354, 185543354, 185543354, 146945235, 185543354, 185543354, 170456466, 170456466, 176435778, 102643972, 118762809, 133195021, 153513954, 183248332],[1445925, 1445925, 1050459, 1445925, 1050459, 1050459, 1839373, 2231772, 2231772, 2623556, 1839373, 2049436, 2049436, 2049436, 2623556, 2049436, 2049436, 2231772, 2231772, 2159508, 3851708, 3305510, 2925705, 2514097, 2077173]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 118422544, 118422544, 111915811, 63060897, 63060897, 63060897, 118422544, 63060897, 63060897, 63060897, 124912521, 62095219, 87210706, 92198286, 92198302, 151652001, 181974506],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3315043, 3315043, 3519412, 6397420, 6397420, 6397420, 3315043, 6397420, 6397420, 6397420, 3133213, 6496623, 4566235, 4314161, 4314160, 2545124, 2092568]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 116653330, 115173298, 110243807, 62118776, 62118776, 62118776, 116653330, 62118776, 62118776, 62118776, 123143307, 61215725, 85887171, 91882945, 91882960, 151492323, 181865264],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3364611, 3406077, 3577585, 6494203, 6494203, 6494203, 3364611, 6494203, 6494203, 6494203, 3182781, 6593844, 4642822, 4330098, 4330098, 2547785, 2093888]⟩,
⟨66735,107198053529,25178486512,0,0,0,0,[132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 146945235, 132177861, 146945235, 84998135, 84998135, 84998135, 159618637, 84998135, 84998135, 84998135, 129133695, 82574201, 53813449, 95143672, 99541025, 147622776, 179217974],[2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2623556, 2948056, 2623556, 4695731, 4695731, 4695731, 2412370, 4695731, 4695731, 4695731, 3014949, 4839987, 7530351, 4168972, 3982963, 2612266, 2125883]⟩]
private theorem success : checkAll pk2_28_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_12_0 lg mn ≤ 97663265141658675 := by decide +kernel
theorem cert : Cert pk2_28_28_12_0 ![5000000000000,1490000000000,0,0] 97663265141658675 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_12_0 97663265141658675 ≤ 100085543978594538 := by decide +kernel
end pk2_28_28_12_0_v

namespace pk2_28_28_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![64958243600,10363279617,5415395506,0],
![0,0,0,7350988],
![0,0,0,0],
![0,65374943399,0,1396635767],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7605456106,0,352400204],
![0,0,0,0],
![641767065332,487013159741,11171572624,1711584324],
![5790673600102,0,55728127044,0],
![39488882833686,0,0,0],
![0,963885924312,70002527826,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1719068003372,120040444272,24718260962,463477315]
  | some i => match i.val with
    | 1 => ![379918035612,110417174710,10598993237,451680157]
    | 3 => ![375235368612,110550729619,10569040605,457173444]
    | 4 => ![375235368612,110550729619,10569040605,457173444]
    | 5 => ![1391689655270,111436925522,20010930014,599530303]
    | 7 => ![1581402726270,112900858553,20923696449,554638519]
    | 9 => ![1401735781420,111668598236,20155381784,593682403]
    | 10 => ![1761091541270,113556114083,21332253324,543191919]
    | 12 => ![1416971394232,112019964097,20374454240,584813088]
    | 13 => ![1551577506490,115165749346,22309937284,517352833]
    | 15 => ![3650607394930,109225164805,18141850775,643878483]
    | 16 => ![4032852038710,187943228644,60129187706,541370533]
    | 17 => ![2887586639020,111986443543,20353552254,570612331]
    | 18 => ![2824290279078,111557847773,20086325024,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 78364166, 78364166, 78364166, 55603719, 55603719, 55603719, 78364166, 55603719, 55603719, 55603719, 78364166, 51907518, 38966569, 87937444, 87937478, 139497828, 172044872],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5110337, 5110337, 5110337, 7278320, 7278320, 7278320, 5110337, 7278320, 7278320, 7278320, 5110337, 7812998, 10470719, 4529506, 4529504, 2787206, 2212575]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 87906405, 87906439, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4531074, 4531073, 2787512, 2212690]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 87906405, 87906439, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4531074, 4531073, 2787512, 2212690]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 121772928, 121772928, 121772928, 78719221, 78719221, 78719221, 121772928, 78719221, 78719221, 78719221, 121772928, 73486440, 51779470, 94159844, 95674584, 141043645, 173102419],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3221175, 3221175, 3221175, 5085760, 5085760, 5085760, 3221175, 5085760, 5085760, 5085760, 3221175, 5461275, 7833187, 4215023, 4146514, 2753238, 2199794]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 137632572, 137632572, 137632572, 81545123, 81545123, 81545123, 137632572, 81545123, 81545123, 81545123, 137632572, 76124493, 56460738, 96424155, 96620456, 141608419, 173488800],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2828193, 2828193, 2828193, 4901231, 4901231, 4901231, 2828193, 4901231, 4901231, 4901231, 2828193, 5265363, 7167995, 4114807, 4106504, 2740828, 2195124]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 122612762, 122612762, 122612762, 79166439, 79166439, 79166439, 122612762, 79166439, 79166439, 79166439, 122612762, 73903930, 52027363, 94279749, 95824275, 141073553, 173122879],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3197645, 3197645, 3197645, 5054805, 5054805, 5054805, 3197645, 5054805, 5054805, 5054805, 3197645, 5428020, 7794103, 4208963, 4140182, 2752581, 2199546]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 152654209, 152654209, 146945235, 82810004, 82810004, 82810004, 152654209, 82810004, 82810004, 82810004, 152654209, 77305293, 60894653, 97043796, 97043831, 142143350, 173854765],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2528423, 2528423, 2623556, 4825954, 4825954, 4825954, 2528423, 4825954, 4825954, 4825954, 2528423, 5183630, 6630884, 4088596, 4088595, 2729073, 2190701]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 123886441, 123886441, 123886441, 79844683, 79844683, 79844683, 123886441, 79844683, 79844683, 79844683, 123886441, 74537088, 52403313, 94461594, 96051293, 141118909, 173153909],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3161961, 3161961, 3161961, 5007858, 5007858, 5007858, 3161961, 5007858, 5007858, 5007858, 3161961, 5377585, 7734829, 4199772, 4130579, 2751584, 2199171]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 135139248, 135139248, 135139248, 85836889, 85836889, 85836889, 135139248, 85836889, 85836889, 85836889, 115173298, 80130969, 55724787, 96068179, 98056975, 141519630, 173428056],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2882982, 2882982, 2882982, 4645814, 4645814, 4645814, 2882982, 4645814, 4645814, 4645814, 3406077, 4988041, 7262735, 4129865, 4045739, 2742779, 2195858]⟩,
⟨42118,109224380480,5608196056,0,0,0,0,[105475804, 105475804, 105475804, 105475804, 105475804, 105475804, 105475804, 105475804, 136960662, 136960662, 129435350, 72932597, 72932597, 72932597, 136960662, 72932597, 72932597, 72932597, 136960662, 68084476, 107519436, 93737680, 93737714, 147768416, 177703066],[3743475, 3743475, 3743475, 3743475, 3743475, 3743475, 3743475, 3743475, 2842958, 2842958, 3008320, 5505392, 5505392, 5505392, 2842958, 5505392, 5505392, 5505392, 2842958, 5911399, 3672372, 4236359, 4236358, 2609839, 2144191]⟩,
⟨0,187942439947,0,0,0,0,0,[250671239, 202924353, 170456466, 250671239, 250671239, 202924353, 250671239, 202924353, 129133695, 170456466, 129133695, 202924353, 202924353, 202924353, 250671239, 202924353, 202924353, 170456466, 202924353, 189435162, 116951519, 125683315, 137247908, 148906354, 178481568],[1445925, 1839373, 2231772, 1445925, 1445925, 1839373, 1445925, 1839373, 3014949, 2231772, 3014949, 1839373, 1839373, 1839373, 1445925, 1839373, 1839373, 2231772, 1839373, 2002400, 3356256, 3111618, 2836646, 2590877, 2134783]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 149819392, 149819392, 141587557, 79779970, 79779970, 79779970, 149819392, 79779970, 79779970, 79779970, 129133695, 74476677, 88691503, 96029598, 96029633, 145496913, 176149052],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2575662, 2575662, 2741286, 5012337, 5012337, 5012337, 2575662, 5012337, 5012337, 5012337, 3014949, 5382397, 4491395, 4131497, 4131496, 2655382, 2162973]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 148265746, 146945235, 140119276, 78952642, 78952642, 78952642, 129133695, 78952642, 78952642, 78952642, 115173298, 73704345, 87129634, 95752679, 95752713, 145308480, 176020139],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2601551, 2623556, 2773550, 5069603, 5069603, 5069603, 3014949, 5069603, 5069603, 5069603, 3406077, 5443918, 4570333, 4143211, 4143209, 2659522, 2164531]⟩,
⟨66735,120039657543,22586041813,0,0,0,0,[143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 149141132, 146945235, 149141132, 93293001, 93293001, 93293001, 149141132, 93293001, 93293001, 93293001, 149141132, 87091443, 59857703, 98067254, 100552647, 142018247, 173769177],[2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2586964, 2623556, 2586964, 4258834, 4258834, 4258834, 2586964, 4258834, 4258834, 4258834, 2586964, 4572263, 6750511, 4045304, 3940171, 2731822, 2191735]⟩]
private theorem success : checkAll pk2_28_28_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_24_0 lg mn ≤ 101332394358324242 := by decide +kernel
theorem cert : Cert pk2_28_28_24_0 ![5000000000000,1490000000000,0,0] 101332394358324242 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_24_0 101332394358324242 ≤ 103754673195260105 := by decide +kernel
end pk2_28_28_24_0_v

namespace pk2_28_28_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![265704626256,6112751391,2274817346,0],
![0,0,0,0],
![0,1469452360,0,0],
![0,90397655284,0,1538930563],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1116276021,0],
![0,2929704719,0,191933282],
![729768195346,273873247293,12166069045,1787572182],
![5790673600102,210611080130,55320399204,0],
![0,0,0,0],
![39488882833687,733394946197,53536483138,0],
![37615316822010,230473074783,16466044689,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1185371222599,107198839890,25179597427,507066415]
  | some i => match i.val with
    | 1 => ![379918035611,95398025728,13960787277,451680220]
    | 3 => ![375235372764,95436133774,13952203961,457173446]
    | 4 => ![375235372764,95436133774,13952203961,457173446]
    | 5 => ![943316144518,97930827258,18092156248,645607427]
    | 7 => ![1184147856840,99012589393,18714480888,623955207]
    | 9 => ![955009734599,98320670314,18316427682,637804475]
    | 10 => ![1413858824829,99556272475,19027253437,613073111]
    | 12 => ![978219304599,99196513529,18761571567,622316907]
    | 13 => ![1064393732599,102180958248,20414336729,571504704]
    | 15 => ![3167870330439,97069441562,17625522457,668404214]
    | 16 => ![2973553942599,199351213161,59951943402,451252415]
    | 17 => ![2538828434599,97933801533,18093869732,645547743]
    | 18 => ![2485190710870,97439130651,17789565058,660112934]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95396977240,13959778985,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 94392995, 94392995, 89206567, 50264976, 50264976, 50264976, 94392995, 50264976, 50264976, 50264976, 94713540, 50149894, 38966569, 87915299, 87915334, 139497828, 172044872],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 4203239, 4203239, 4465364, 8071968, 8071968, 8071968, 4203239, 8071968, 8071968, 8071968, 4187167, 8090113, 10470719, 4530625, 4530623, 2787206, 2212575]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 87906405, 87906439, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4531074, 4531073, 2787512, 2212690]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 87906405, 87906439, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4531074, 4531073, 2787512, 2212690]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 118412583, 118412583, 111906397, 63055592, 63055592, 63055592, 118412583, 63055592, 63055592, 63055592, 124902560, 62090267, 47840619, 92196511, 92196545, 140568441, 172777315],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3315322, 3315322, 3519740, 6397965, 6397965, 6397965, 3315322, 6397965, 6397965, 6397965, 3133492, 6497132, 8490562, 4314251, 4314249, 2763680, 2203723]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 122030748, 122030748, 115325762, 64982293, 64982293, 64982293, 122030748, 64982293, 64982293, 64982293, 128520725, 63888892, 53783266, 92841407, 92841441, 141285394, 173267807],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3213952, 3213952, 3401805, 6200037, 6200037, 6200037, 3213952, 6200037, 6200037, 6200037, 3032122, 6312361, 7534662, 4281657, 4281656, 2747926, 2197795]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 119716487, 119716487, 113138658, 63749931, 63749931, 63749931, 119716487, 63749931, 63749931, 63749931, 126206464, 62738450, 48129160, 92394203, 92428951, 140603252, 172801131],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3278790, 3278790, 3476867, 6326636, 6326636, 6326636, 3278790, 6326636, 6326636, 6326636, 3096961, 6430544, 8439919, 4304259, 4302503, 2762915, 2203435]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 123849194, 123849194, 117044293, 65950630, 65950630, 65950630, 123849194, 65950630, 65950630, 65950630, 130339171, 64792860, 59451501, 93165523, 93165558, 141969241, 173735650],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3163004, 3163004, 3353657, 6105208, 6105208, 6105208, 3163004, 6105208, 6105208, 6105208, 2988459, 6219497, 6797372, 4265276, 4265275, 2732899, 2192141]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 122304532, 122304532, 115584503, 65128085, 65128085, 65128085, 122304532, 65128085, 65128085, 65128085, 128794509, 64024993, 48701868, 92671220, 92890240, 140672347, 172848401],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3206281, 3206281, 3394556, 6185060, 6185060, 6185060, 3206281, 6185060, 6185060, 6185060, 3024452, 6298379, 8340710, 4290259, 4279189, 2761397, 2202864]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 131913633, 131913633, 124665631, 70245006, 70245006, 70245006, 131913633, 70245006, 70245006, 70245006, 129133695, 68801771, 50828267, 93699750, 94602950, 140928887, 173023909],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2953862, 2953862, 3140130, 5719475, 5719475, 5719475, 2953862, 5719475, 5719475, 5719475, 3014949, 5846249, 7983158, 4238276, 4192628, 2755760, 2200743]⟩,
⟨42118,97068658751,8245066100,0,0,0,0,[101831797, 101831797, 101831797, 101831797, 101831797, 101831797, 101831797, 101831797, 115699595, 115699595, 109342474, 61610905, 61610905, 61610905, 115699595, 61610905, 61610905, 61610905, 122189572, 60741614, 102732643, 91712952, 91712987, 147190912, 176116800],[3886063, 3886063, 3886063, 3886063, 3886063, 3886063, 3886063, 3886063, 3391332, 3391332, 3608945, 6548255, 6548255, 6548255, 3391332, 6548255, 6548255, 6548255, 3209502, 6648540, 3847957, 4338690, 4338688, 2619462, 2163363]⟩,
⟨0,199350430638,0,0,0,0,0,[250671239, 309472922, 202924353, 309472922, 250671239, 202924353, 202924353, 170456466, 146945235, 170456466, 170456466, 192652457, 192652457, 192652457, 146945235, 192652457, 192652457, 192652457, 170456466, 170456466, 97937783, 116486443, 135574563, 146612434, 176912219],[1445925, 1144431, 1839373, 1144431, 1445925, 1839373, 1839373, 2231772, 2623556, 2231772, 2231772, 1963517, 1963517, 1963517, 2623556, 1963517, 1963517, 1963517, 2231772, 2231772, 4050781, 3369286, 2873416, 2630869, 2153749]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 118422544, 118422544, 111915811, 63060897, 63060897, 63060897, 118422544, 63060897, 63060897, 63060897, 124912521, 62095219, 87210706, 92198286, 92198321, 145318261, 176026831],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3315043, 3315043, 3519412, 6397420, 6397420, 6397420, 3315043, 6397420, 6397420, 6397420, 3133213, 6496623, 4566235, 4314161, 4314159, 2659307, 2164450]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 116653330, 116653330, 110243807, 62118776, 62118776, 62118776, 116653330, 62118776, 62118776, 62118776, 123143307, 61215725, 85887171, 91882945, 91882979, 145158583, 175917589],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3364611, 3364611, 3577585, 6494203, 6494203, 6494203, 3364611, 6494203, 6494203, 6494203, 3182781, 6593844, 4642822, 4330098, 4330097, 2662816, 2165770]⟩,
⟨66735,107198053529,25178486512,0,0,0,0,[132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 146945235, 146945235, 84998135, 84998135, 84998135, 129133695, 84998135, 84998135, 84998135, 146945235, 82574201, 53813449, 95143672, 99541044, 141289036, 173270299],[2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2623556, 2623556, 4695731, 4695731, 4695731, 3014949, 4695731, 4695731, 4695731, 2623556, 4839987, 7530351, 4168972, 3982962, 2747846, 2197765]⟩]
private theorem success : checkAll pk2_28_28_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_28_0 lg mn ≤ 95710885070546528 := by decide +kernel
theorem cert : Cert pk2_28_28_28_0 ![5000000000000,1490000000000,0,0] 95710885070546528 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_28_0 95710885070546528 ≤ 98133163907482391 := by decide +kernel
end pk2_28_28_28_0_v

namespace pk2_28_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7753555698,3841482014,414417335],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![304154465580,14528731748,7340729899,0],
![0,0,0,0],
![0,0,0,0],
![0,77192881516,0,1134854348],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8625497443,0,0],
![0,0,0,300729966],
![233569003416,221964104873,11764342449,850350607],
![6641314011986,239883978416,61066667528,786227948],
![1056972507898,0,0,0],
![41580091927251,929902241804,55849564535,0],
![39148176997450,0,15505292109,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2228913933419,130304503910,26410401009,432325707]
  | some i => match i.val with
    | 1 => ![379918035610,113882570787,9823266166,451680862]
    | 3 => ![375235368612,113920905116,9814683313,457173505]
    | 4 => ![375235368612,113920905116,9814683313,457173505]
    | 5 => ![1826965633568,121996596998,21647719527,554894382]
    | 7 => ![1962443050779,123679672425,22808244627,505448239]
    | 9 => ![1833410278389,122087294478,21724081602,552370907]
    | 10 => ![2088561803919,124512055795,23298509017,494675191]
    | 12 => ![1835623589379,122118443129,21750306797,551504337]
    | 13 => ![2019322792240,125579039640,23926958661,480865483]
    | 15 => ![4298205937419,119584653894,19438252532,621116542]
    | 16 => ![4892314250210,270695875855,67590515197,383865567]
    | 17 => ![3405964324414,122784773103,22281150377,517030719]
    | 18 => ![3331082144799,122469146819,22045552057,525228352]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 100624369, 100624369, 100624369, 65032369, 65032369, 65032369, 100624369, 65032369, 65032369, 65032369, 100624369, 60709408, 41806058, 97221142, 97239794, 151744844, 183545392],[5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 3937138, 3937138, 3937138, 6194893, 6194893, 6194893, 3937138, 6194893, 6194893, 6194893, 3937138, 6652255, 9747562, 4081095, 4080306, 2543577, 2073582]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 97166528, 97230900, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4083405, 4080682, 2543809, 2073698]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 97166528, 97230900, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4083405, 4080682, 2543809, 2073698]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 146811798, 146811798, 146811798, 89747451, 89747451, 89747451, 146811798, 89747451, 89747451, 89747451, 146811798, 83781580, 58349925, 105040974, 105512303, 153740785, 184910884],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2626488, 2626488, 2626488, 4438027, 4438027, 4438027, 2626488, 4438027, 4438027, 4438027, 2626488, 4768132, 6924796, 3758604, 3742205, 2510317, 2057079]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 156144761, 156144761, 156144761, 93340407, 93340407, 93340407, 156144761, 93340407, 93340407, 93340407, 156144761, 87135698, 61692897, 106621105, 106714920, 154144100, 185186805],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2470258, 2470258, 2470258, 4256438, 4256438, 4256438, 2470258, 4256438, 4256438, 4256438, 2470258, 4570026, 6538796, 3703627, 3700363, 2503596, 2053745]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 147255762, 147255762, 147255762, 89983865, 89983865, 89983865, 147255762, 89983865, 89983865, 89983865, 146945235, 84002279, 58508948, 105116140, 105591435, 153759971, 184924009],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2618382, 2618382, 2618382, 4426079, 4426079, 4426079, 2618382, 4426079, 4426079, 4426079, 2623556, 4754998, 6906109, 3755989, 3739452, 2509997, 2056921]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 164833023, 164833023, 164833023, 94858253, 94858253, 94858253, 164833023, 94858253, 94858253, 94858253, 164833023, 88552647, 64804944, 107222966, 107222966, 154519554, 185443666],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2325479, 2325479, 2325479, 4181045, 4181045, 4181045, 2325479, 4181045, 4181045, 4181045, 2325479, 4498413, 6218256, 3682687, 3682687, 2497340, 2050640]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 147408235, 147408235, 147408235, 90065058, 90065058, 90065058, 147408235, 90065058, 90065058, 90065058, 147408235, 84078075, 58563562, 105141954, 105618611, 153766560, 184928517],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2615841, 2615841, 2615841, 4421975, 4421975, 4421975, 2615841, 4421975, 4421975, 4421975, 2615841, 4750487, 6899808, 3755091, 3738507, 2509888, 2056866]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 160063188, 160063188, 160063188, 96803919, 96803919, 96803919, 160063188, 96803919, 96803919, 96803919, 160063188, 90368976, 63096437, 107284520, 107874209, 154313430, 185302650],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2404962, 2404962, 2404962, 4098743, 4098743, 4098743, 2404962, 4098743, 4098743, 4098743, 2404962, 4406615, 6393769, 3680546, 3660029, 2500775, 2052345]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 155691672, 155691672, 147137185, 82906996, 82906996, 82906996, 155691672, 82906996, 82906996, 82906996, 155691672, 77395837, 119329052, 103222700, 103222700, 161097637, 189943960],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2477808, 2477808, 2620357, 4820181, 4820181, 4820181, 2477808, 4820181, 4820181, 4820181, 2477808, 5177363, 3289645, 3827228, 3827228, 2387725, 1996251]⟩,
⟨0,270695095512,0,0,0,0,0,[202924353, 250671239, 250671239, 202924353, 170456466, 250671239, 202924353, 202924353, 202924353, 202924353, 250671239, 231985208, 231985208, 231985208, 202924353, 231985208, 231985208, 202924353, 202924353, 202924353, 133988986, 140793483, 153121418, 162866291, 191153956],[1839373, 1445925, 1445925, 1839373, 2231772, 1445925, 1839373, 1839373, 1839373, 1839373, 1445925, 1599903, 1599903, 1599903, 1839373, 1599903, 1599903, 1839373, 1839373, 1839373, 2908258, 2758735, 2520638, 2358252, 1981627]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 172220148, 172220148, 162757503, 91708537, 91708537, 91708537, 172220148, 91708537, 91708537, 91708537, 172220148, 85612305, 97312534, 106168708, 106168708, 158441445, 188126767],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2210457, 2210457, 2360065, 4338913, 4338913, 4338913, 2210457, 4338913, 4338913, 4338913, 2210457, 4659180, 4077229, 3719367, 3719367, 2431987, 2018213]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 170850390, 170456466, 146945235, 90979130, 90979130, 90979130, 170456466, 90979130, 90979130, 90979130, 146945235, 84931385, 95464777, 105924565, 105924565, 158218522, 183535855],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2227011, 2231772, 2623556, 4375778, 4375778, 4375778, 2231772, 4375778, 4375778, 4375778, 2623556, 4699704, 4155389, 3727862, 3727862, 2435701, 2073698]⟩,
⟨66735,130303715712,20513948393,0,0,0,0,[153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 170456466, 174501806, 174501806, 104492595, 104492595, 104492595, 174501806, 104492595, 104492595, 104492595, 146945235, 97546555, 68268203, 109729072, 110447724, 154937380, 185729516],[2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2231772, 2182881, 2182881, 3777683, 3777683, 3777683, 2182881, 3777683, 3777683, 3777683, 2623556, 4067330, 5894711, 3595494, 3570491, 2490377, 2047186]⟩]
private theorem success : checkAll pk2_28_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_0_0 lg mn ≤ 112600034375480281 := by decide +kernel
theorem cert : Cert pk2_28_8_0_0 ![5000000000000,1490000000000,0,0] 112600034375480281 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_0_0 112600034375480281 ≤ 115022313212416144 := by decide +kernel
end pk2_28_8_0_0_v

namespace pk2_28_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7791901190,3824732767,415576691],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12178928880,6300369399,0],
![0,0,0,46358142],
![0,0,0,0],
![0,46798805265,0,1195932000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6587587198,0,0],
![0,0,0,317422821],
![422650337782,282979146860,11887548001,1904928211],
![6029120474122,218728094318,53797026974,0],
![1225939853871,924951791421,0,0],
![42119978007796,0,79503090372,0],
![39141097520011,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2228913933418,130304503910,26410401364,432325707]
  | some i => match i.val with
    | 1 => ![379917954010,113882692188,9823265889,451680260]
    | 3 => ![375235368612,113882692188,9823265889,457173444]
    | 4 => ![375235368612,113882692188,9823265889,457173444]
    | 5 => ![1826965633568,121996596998,21647719565,534353699]
    | 7 => ![1962443050779,123679672425,22808244539,505448239]
    | 9 => ![1833410278389,122087294478,21724081514,532214191]
    | 10 => ![2088561803919,124512055795,23298508929,494675191]
    | 12 => ![1835623589379,122118443129,21750306835,531479407]
    | 13 => ![2019322792240,125579039640,23926958676,480865483]
    | 15 => ![4298205937418,119584600529,19438252547,598773719]
    | 16 => ![4810621925319,233832709069,68574063589,383865567]
    | 17 => ![3405964324414,122784771582,22281150415,517030719]
    | 18 => ![3331082255418,122469146819,22045551979,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79671320, 79671320, 79671320, 61759600, 61759600, 61759600, 79671320, 61759600, 61759600, 61759600, 79671320, 57654193, 38966569, 88738711, 88738711, 151690028, 183483935],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5019858, 5019858, 5019858, 6531101, 6531101, 6531101, 5019858, 6531101, 6531101, 6531101, 5019858, 7014359, 10470719, 4489009, 4489009, 2544490, 2074325]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 88684097, 88738711, 151676088, 183483935],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4491769, 4489009, 2544723, 2074325]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 88684097, 88738711, 151676088, 183483935],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4491769, 4489009, 2544723, 2074325]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 86526538, 86526538, 86526538, 125858749, 86526538, 86526538, 86526538, 125858749, 80774774, 55510436, 96558543, 97028577, 153685969, 184858964],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 4604771, 4604771, 4604771, 3106703, 4604771, 4604771, 4604771, 3106703, 4947077, 7290328, 4109123, 4089240, 2511230, 2057707]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 135191712, 135191712, 135191712, 90119494, 90119494, 90119494, 135191712, 90119494, 90119494, 90119494, 135191712, 84128892, 58853408, 98138674, 98231194, 154089284, 185134885],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2881829, 2881829, 2881829, 4419224, 4419224, 4419224, 2881829, 4419224, 4419224, 4419224, 2881829, 4747462, 6866371, 4042283, 4038369, 2504510, 2054372]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 86762952, 86762952, 86762952, 126302713, 86762952, 86762952, 86762952, 126302713, 80995473, 55669459, 96633709, 97107709, 153705155, 184872089],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 4590701, 4590701, 4590701, 3094264, 4590701, 4590701, 4590701, 3094264, 4933942, 7269857, 4105943, 4085893, 2510911, 2057548]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 143879974, 143879974, 143879974, 91637340, 91637340, 91637340, 115173298, 91637340, 91637340, 91637340, 143879974, 85545841, 61965455, 98739240, 98739240, 154464738, 185391746],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2690912, 2690912, 2690912, 4342511, 4342511, 4342511, 3406077, 4342511, 4342511, 4342511, 2690912, 4663135, 6509953, 4016879, 4016879, 2498253, 2051268]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 86844145, 86844145, 86844145, 126455186, 86844145, 86844145, 86844145, 126455186, 81071269, 55724073, 96659523, 97134885, 153711744, 184876597],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 4585869, 4585869, 4585869, 3089992, 4585869, 4585869, 4585869, 3089992, 4929431, 7262827, 4104851, 4084743, 2510801, 2057494]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 93583006, 93583006, 93583006, 139110139, 93583006, 93583006, 93583006, 139110139, 87362170, 60256948, 98802089, 99390483, 154258614, 185250730],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 4244177, 4244177, 4244177, 2795725, 4244177, 4244177, 4244177, 2795725, 4558580, 6704453, 4014220, 3989331, 2501688, 2052972]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 149643065, 149643065, 141420918, 79686083, 79686083, 79686083, 149643065, 79686083, 79686083, 79686083, 149643065, 74389031, 116489563, 94738974, 94738974, 161042821, 189892040],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2578600, 2578600, 2744948, 5018836, 5018836, 5018836, 2578600, 5018836, 5018836, 5018836, 2578600, 5389378, 3369199, 4186091, 4186091, 2388638, 1996878]⟩,
⟨0,233831925455,0,0,0,0,0,[202924353, 250671239, 202924353, 202924353, 202924353, 202924353, 170456466, 250671239, 202924353, 250671239, 170456466, 202924353, 202924353, 231809337, 170456466, 231809337, 231809337, 202924353, 250671239, 216400045, 129133695, 131358237, 145656913, 162568278, 190935657],[1839373, 1445925, 1839373, 1839373, 1839373, 1839373, 2231772, 1445925, 1839373, 1445925, 2231772, 1839373, 1839373, 1601352, 2231772, 1601352, 1601352, 1839373, 1445925, 1728329, 3014949, 2966066, 2651866, 2363218, 1984265]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 166171541, 166171541, 157041236, 88487624, 88487624, 88487624, 166171541, 88487624, 88487624, 88487624, 146945235, 82605499, 94473045, 97684982, 97684982, 158386629, 188074847],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2303175, 2303175, 2455319, 4501699, 4501699, 4501699, 2303175, 4501699, 4501699, 4501699, 2623556, 4838124, 4199194, 4061474, 4061474, 2432900, 2018841]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 164801783, 164801783, 155746740, 87758217, 87758217, 87758217, 129133695, 87758217, 87758217, 87758217, 164801783, 81924578, 92625288, 97440839, 97440839, 158163706, 187922338],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2326000, 2326000, 2476890, 4538564, 4538564, 4538564, 3014949, 4538564, 4538564, 4538564, 2326000, 4878648, 4292580, 4071801, 4071801, 2436615, 2020684]⟩,
⟨66735,130303715712,20513948393,0,0,0,0,[153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 101271682, 101271682, 101271682, 146945235, 101271682, 101271682, 101271682, 129133695, 94539749, 65428714, 101246641, 101963999, 154882564, 185677596],[2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 3909756, 3909756, 3909756, 2623556, 3909756, 3909756, 3909756, 3014949, 4195822, 6154177, 3910815, 3880471, 2491291, 2047813]⟩]
private theorem success : checkAll pk2_28_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_8_0 lg mn ≤ 111117316543803271 := by decide +kernel
theorem cert : Cert pk2_28_8_8_0 ![5000000000000,1490000000000,0,0] 111117316543803271 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_8_0 111117316543803271 ≤ 113539595380739134 := by decide +kernel
end pk2_28_8_8_0_v

namespace pk2_29_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![733255172568,19720108820,8742632945,0],
![0,0,0,0],
![0,0,0,0],
![0,95543664417,0,1004658965],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9892303178,0,281020712],
![0,0,0,0],
![0,160790070147,5492391638,668991932],
![7066471756426,278959007519,72841707682,879270625],
![42016374987136,0,0,0],
![0,927280958418,46627479381,0],
![39148176997450,0,17803499887,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2060310425420,126403604691,24412618378,470193571]
  | some i => match i.val with
    | 1 => ![379918035611,113882570787,9823265946,451680206]
    | 3 => ![375235374035,114009576172,9794834088,457173444]
    | 4 => ![375235374035,114009576172,9794834088,457173444]
    | 5 => ![1826965633568,121996596998,21647719678,550055642]
    | 7 => ![1962443050780,123679672425,22808244369,505448239]
    | 9 => ![1833410278390,122087294478,21724081426,547532167]
    | 10 => ![2088561803920,124512055795,23298508750,494675191]
    | 12 => ![1835623589380,122118443129,21750306898,546665597]
    | 13 => ![2019322792240,125579039640,23926958968,480865483]
    | 15 => ![3491641414330,119584662059,19438252783,613922237]
    | 16 => ![4411594040420,271604534919,52433445316,383865567]
    | 17 => ![2723486940420,122784770365,22281150503,517030719]
    | 18 => ![2658945127128,122469146819,22045552021,523208377]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 130184903, 130184903, 123330220, 69492530, 69492530, 69492530, 130184903, 69492530, 69492530, 69492530, 130184903, 64873084, 46630904, 104435365, 104435365, 151744844, 183545392],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2991849, 2991849, 3177544, 5783510, 5783510, 5783510, 2991849, 5783510, 5783510, 5783510, 2991849, 6211256, 8719835, 3779674, 3779674, 2543577, 2073582]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 104405902, 104405902, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 104405902, 104405902, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 176372332, 176372332, 166979878, 94087693, 94087693, 94087693, 176372332, 94087693, 94087693, 94087693, 176372332, 87833309, 63174770, 112280348, 112667736, 153740785, 184910884],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2160274, 2160274, 2289705, 4218669, 4218669, 4218669, 2160274, 4218669, 4218669, 4218669, 2160274, 4534769, 6385722, 3506729, 3493251, 2510317, 2057079]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 183435247, 183435247, 173356388, 97680649, 97680649, 97680649, 183435247, 97680649, 97680649, 97680649, 129133695, 91187427, 66517743, 113860479, 113870352, 154144100, 185186805],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2074914, 2074914, 2196724, 4061657, 4061657, 4061657, 2074914, 4061657, 4061657, 4061657, 3014949, 4365250, 6053699, 3451753, 3451409, 2503596, 2053745]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 176816296, 176816296, 167399448, 94324108, 94324108, 94324108, 115173298, 94324108, 94324108, 94324108, 176816296, 88054008, 63333794, 112355514, 112746867, 153759971, 184924009],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2154909, 2154909, 2282713, 4206721, 4206721, 4206721, 3406077, 4206721, 4206721, 4206721, 2154909, 4523614, 6369385, 3504114, 3490498, 2509997, 2056921]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 186285621, 186285621, 176050148, 99198496, 99198496, 99198496, 186285621, 99198496, 99198496, 99198496, 146945235, 92604376, 69629789, 114378398, 114378398, 154519554, 185443666],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2040465, 2040465, 2164168, 3997452, 3997452, 3997452, 2040465, 3997452, 3997452, 3997452, 2623556, 4293637, 5771044, 3433733, 3433733, 2497340, 2050640]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 176968769, 176968769, 167543544, 94405301, 94405301, 94405301, 176968769, 94405301, 94405301, 94405301, 115173298, 88129804, 63388408, 112381328, 112774044, 153766560, 184928517],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2153066, 2153066, 2280312, 4202617, 4202617, 4202617, 2153066, 4202617, 4202617, 4202617, 3406077, 4519784, 6363775, 3503216, 3489552, 2509888, 2056866]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 189623722, 189623722, 179503169, 101144161, 101144161, 101144161, 189623722, 101144161, 101144161, 101144161, 189623722, 94420705, 67921283, 114523894, 115029642, 154313430, 185302650],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2000121, 2000121, 2122436, 3915150, 3915150, 3915150, 2000121, 3915150, 3915150, 3915150, 2000121, 4201839, 5926221, 3428671, 3411075, 2500775, 2052345]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 163842271, 163842271, 154839949, 87247238, 87247238, 87247238, 163842271, 87247238, 87247238, 87247238, 163842271, 81447566, 104251505, 110378133, 110378133, 158696505, 188301262],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2341989, 2341989, 2492001, 4564389, 4564389, 4564389, 2341989, 4564389, 4564389, 4564389, 2341989, 4907037, 3786071, 3572912, 3572912, 2427736, 2016104]⟩,
⟨0,271603754576,0,0,0,0,0,[250671239, 170456466, 202924353, 202924353, 170456466, 202924353, 250671239, 202924353, 202924353, 250671239, 202924353, 189399538, 189399538, 189399538, 202924353, 189399538, 189399538, 189399538, 202924353, 176809395, 126951810, 142426004, 144570042, 161435192, 190174893],[1445925, 2231772, 1839373, 1839373, 2231772, 1839373, 1445925, 1839373, 1839373, 1445925, 1839373, 2002831, 2002831, 2002831, 1839373, 2002831, 2002831, 2002831, 1839373, 2154992, 3076078, 2722862, 2675749, 2382100, 1993460]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 180370747, 180370747, 170460267, 96048779, 96048779, 96048779, 180370747, 96048779, 96048779, 96048779, 180370747, 89664034, 85296894, 113324141, 113324141, 156409718, 186736793],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2111950, 2111950, 2231726, 4130686, 4130686, 4130686, 2111950, 4130686, 4130686, 4130686, 2111950, 4442243, 4677951, 3470413, 3470413, 2465843, 2035012]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 170456466, 179000989, 169165770, 95319373, 95319373, 95319373, 170456466, 95319373, 95319373, 95319373, 129133695, 88983114, 83704295, 113079997, 113079997, 156217578, 186605343],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2231772, 2128505, 2253280, 4161540, 4161540, 4161540, 2231772, 4161540, 4161540, 4161540, 3014949, 4476657, 4772732, 3478908, 3478908, 2469045, 2036601]⟩,
⟨58839,126402814896,15723780925,0,0,0,0,[141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 192447324, 192447324, 182171628, 102647751, 102647751, 102647751, 192447324, 102647751, 102647751, 102647751, 170456466, 95824346, 68932669, 115001948, 115532916, 154435449, 185386128],[2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 1965996, 1965996, 2090185, 3851548, 3851548, 3851548, 1965996, 3851548, 3851548, 3851548, 2231772, 4140179, 5834361, 3412038, 3396001, 2498741, 2051336]⟩]
private theorem success : checkAll pk2_29_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_0_0_0 lg mn ≤ 110408665077191119 := by decide +kernel
theorem cert : Cert pk2_29_0_0_0 ![5000000000000,1490000000000,0,0] 110408665077191119 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_0_0_0 110408665077191119 ≤ 112746798856299130 := by decide +kernel
end pk2_29_0_0_0_v

namespace pk2_29_12_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![490317647931,15679611487,7068345374,0],
![0,0,0,0],
![0,0,0,0],
![0,92530737680,0,1201328630],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6527493526,598565954,0],
![0,0,0,245033621],
![331480792216,457834463719,73584204494,758758087],
![6641314011986,0,0,902136660],
![42637064435148,0,0,0],
![0,691301346754,52910210744,0],
![39148176997450,239442976496,18506764434,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1580129184669,115996730756,22720478556,507376875]
  | some i => match i.val with
    | 1 => ![379918035611,110417135874,10598993238,451680121]
    | 3 => ![375235368612,110550744119,10569040605,457173505]
    | 4 => ![375235368612,110550744119,10569040605,457173505]
    | 5 => ![1391689655269,111436925522,20010930326,583787473]
    | 7 => ![1581402726269,112900858553,20923696290,554638519]
    | 9 => ![1401735781419,111668598236,20155381428,579004933]
    | 10 => ![1761091541269,113556114083,21332253066,543191919]
    | 12 => ![1416971394231,112019964097,20374454511,571751028]
    | 13 => ![1551577506489,115165749346,22309936922,516398628]
    | 15 => ![2905456715109,109258604502,18113238829,644874019]
    | 16 => ![3375356511369,170456282490,48673316431,585846027]
    | 17 => ![2256361026609,111986443543,20353552084,570612331]
    | 18 => ![2202628692269,111557847773,20086325018,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 113923387, 113923387, 107763495, 60721193, 60721193, 60721193, 113923387, 60721193, 60721193, 60721193, 113923387, 58414773, 41806058, 97197567, 97197567, 151744844, 183545392],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 3449564, 3449564, 3663881, 6650895, 6650895, 6650895, 3449564, 6650895, 6650895, 6650895, 3449564, 6916973, 9747562, 4082092, 4082092, 2543577, 2073582]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 97166528, 97166528, 151730904, 183535855],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 97166528, 97166528, 151730904, 183535855],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 157332149, 157332149, 148787160, 83836695, 83836695, 83836695, 157332149, 83836695, 83836695, 83836695, 146945235, 79993695, 54618959, 103277449, 104934673, 153290661, 184602939],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2450472, 2450472, 2592863, 4764852, 4764852, 4764852, 2450472, 4764852, 4764852, 4764852, 2623556, 4997543, 7415299, 3824912, 3762302, 2517818, 2060801]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 162744357, 162744357, 153802360, 86662597, 86662597, 86662597, 129133695, 86662597, 86662597, 86662597, 146945235, 82631748, 59300227, 105490156, 105880544, 153855435, 184989320],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2360284, 2360284, 2509291, 4596674, 4596674, 4596674, 3014949, 4596674, 4596674, 4596674, 2623556, 4836562, 6814824, 3742976, 3729393, 2508407, 2056131]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 146945235, 158171983, 149580849, 84283913, 84283913, 84283913, 158171983, 84283913, 84283913, 84283913, 146945235, 80411185, 54866852, 103394621, 105084363, 153320569, 184623399],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2623556, 2436477, 2579637, 4738237, 4738237, 4738237, 2436477, 4738237, 4738237, 4738237, 2623556, 4968715, 7379892, 3819956, 3757094, 2517319, 2060554]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 146945235, 165119687, 156047177, 87927479, 87927479, 87927479, 165119687, 87927479, 87927479, 87927479, 129133695, 83812548, 63734142, 106303919, 106303919, 154390366, 185355285],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2623556, 2320703, 2471884, 4530009, 4530009, 4530009, 2320703, 4530009, 4530009, 4530009, 3014949, 4766289, 6328258, 3714663, 3714663, 2499493, 2051709]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 159445662, 159445662, 150784546, 84962157, 84962157, 84962157, 159445662, 84962157, 84962157, 84962157, 146945235, 81044343, 55242802, 103572322, 105311382, 153365925, 184654429],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2415253, 2415253, 2559579, 4697872, 4697872, 4697872, 2415253, 4697872, 4697872, 4697872, 2623556, 4931034, 7326194, 3812439, 3749196, 2516564, 2060179]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 170456466, 170456466, 146945235, 90954364, 90954364, 90954364, 170698469, 90954364, 90954364, 90954364, 170456466, 86638224, 58564276, 105142292, 107317063, 153766646, 184928576],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2231772, 2231772, 2623556, 4377029, 4377029, 4377029, 2228847, 4377029, 4377029, 4377029, 2231772, 4598124, 6899726, 3755079, 3679413, 2509886, 2056866]⟩,
⟨42118,109257799158,5600946736,0,0,0,0,[105309456, 105309456, 105309456, 105309456, 105309456, 105309456, 105309456, 105309456, 146404487, 146404487, 138360284, 77961490, 77961490, 77961490, 146404487, 77961490, 77961490, 77961490, 149884521, 74509038, 91971944, 102968153, 102968153, 157797128, 187685967],[3749263, 3749263, 3749263, 3749263, 3749263, 3749263, 3749263, 3749263, 2635438, 2635438, 2812203, 5138209, 5138209, 5138209, 2635438, 5138209, 5138209, 5138209, 2574577, 5379819, 4325600, 3837995, 3837995, 2442723, 2023540]⟩,
⟨0,170455493590,0,0,0,0,0,[202924353, 250671239, 170456466, 170456466, 170456466, 170456466, 250671239, 202924353, 115173298, 146945235, 146945235, 172574734, 172574734, 172574734, 202924353, 172574734, 172574734, 172574734, 170456466, 162832962, 103566965, 126413828, 134636627, 159196014, 188642993],[1839373, 1445925, 2231772, 2231772, 2231772, 2231772, 1445925, 1839373, 3406077, 2623556, 2623556, 2206171, 2206171, 2206171, 1839373, 2206171, 2206171, 2206171, 2231772, 2358808, 3812665, 3091151, 2894027, 2419413, 2011974]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 159429565, 159429565, 150669699, 84897445, 84897445, 84897445, 159429565, 84897445, 84897445, 84897445, 146945235, 80983932, 75955171, 105289721, 105289721, 155864778, 186363980],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2415521, 2415521, 2561493, 4701723, 4701723, 4701723, 2415521, 4701723, 4701723, 4701723, 2623556, 4934629, 5277084, 3749949, 3749949, 2474923, 2039518]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 157875919, 146945235, 146945235, 84070116, 84070116, 84070116, 103936881, 84070116, 84070116, 84070116, 129133695, 80211600, 74629298, 105012802, 105012802, 155704817, 186254546],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2441410, 2623556, 2623556, 4750960, 4750960, 4750960, 3797018, 4750960, 4750960, 4750960, 3014949, 4982460, 5370240, 3759584, 3759584, 2477589, 2040840]⟩,
⟨58839,115995938667,17827357793,0,0,0,0,[132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 170456466, 146945235, 139471703, 92225390, 92225390, 92225390, 173085337, 92225390, 92225390, 92225390, 173085337, 87824760, 59268804, 105475303, 107742495, 153851644, 184986726],[2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2231772, 2623556, 2787780, 4312791, 4312791, 4312791, 2200000, 4312791, 4312791, 4312791, 2200000, 4535201, 6818449, 3743493, 3664612, 2508470, 2056163]⟩]
private theorem success : checkAll pk2_29_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_0_0 lg mn ≤ 103227531976733921 := by decide +kernel
theorem cert : Cert pk2_29_12_0_0 ![5000000000000,1490000000000,0,0] 103227531976733921 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_0_0 103227531976733921 ≤ 105565665755841932 := by decide +kernel
end pk2_29_12_0_0_v

namespace pk2_29_12_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![353895769618,8916359647,3940171526,0],
![0,0,0,0],
![0,0,0,0],
![307932248583,122823066341,0,1291290580],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1274068486,0],
![0,3046685510,0,168021535],
![448717934616,213763446926,74599342251,624403560],
![6687037336625,239009781877,0,1036033108],
![496690400413,0,0,0],
![42094650710097,930763738029,71416975177,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1081207610892,102855438410,20736818845,559874913]
  | some i => match i.val with
    | 1 => ![379917954010,95436492390,13952204020,451680078]
    | 3 => ![375235371010,95436492390,13952204020,457173505]
    | 4 => ![375235371010,95436492390,13952204020,457173505]
    | 5 => ![943316144517,97930827258,18092156250,645620953]
    | 7 => ![1184147856839,99012589393,18714480890,623955207]
    | 9 => ![955009734598,98320670314,18316428040,637804475]
    | 10 => ![1413858824828,99556272475,19027253281,613073111]
    | 12 => ![978219304598,99196513529,18761571436,622316907]
    | 13 => ![1064393732598,102180958248,20414337075,568909187]
    | 15 => ![2253207890948,97112439060,17585467560,667053603]
    | 16 => ![2508260738598,161930096088,41771398030,619906817]
    | 17 => ![1763884120431,97933801533,18093869522,645548578]
    | 18 => ![1721988139001,97439130651,17789565060,658420713]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41806058, 97166528, 97166528, 151744844, 183535855],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9747562, 4083405, 4083405, 2543577, 2073698]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41690515, 97166528, 97166528, 151730904, 183535855],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41690515, 97166528, 97166528, 151730904, 183535855],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 128094875, 128094875, 121056695, 68211470, 68211470, 68211470, 128094875, 68211470, 68211470, 68211470, 135502250, 67359461, 50680108, 101456634, 101456634, 152815457, 184277835],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3044053, 3044053, 3241242, 5899864, 5899864, 5899864, 3044053, 5899864, 5899864, 5899864, 2875005, 5977249, 8006517, 3901933, 3901933, 2525736, 2064730]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 131713040, 131713040, 124476060, 70138171, 70138171, 70138171, 131713040, 70138171, 70138171, 70138171, 139120415, 69158086, 56622755, 102101530, 102101530, 153532410, 184768327],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2958270, 2958270, 3145442, 5727985, 5727985, 5727985, 2958270, 5727985, 5727985, 5727985, 2795499, 5813887, 7147138, 3874653, 3874653, 2513789, 2058802]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 129398779, 129398779, 122288956, 68905809, 68905809, 68905809, 129398779, 68905809, 68905809, 68905809, 136806154, 68007644, 50968649, 101689040, 101689040, 152850268, 184301651],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3009124, 3009124, 3206718, 5836800, 5836800, 5836800, 3009124, 5836800, 5836800, 5836800, 2846353, 5918377, 7961024, 3892102, 3892102, 2525156, 2064442]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 133531486, 133531486, 126194591, 71106508, 71106508, 71106508, 129133695, 71106508, 71106508, 71106508, 140938861, 70062053, 62290990, 102425646, 102425646, 154216257, 185236170],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2918311, 2918311, 3097293, 5650851, 5650851, 5650851, 3014949, 5650851, 5650851, 5650851, 2755541, 5734048, 6476512, 3860943, 3860943, 2502394, 2053148]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 131986824, 131986824, 124734801, 70283963, 70283963, 70283963, 131986824, 70283963, 70283963, 70283963, 139394199, 69294187, 51541357, 102150328, 102150328, 152919363, 184348921],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2952254, 2952254, 3138192, 5716372, 5716372, 5716372, 2952254, 5716372, 5716372, 5716372, 2789483, 5801525, 7870729, 3872589, 3872589, 2524005, 2063871]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 141595925, 141595925, 133815929, 75400884, 75400884, 75400884, 141595925, 75400884, 75400884, 75400884, 115173298, 74070965, 53667756, 103361132, 103863039, 153175903, 184524429],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2741102, 2741102, 2912061, 5315450, 5315450, 5315450, 2741102, 5315450, 5315450, 5315450, 3406077, 5414714, 7551161, 3821372, 3800141, 2519730, 2061750]⟩,
⟨42118,97111654735,8235739231,0,0,0,0,[102017403, 102017403, 102017403, 102017403, 102017403, 102017403, 102017403, 102017403, 125149009, 125149009, 118272690, 66642774, 66642774, 66642774, 125149009, 66642774, 66642774, 66642774, 132556384, 65895042, 83002360, 100931568, 100931568, 156714989, 186945639],[3878212, 3878212, 3878212, 3878212, 3878212, 3878212, 3878212, 3878212, 3126588, 3126588, 3319241, 6042343, 6042343, 6042343, 3126588, 6042343, 6042343, 6042343, 2939738, 6110257, 4814506, 3924143, 3924143, 2460756, 2032488]⟩,
⟨0,161929312438,0,0,0,0,0,[242856911, 242856911, 242856911, 242856911, 242856911, 242856911, 202924353, 202924353, 170456466, 115173298, 115173298, 141521816, 141521816, 141521816, 170456466, 141521816, 141521816, 141521816, 146945235, 135796576, 89295924, 120201590, 125994708, 157474278, 187465095],[1510317, 1510317, 1510317, 1510317, 1510317, 1510317, 1839373, 1839373, 2231772, 3406077, 3406077, 2742731, 2742731, 2742731, 2231772, 2742731, 2742731, 2742731, 2623556, 2868538, 4460847, 3265199, 3102894, 2448103, 2026210]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 128104836, 128104836, 121066109, 68216775, 68216775, 68216775, 128104836, 68216775, 68216775, 68216775, 135512211, 67364412, 70928047, 101458409, 101458409, 155258278, 185949053],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3043774, 3043774, 3240978, 5899383, 5899383, 5899383, 3043774, 5899383, 5899383, 5899383, 2874786, 5976799, 5665067, 3901858, 3901858, 2485030, 2044532]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 126335622, 126335622, 119394104, 67274654, 67274654, 67274654, 126335622, 67274654, 67274654, 67274654, 133742997, 66484919, 69894242, 101143068, 101143068, 155133554, 185863725],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3093342, 3093342, 3287823, 5984952, 5984952, 5984952, 3093342, 5984952, 5984952, 5984952, 2913663, 6056681, 5747416, 3915197, 3915197, 2487108, 2045564]⟩,
⟨58839,102854653324,20483649965,0,0,0,0,[120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 143225358, 143225358, 129133695, 76399280, 76399280, 76399280, 129133695, 76399280, 76399280, 76399280, 115173298, 75002993, 54082651, 103557242, 104197217, 153225958, 184558673],[3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 2705297, 2705297, 3014949, 5246343, 5246343, 5246343, 3014949, 5246343, 5246343, 5246343, 3406077, 5342992, 7491901, 3813077, 3787960, 2518896, 2061336]⟩]
private theorem success : checkAll pk2_29_12_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_4_0 lg mn ≤ 97011959136771575 := by decide +kernel
theorem cert : Cert pk2_29_12_4_0 ![5000000000000,1490000000000,0,0] 97011959136771575 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_4_0 97011959136771575 ≤ 99350092915879586 := by decide +kernel
end pk2_29_12_4_0_v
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

namespace pk2_29_12_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![64958243600,10363279617,5415395506,0],
![0,0,0,7780962],
![0,0,0,0],
![0,65374943399,0,1396205793],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7605456106,0,352400204],
![641767065332,1180649007098,67650174401,683775509],
![6029120474122,0,0,1004086536],
![43345917861666,0,0,0],
![0,0,79555793092,0],
![39141097520010,239463561899,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1580129184670,115996730756,22720478556,507376875]
  | some i => match i.val with
    | 1 => ![379918035612,110417181766,10598993238,451680157]
    | 3 => ![375235368612,110550729619,10569040605,457173630]
    | 4 => ![375235368612,110550729619,10569040605,457173630]
    | 5 => ![1391689655270,111436925522,20010930326,593045187]
    | 7 => ![1581402726270,112900858553,20923696360,554638519]
    | 9 => ![1401735781420,111668598236,20155381434,588262647]
    | 10 => ![1761091541270,113556114083,21332253032,543191919]
    | 12 => ![1416971394232,112019964097,20374454511,581008742]
    | 13 => ![1551577506490,115165749346,22309936928,516923092]
    | 15 => ![2904801018790,109217957176,18135487756,644099847]
    | 16 => ![3131008055270,170456282490,51615189952,510791049]
    | 17 => ![2256361026610,111986443543,20353552052,570612331]
    | 18 => ![2202628692270,111557847773,20086325024,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 78364166, 78364166, 78364166, 55603719, 55603719, 55603719, 78364166, 55603719, 55603719, 55603719, 78364166, 51907518, 38966569, 88715136, 88715136, 151690028, 183493472],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5110337, 5110337, 5110337, 7278320, 7278320, 7278320, 5110337, 7278320, 7278320, 7278320, 5110337, 7812998, 10470719, 4490201, 4490201, 2544490, 2074210]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 88684097, 88684097, 151676088, 183483935],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4491769, 4491769, 2544723, 2074325]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 88684097, 88684097, 151676088, 183483935],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4491769, 4491769, 2544723, 2074325]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 121772928, 121772928, 121772928, 78719221, 78719221, 78719221, 121772928, 78719221, 78719221, 78719221, 121772928, 73486440, 51779470, 94795018, 96452242, 153235845, 184551019],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3221175, 3221175, 3221175, 5085760, 5085760, 5085760, 3221175, 5085760, 5085760, 5085760, 3221175, 5461275, 7833187, 4183720, 4113619, 2518731, 2061429]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 137632572, 137632572, 137632572, 81545123, 81545123, 81545123, 137632572, 81545123, 81545123, 81545123, 137632572, 76124493, 56460738, 97007725, 97398113, 153800619, 184937400],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2828193, 2828193, 2828193, 4901231, 4901231, 4901231, 2828193, 4901231, 4901231, 4901231, 2828193, 5265363, 7167995, 4090122, 4073609, 2509320, 2056759]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 122612762, 122612762, 122612762, 79166439, 79166439, 79166439, 122612762, 79166439, 79166439, 79166439, 122612762, 73903930, 52027363, 94912190, 96601932, 153265753, 184571479],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3197645, 3197645, 3197645, 5054805, 5054805, 5054805, 3197645, 5054805, 5054805, 5054805, 3197645, 5428020, 7794103, 4178764, 4107287, 2518233, 2061181]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 152654209, 152654209, 146965035, 82810004, 82810004, 82810004, 152654209, 82810004, 82810004, 82810004, 146945235, 77305293, 60894653, 97821488, 97821488, 154335550, 185303365],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2528423, 2528423, 2623226, 4825954, 4825954, 4825954, 2528423, 4825954, 4825954, 4825954, 2623556, 5183630, 6630884, 4055700, 4055700, 2500406, 2052336]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 123886441, 123886441, 123886441, 79844683, 79844683, 79844683, 123886441, 79844683, 79844683, 79844683, 123886441, 74537088, 52403313, 95089891, 96828951, 153311109, 184602509],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3161961, 3161961, 3161961, 5007858, 5007858, 5007858, 3161961, 5007858, 5007858, 5007858, 3161961, 5377585, 7734829, 4171247, 4097684, 2517477, 2060806]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 135139248, 135139248, 135139248, 85836889, 85836889, 85836889, 135139248, 85836889, 85836889, 85836889, 135139248, 80130969, 55724787, 96659861, 98834632, 153711830, 184876656],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2882982, 2882982, 2882982, 4645814, 4645814, 4645814, 2882982, 4645814, 4645814, 4645814, 2882982, 4988041, 7262735, 4104837, 4012844, 2510800, 2057493]⟩,
⟨42118,109217173715,5609759377,0,0,0,0,[105438811, 105438811, 105438811, 105438811, 105438811, 105438811, 105438811, 105438811, 136923669, 136923669, 129400390, 72912898, 72912898, 72912898, 136923669, 72912898, 72912898, 72912898, 136923669, 68066087, 89116274, 94508778, 94508778, 157740360, 187632712],[3744762, 3744762, 3744762, 3744762, 3744762, 3744762, 3744762, 3744762, 2843771, 2843771, 3009088, 5506961, 5506961, 5506961, 2843771, 5506961, 5506961, 5506961, 2843771, 5913069, 4469927, 4197388, 4197388, 2443669, 2024184]⟩,
⟨0,170455493590,0,0,0,0,0,[202924353, 202924353, 170456466, 250671239, 202924353, 202924353, 170456466, 202924353, 146945235, 129133695, 146945235, 170456466, 170456466, 176565227, 202924353, 176565227, 176565227, 176565227, 202924353, 146945235, 94698049, 115081452, 129202770, 158413775, 188093419],[1839373, 1839373, 2231772, 1445925, 1839373, 1839373, 2231772, 1839373, 2623556, 3014949, 2623556, 2231772, 2231772, 2157943, 1839373, 2157943, 2157943, 2157943, 1839373, 2623556, 4187822, 3409272, 3013431, 2432448, 2018616]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 149819392, 149819392, 141587557, 79779970, 79779970, 79779970, 149819392, 79779970, 79779970, 79779970, 146945235, 74476677, 73115682, 96807290, 96807290, 155809962, 186312060],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2575662, 2575662, 2741286, 5012337, 5012337, 5012337, 2575662, 5012337, 5012337, 5012337, 2623556, 5382397, 5490808, 4098601, 4098601, 2475837, 2040145]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 146945235, 146945235, 140119276, 78952642, 78952642, 78952642, 148265746, 78952642, 78952642, 78952642, 129133695, 73704345, 71789809, 96530371, 96530371, 155650001, 186202626],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2623556, 2623556, 2773550, 5069603, 5069603, 5069603, 2601551, 5069603, 5069603, 5069603, 3014949, 5443918, 5596422, 4110314, 4110314, 2478502, 2041468]⟩,
⟨58839,115995938667,17827357793,0,0,0,0,[132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 137526116, 137526116, 137526116, 87107915, 87107915, 87107915, 137526116, 87107915, 87107915, 87107915, 137526116, 81317504, 56429315, 96992872, 99260064, 153796828, 184934806],[2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2830533, 2830533, 2830533, 4571430, 4571430, 4571430, 2830533, 4571430, 4571430, 4571430, 2830533, 4914777, 7172040, 4090750, 3994848, 2509383, 2056790]⟩]
private theorem success : checkAll pk2_29_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_8_0 lg mn ≤ 101732869616896688 := by decide +kernel
theorem cert : Cert pk2_29_12_8_0 ![5000000000000,1490000000000,0,0] 101732869616896688 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_8_0 101732869616896688 ≤ 104071003396004699 := by decide +kernel
end pk2_29_12_8_0_v

namespace pk2_29_13_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![265704626256,4908508121,2274817346,232035],
![0,0,0,0],
![0,0,0,0],
![0,93071350914,0,1538698529],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1116276021,0],
![0,2929704719,0,191933282],
![729768195346,273873247293,1021938718,1756314423],
![6029120474122,218758370571,67215004265,0],
![852216497896,0,0,0],
![42493701363771,924934215483,60792390363,0],
![39141097520010,0,18763402730,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![998784579219,99780076594,19155999607,608593957]
  | some i => match i.val with
    | 1 => ![379918035611,95398032784,13960787257,451680219]
    | 3 => ![375235372764,95436133774,13952203961,457173446]
    | 4 => ![375235372764,95436133774,13952203961,457173446]
    | 5 => ![943316149492,97930827258,18092156248,645607427]
    | 7 => ![1184147856840,99012589393,18714480888,623955207]
    | 9 => ![955009734599,98320670314,18316428038,637804475]
    | 10 => ![1413858824829,99556272475,19027253353,613073111]
    | 12 => ![978219304599,99196513529,18761571371,622316907]
    | 13 => ![1064393732599,102180958248,20414337073,571272582]
    | 15 => ![1768907046599,97210278535,17619645928,663980467]
    | 16 => ![1819825710599,140482277358,37509808117,451020380]
    | 17 => ![1354943569929,97933801533,18093869567,645547743]
    | 18 => ![1319243726949,97439130651,17789565058,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95396977240,13959778985,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 94392995, 94392995, 89206567, 50264976, 50264976, 50264976, 94392995, 50264976, 50264976, 50264976, 94713540, 50149894, 38966569, 88692991, 88692991, 151690028, 183493472],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 4203239, 4203239, 4465364, 8071968, 8071968, 8071968, 4203239, 8071968, 8071968, 8071968, 4187167, 8090113, 10470719, 4491320, 4491320, 2544490, 2074210]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 88684097, 88684097, 151676088, 183483935],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4491769, 4491769, 2544723, 2074325]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 88684097, 88684097, 151676088, 183483935],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4491769, 4491769, 2544723, 2074325]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 118412583, 118412583, 111906397, 63055592, 63055592, 63055592, 118412583, 63055592, 63055592, 63055592, 124902560, 62090267, 47840619, 92933231, 92974203, 152760641, 184225915],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3315322, 3315322, 3519740, 6397965, 6397965, 6397965, 3315322, 6397965, 6397965, 6397965, 3133492, 6497132, 8490562, 4277016, 4274946, 2526650, 2065358]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 122030748, 122030748, 115325762, 64982293, 64982293, 64982293, 122030748, 64982293, 64982293, 64982293, 128520725, 63888892, 53783266, 93619099, 93619099, 153477594, 184716407],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3213952, 3213952, 3401805, 6200037, 6200037, 6200037, 3213952, 6200037, 6200037, 6200037, 3032122, 6312361, 7534662, 4242352, 4242352, 2514703, 2059430]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 119716487, 119716487, 113138658, 63749931, 63749931, 63749931, 115173298, 63749931, 63749931, 63749931, 126206464, 62738450, 48129160, 93069616, 93206609, 152795452, 184249731],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3278790, 3278790, 3476867, 6326636, 6326636, 6326636, 3406077, 6326636, 6326636, 6326636, 3096961, 6430544, 8439919, 4270123, 4263200, 2526070, 2065070]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 123849194, 123849194, 117044293, 65950630, 65950630, 65950630, 123849194, 65950630, 65950630, 65950630, 130339171, 64792860, 59451501, 93943215, 93943215, 154161441, 185184250],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3163004, 3163004, 3353657, 6105208, 6105208, 6105208, 3163004, 6105208, 6105208, 6105208, 2988459, 6219497, 6797372, 4225971, 4225971, 2503307, 2053776]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 122304532, 122304532, 115584503, 65128085, 65128085, 65128085, 122304532, 65128085, 65128085, 65128085, 128794509, 64024993, 48701868, 93340320, 93667897, 152864547, 184297001],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3206281, 3206281, 3394556, 6185060, 6185060, 6185060, 3206281, 6185060, 6185060, 6185060, 3024452, 6298379, 8340710, 4256442, 4239886, 2524918, 2064499]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 131913633, 131913633, 124665631, 70245006, 70245006, 70245006, 131913633, 70245006, 70245006, 70245006, 138403610, 68801771, 50828267, 94345410, 95380608, 153121087, 184472509],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2953862, 2953862, 3140130, 5719475, 5719475, 5719475, 2953862, 5719475, 5719475, 5719475, 2811251, 5846249, 7983158, 4205644, 4158949, 2520644, 2062378]⟩,
⟨42118,97209491949,8214515973,0,0,0,0,[102439748, 102439748, 102439748, 102439748, 102439748, 102439748, 102439748, 102439748, 115665430, 115665430, 109310186, 61592712, 61592712, 61592712, 115665430, 61592712, 61592712, 61592712, 122155407, 60724630, 68212498, 92484555, 92484555, 155218415, 185907363],[3860347, 3860347, 3860347, 3860347, 3860347, 3860347, 3860347, 3860347, 3392289, 3392289, 3610068, 6550354, 6550354, 6550354, 3392289, 6550354, 6550354, 6550354, 3210459, 6650499, 5899771, 4299693, 4299693, 2485694, 2045036]⟩,
⟨0,140481492559,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 146945235, 170456466, 170456466, 123172162, 123172162, 123172162, 129133695, 123172162, 123172162, 123172162, 170456466, 118210648, 69468943, 103156346, 113096122, 155369999, 186011067],[1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 2231772, 1839373, 2623556, 2231772, 2231772, 3181973, 3181973, 3181973, 3014949, 3181973, 3181973, 3181973, 2231772, 3320979, 5785653, 3830035, 3478347, 2483168, 2043783]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 118422544, 118422544, 111915811, 63060897, 63060897, 63060897, 118422544, 63060897, 63060897, 63060897, 124912521, 62095219, 57997737, 92975978, 92975978, 153986051, 185064260],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3315043, 3315043, 3519412, 6397420, 6397420, 6397420, 3315043, 6397420, 6397420, 6397420, 3133213, 6496623, 6970134, 4274856, 4274856, 2506230, 2055226]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 116653330, 116653330, 110243807, 62118776, 62118776, 62118776, 116653330, 62118776, 62118776, 62118776, 123143307, 61215725, 57116823, 92660637, 92660637, 153879773, 184991551],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3364611, 3364611, 3577585, 6494203, 6494203, 6494203, 3364611, 6494203, 6494203, 6494203, 3182781, 6593844, 7083536, 4290793, 4290793, 2508001, 2056105]⟩,
⟨52591,99779287367,16691622650,0,0,0,0,[111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 124597719, 115173298, 117751691, 66349225, 66349225, 66349225, 124597719, 66349225, 66349225, 66349225, 131087696, 65164959, 49209328, 93580182, 94076631, 152925770, 184338885],[3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3142033, 3406077, 3333838, 6069005, 6069005, 6069005, 3142033, 6069005, 6069005, 6069005, 2972011, 6181272, 8252803, 4244319, 4219229, 2523898, 2063992]⟩]
private theorem success : checkAll pk2_29_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_12_0 lg mn ≤ 93472409578621626 := by decide +kernel
theorem cert : Cert pk2_29_13_12_0 ![5000000000000,1490000000000,0,0] 93472409578621626 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_12_0 93472409578621626 ≤ 95748052651156369 := by decide +kernel
end pk2_29_13_12_0_v

namespace pk2_29_13_13_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![265704626256,4908508121,2274817346,0],
![0,0,0,0],
![0,0,0,0],
![0,93071350914,0,1538930563],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1116276021,0],
![0,2929704719,0,191933282],
![729768195346,273873247293,583882056,587893958],
![6029120474122,1143692586053,67661605953,1168188431],
![727397773260,0,0,0],
![42618520088407,0,79547248066,0],
![39141097520010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![905069142599,96858703522,17358602335,675023062]
  | some i => match i.val with
    | 1 => ![379918035611,95398032785,13960787258,451680220]
    | 3 => ![375235372764,95436133774,13952204007,457173632]
    | 4 => ![375235372764,95436133774,13952204007,457173632]
    | 5 => ![943316149492,97930827258,18092156297,645607427]
    | 7 => ![1184147856840,99012589393,18714480937,623955207]
    | 9 => ![955009734599,98320670314,18316427600,637804475]
    | 10 => ![1413858824829,99556272475,19027253353,613073111]
    | 12 => ![978219304599,99196513529,18761571371,622316907]
    | 13 => ![1064393732599,102180958248,20414337122,571504617]
    | 15 => ![1714376675409,97214907941,17623085237,663834955]
    | 16 => ![1819825710599,140482277358,36096401138,653087879]
    | 17 => ![1308888293469,97933801533,18093869567,645547743]
    | 18 => ![1273886247599,97439130651,17789564678,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95396977240,13959778985,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 94392995, 94392995, 89206567, 50264976, 50264976, 50264976, 94392995, 50264976, 50264976, 50264976, 94713540, 50149894, 38966569, 88701846, 88701846, 151690028, 183493472],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 4203239, 4203239, 4465364, 8071968, 8071968, 8071968, 4203239, 8071968, 8071968, 8071968, 4187167, 8090113, 10470719, 4490872, 4490872, 2544490, 2074210]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 88684097, 88692952, 151676088, 183483935],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4491769, 4491322, 2544723, 2074325]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 88684097, 88692952, 151676088, 183483935],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4491769, 4491322, 2544723, 2074325]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 118412583, 118412583, 111906397, 63055592, 63055592, 63055592, 118412583, 63055592, 63055592, 63055592, 124902560, 62090267, 47840619, 92933231, 92983058, 152760641, 184225915],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3315322, 3315322, 3519740, 6397965, 6397965, 6397965, 3315322, 6397965, 6397965, 6397965, 3133492, 6497132, 8490562, 4277016, 4274498, 2526650, 2065358]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 122030748, 122030748, 115325762, 64982293, 64982293, 64982293, 122030748, 64982293, 64982293, 64982293, 128520725, 63888892, 53783266, 93627954, 93627954, 153477594, 184716407],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3213952, 3213952, 3401805, 6200037, 6200037, 6200037, 3213952, 6200037, 6200037, 6200037, 3032122, 6312361, 7534662, 4241905, 4241905, 2514703, 2059430]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 119716487, 119716487, 113138658, 63749931, 63749931, 63749931, 119716487, 63749931, 63749931, 63749931, 126206464, 62738450, 48129160, 93069616, 93215463, 152795452, 184249731],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3278790, 3278790, 3476867, 6326636, 6326636, 6326636, 3278790, 6326636, 6326636, 6326636, 3096961, 6430544, 8439919, 4270123, 4262752, 2526070, 2065070]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 123849194, 123849194, 117044293, 65950630, 65950630, 65950630, 123849194, 65950630, 65950630, 65950630, 130339171, 64792860, 59451501, 93952070, 93952070, 154161441, 185184250],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3163004, 3163004, 3353657, 6105208, 6105208, 6105208, 3163004, 6105208, 6105208, 6105208, 2988459, 6219497, 6797372, 4225524, 4225524, 2503307, 2053776]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 122304532, 122304532, 115584503, 65128085, 65128085, 65128085, 122304532, 65128085, 65128085, 65128085, 128794509, 64024993, 48701868, 93340320, 93676752, 152864547, 184297001],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3206281, 3206281, 3394556, 6185060, 6185060, 6185060, 3206281, 6185060, 6185060, 6185060, 3024452, 6298379, 8340710, 4256442, 4239439, 2524918, 2064499]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 131913633, 131913633, 124665631, 70245006, 70245006, 70245006, 131913633, 70245006, 70245006, 70245006, 138403610, 68801771, 50828267, 94345410, 95389463, 153121087, 184472509],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2953862, 2953862, 3140130, 5719475, 5719475, 5719475, 2953862, 5719475, 5719475, 5719475, 2811251, 5846249, 7983158, 4205644, 4158575, 2520644, 2062378]⟩,
⟨42118,97214123709,8213511232,0,0,0,0,[102459742, 102459742, 102459742, 102459742, 102459742, 102459742, 102459742, 102459742, 115685424, 115685424, 109329082, 61603359, 61603359, 61603359, 115685424, 61603359, 61603359, 61603359, 122175401, 60734569, 66866933, 92496974, 92496974, 155056079, 185796303],[3859501, 3859501, 3859501, 3859501, 3859501, 3859501, 3859501, 3859501, 3391729, 3391729, 3609411, 6549125, 6549125, 6549125, 3391729, 6549125, 6549125, 6549125, 3209899, 6649352, 6021984, 4299065, 4299065, 2488399, 2046378]⟩,
⟨0,140481492559,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 103936881, 146945235, 118796289, 118796289, 118796289, 129133695, 118796289, 118796289, 118796289, 129133695, 114125657, 69468943, 103156346, 111640306, 155369999, 186011067],[1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 2231772, 3797018, 2623556, 3304572, 3304572, 3304572, 3014949, 3304572, 3304572, 3304572, 3014949, 3442527, 5785653, 3830035, 3528998, 2483168, 2043783]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 118422544, 118422544, 111915811, 63060897, 63060897, 63060897, 118422544, 63060897, 63060897, 63060897, 124912521, 62095219, 56861298, 92984833, 92984833, 153848945, 184970461],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3315043, 3315043, 3519412, 6397420, 6397420, 6397420, 3315043, 6397420, 6397420, 6397420, 3133213, 6496623, 7116430, 4274408, 4274408, 2508515, 2056359]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 116653330, 115173298, 110243807, 62118776, 62118776, 62118776, 116653330, 62118776, 62118776, 62118776, 123143307, 61215725, 55997602, 92669491, 92669491, 153744744, 184899174],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3364611, 3406077, 3577585, 6494203, 6494203, 6494203, 3364611, 6494203, 6494203, 6494203, 3182781, 6593844, 7227615, 4290346, 4290346, 2510251, 2057221]⟩,
⟨45487,96857914461,12256954019,0,0,0,0,[100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 114147735, 114147735, 107875882, 60784528, 60784528, 60784528, 114147735, 60784528, 60784528, 60784528, 120637712, 59970169, 46896850, 92222898, 92222898, 152646780, 184148019],[3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3441759, 3441759, 3659971, 6643589, 6643589, 6643589, 3441759, 6643589, 6643589, 6643589, 3252980, 6737537, 8669431, 4312917, 4312917, 2528547, 2066299]⟩]
private theorem success : checkAll pk2_29_13_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_13_0 lg mn ≤ 93173012855572888 := by decide +kernel
theorem cert : Cert pk2_29_13_13_0 ![5000000000000,1490000000000,0,0] 93173012855572888 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_13_0 93173012855572888 ≤ 95448655928107631 := by decide +kernel
end pk2_29_13_13_0_v

namespace pk2_29_13_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![661828018201,131739425988,3940171526,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1297260911],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3132886866,1256331871,0],
![0,0,0,165615440],
![448717934616,452687027447,74617078867,620839324],
![6681456735533,0,0,1037660178],
![353897212945,0,0,0],
![42243024498658,930763738029,52668324907,0],
![39148176997450,0,18748650271,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![905069142597,96858703522,17358602335,675023458]
  | some i => match i.val with
    | 1 => ![379917954009,95436492390,13952204164,451680044]
    | 3 => ![375235368612,95436492390,13952204006,457173505]
    | 4 => ![375235368612,95436492390,13952204006,457173505]
    | 5 => ![943316144517,97930827258,18092156249,645607427]
    | 7 => ![1184147856839,99012589393,18714480889,623955207]
    | 9 => ![955009734597,98320670314,18316428039,637804475]
    | 10 => ![1413858824827,99556272475,19027253281,613073111]
    | 12 => ![978219304597,99196513529,18761571406,622316907]
    | 13 => ![1064393732597,102180958248,20414337074,568909187]
    | 15 => ![1715510371657,97163099959,17584618491,665462238]
    | 16 => ![1980525100597,138315889520,34161636364,451252415]
    | 17 => ![1308888293467,97933801533,18093869522,645547743]
    | 18 => ![1273886247597,97439130651,17789565059,656793643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111329641, 55343019, 41806058, 97166528, 97166528, 151744844, 183535855],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3539807, 7311880, 9747562, 4083405, 4083405, 2543577, 2073698]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111329641, 55343019, 41690515, 97166528, 97166528, 151730904, 183535855],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3539807, 7311880, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111329641, 55343019, 41690515, 97166528, 97166528, 151730904, 183535855],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3539807, 7311880, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 128094875, 128094875, 121056695, 68211470, 68211470, 68211470, 128094875, 68211470, 68211470, 68211470, 135399130, 67308199, 50680108, 101456634, 101456634, 152815457, 184277835],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3044053, 3044053, 3241242, 5899864, 5899864, 5899864, 3044053, 5899864, 5899864, 5899864, 2877271, 5981905, 8006517, 3901933, 3901933, 2525736, 2064730]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 131713040, 131713040, 124476060, 70138171, 70138171, 70138171, 131713040, 70138171, 70138171, 70138171, 139017295, 69106824, 56622755, 102101530, 102101530, 153532410, 184768327],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2958270, 2958270, 3145442, 5727985, 5727985, 5727985, 2958270, 5727985, 5727985, 5727985, 2797765, 5818543, 7147138, 3874653, 3874653, 2513789, 2058802]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 129398779, 129398779, 122288956, 68905809, 68905809, 68905809, 129133695, 68905809, 68905809, 68905809, 115173298, 67956382, 50968649, 101689040, 101689040, 152850268, 184301651],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3009124, 3009124, 3206718, 5836800, 5836800, 5836800, 3014949, 5836800, 5836800, 5836800, 3406077, 5923033, 7961024, 3892102, 3892102, 2525156, 2064442]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 129133695, 115173298, 126194591, 71106508, 71106508, 71106508, 133531486, 71106508, 71106508, 71106508, 140835741, 70010791, 62290990, 102425646, 102425646, 154216257, 185236170],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3014949, 3406077, 3097293, 5650851, 5650851, 5650851, 2918311, 5650851, 5650851, 5650851, 2757807, 5738132, 6476512, 3860943, 3860943, 2502394, 2053148]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 131986824, 131986824, 124734801, 70283963, 70283963, 70283963, 131986824, 70283963, 70283963, 70283963, 103936881, 69242925, 51541357, 102150328, 102150328, 152919363, 184348921],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2952254, 2952254, 3138192, 5716372, 5716372, 5716372, 2952254, 5716372, 5716372, 5716372, 3797018, 5806181, 7870729, 3872589, 3872589, 2524005, 2063871]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 141595925, 141595925, 133815929, 75400884, 75400884, 75400884, 141595925, 75400884, 75400884, 75400884, 129133695, 74019703, 53667756, 103296043, 103863039, 153175903, 184524429],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2741102, 2741102, 2912061, 5315450, 5315450, 5315450, 2741102, 5315450, 5315450, 5315450, 3014949, 5418797, 7551161, 3824125, 3800141, 2519730, 2061750]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 125144074, 125144074, 118268026, 66640146, 66640146, 66640146, 125144074, 66640146, 66640146, 66640146, 132448329, 65841327, 69734397, 100930688, 100930688, 155114270, 185850532],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3126726, 3126726, 3319372, 6042582, 6042582, 6042582, 3126726, 6042582, 6042582, 6042582, 2942113, 6115136, 5761543, 3924180, 3924180, 2487430, 2045723]⟩,
⟨0,138315100518,0,0,0,0,0,[198614111, 198614111, 198614111, 198614111, 198614111, 198614111, 198614111, 198614111, 170456466, 146945235, 170456466, 117962183, 117962183, 117962183, 129133695, 117962183, 117962183, 117962183, 129133695, 113751783, 76273770, 113981286, 118108945, 155903215, 186390277],[1891466, 1891466, 1891466, 1891466, 1891466, 1891466, 1891466, 1891466, 2231772, 2623556, 2231772, 3327941, 3327941, 3327941, 3014949, 3327941, 3327941, 3327941, 3014949, 3455535, 5255031, 3447550, 3323829, 2474283, 2039200]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 128104836, 128104836, 121066109, 68216775, 68216775, 68216775, 128104836, 68216775, 68216775, 68216775, 135409091, 67313150, 59700787, 101458409, 101458409, 153903761, 185022381],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3043774, 3043774, 3240978, 5899383, 5899383, 5899383, 3043774, 5899383, 5899383, 5899383, 2877052, 5981455, 6768614, 3901858, 3901858, 2507601, 2055732]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 126335622, 126335622, 115173298, 67274654, 67274654, 67274654, 126335622, 67274654, 67274654, 67274654, 129133695, 66433657, 58837091, 101143068, 101143068, 153799560, 184951094],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3093342, 3093342, 3406077, 5984952, 5984952, 5984952, 3093342, 5984952, 5984952, 5984952, 3014949, 6061336, 6868253, 3915197, 3915197, 2509338, 2056593]⟩,
⟨45487,96857914461,12256954019,0,0,0,0,[100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 123830027, 115173298, 117026179, 65940406, 65940406, 65940406, 123830027, 65940406, 65940406, 65940406, 131134282, 65188101, 49736339, 100696474, 100696474, 152701596, 184199939],[3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3163541, 3406077, 3354165, 6106137, 6106137, 6106137, 3163541, 6106137, 6106137, 6106137, 2970988, 6178895, 8161509, 3934088, 3934088, 2527634, 2065672]⟩]
private theorem success : checkAll pk2_29_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_5_0 lg mn ≤ 94588166155422281 := by decide +kernel
theorem cert : Cert pk2_29_13_5_0 ![5000000000000,1490000000000,0,0] 94588166155422281 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_5_0 94588166155422281 ≤ 96863809227957024 := by decide +kernel
end pk2_29_13_5_0_v

namespace pk2_29_13_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![64958243600,10363279617,5415395506,0],
![0,0,0,0],
![0,0,0,0],
![0,65374943399,0,1403986754],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7605456106,0,352400204],
![641767065332,1180649007098,67650174401,683775509],
![6029120474122,0,0,996305575],
![43345917861666,0,0,0],
![0,0,79555793093,0],
![39141097520010,239463561899,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1470188864860,113247230306,21139659398,563452664]
  | some i => match i.val with
    | 1 => ![379918035612,110417181766,10598993238,451680158]
    | 3 => ![375235368612,110550729619,10569040605,457173631]
    | 4 => ![375235368612,110550729619,10569040605,457173631]
    | 5 => ![1391689655270,111436925522,20010930326,600826149]
    | 7 => ![1581402726270,112900858553,20923696360,554638519]
    | 9 => ![1401735781420,111668598236,20155381434,596043609]
    | 10 => ![1761091541270,113556114083,21332253032,543191919]
    | 12 => ![1416971394232,112019964097,20374454511,588789704]
    | 13 => ![1551577506490,115165749346,22309936928,524704054]
    | 15 => ![2361928241270,109348377463,18250631366,640093795]
    | 16 => ![2543047872940,150944302236,44684893736,518572011]
    | 17 => ![1799878589990,111986443543,20353552052,570612331]
    | 18 => ![1753062709270,111557847773,20086325024,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 78364166, 78364166, 78364166, 55603719, 55603719, 55603719, 78364166, 55603719, 55603719, 55603719, 78364166, 51907518, 38966569, 88715136, 88715136, 151690028, 183493472],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5110337, 5110337, 5110337, 7278320, 7278320, 7278320, 5110337, 7278320, 7278320, 7278320, 5110337, 7812998, 10470719, 4490201, 4490201, 2544490, 2074210]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 88684097, 88684097, 151676088, 183483935],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4491769, 4491769, 2544723, 2074325]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 88684097, 88684097, 151676088, 183483935],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4491769, 4491769, 2544723, 2074325]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 121772928, 121772928, 121772928, 78719221, 78719221, 78719221, 121772928, 78719221, 78719221, 78719221, 121772928, 73486440, 51779470, 94795018, 96452242, 153235845, 184551019],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3221175, 3221175, 3221175, 5085760, 5085760, 5085760, 3221175, 5085760, 5085760, 5085760, 3221175, 5461275, 7833187, 4183720, 4113619, 2518731, 2061429]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 137632572, 137632572, 137632572, 81545123, 81545123, 81545123, 137632572, 81545123, 81545123, 81545123, 137632572, 76124493, 56460738, 97007725, 97398113, 153800619, 184937400],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2828193, 2828193, 2828193, 4901231, 4901231, 4901231, 2828193, 4901231, 4901231, 4901231, 2828193, 5265363, 7167995, 4090122, 4073609, 2509320, 2056759]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 122612762, 122612762, 122612762, 79166439, 79166439, 79166439, 122612762, 79166439, 79166439, 79166439, 122612762, 73903930, 52027363, 94912190, 96601932, 153265753, 184571479],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3197645, 3197645, 3197645, 5054805, 5054805, 5054805, 3197645, 5054805, 5054805, 5054805, 3197645, 5428020, 7794103, 4178764, 4107287, 2518233, 2061181]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 152654209, 152654209, 146965035, 82810004, 82810004, 82810004, 152654209, 82810004, 82810004, 82810004, 146945235, 77305293, 60894653, 97821488, 97821488, 154335550, 185303365],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2528423, 2528423, 2623226, 4825954, 4825954, 4825954, 2528423, 4825954, 4825954, 4825954, 2623556, 5183630, 6630884, 4055700, 4055700, 2500406, 2052336]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 123886441, 123886441, 123886441, 79844683, 79844683, 79844683, 123886441, 79844683, 79844683, 79844683, 123886441, 74537088, 52403313, 95089891, 96828951, 153311109, 184602509],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3161961, 3161961, 3161961, 5007858, 5007858, 5007858, 3161961, 5007858, 5007858, 5007858, 3161961, 5377585, 7734829, 4171247, 4097684, 2517477, 2060806]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 135139248, 135139248, 135139248, 85836889, 85836889, 85836889, 135139248, 85836889, 85836889, 85836889, 135139248, 80130969, 55724787, 96659861, 98834632, 153711830, 184876656],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2882982, 2882982, 2882982, 4645814, 4645814, 4645814, 2882982, 4645814, 4645814, 4645814, 2882982, 4988041, 7262735, 4104837, 4012844, 2510800, 2057493]⟩,
⟨42118,109347589900,5581468953,0,0,0,0,[106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 137593107, 137593107, 130033046, 73269379, 73269379, 73269379, 137593107, 73269379, 73269379, 73269379, 137593107, 68398871, 75720611, 94628098, 94628098, 156124234, 186527065],[3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 2829061, 2829061, 2995186, 5478565, 5478565, 5478565, 2829061, 5478565, 5478565, 5478565, 2829061, 5882843, 5293319, 4191357, 4191357, 2470600, 2037547]⟩,
⟨0,150943520244,0,0,0,0,0,[202924353, 202924353, 170456466, 212593869, 202924353, 202924353, 170456466, 202924353, 146945235, 129133695, 146945235, 155109200, 155109200, 155109200, 202924353, 155109200, 155109200, 155109200, 202924353, 144798473, 80189832, 108223816, 122021116, 156663425, 186895944],[1839373, 1839373, 2231772, 1759693, 1839373, 1839373, 2231772, 1839373, 2623556, 3014949, 2623556, 2487514, 2487514, 2487514, 1839373, 2487514, 2487514, 2487514, 1839373, 2670729, 4983967, 3647865, 3214222, 2461615, 2033088]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 149819392, 149819392, 141587557, 79779970, 79779970, 79779970, 149819392, 79779970, 79779970, 79779970, 146945235, 74476677, 61851746, 96807290, 96807290, 154451019, 185382361],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2575662, 2575662, 2741286, 5012337, 5012337, 5012337, 2575662, 5012337, 5012337, 5012337, 2623556, 5382397, 6521635, 4098601, 4098601, 2498482, 2051381]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 146945235, 146945235, 140119276, 78952642, 78952642, 78952642, 148265746, 78952642, 78952642, 78952642, 129133695, 73704345, 60696539, 96530371, 96530371, 154311649, 185287013],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2623556, 2623556, 2773550, 5069603, 5069603, 5069603, 2601551, 5069603, 5069603, 5069603, 3014949, 5443918, 6653740, 4110314, 4110314, 2500804, 2052534]⟩,
⟨52591,113246443560,13966007059,0,0,0,0,[122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 128335308, 128335308, 128335308, 82213739, 82213739, 82213739, 128335308, 82213739, 82213739, 82213739, 128335308, 76748664, 53716478, 95710588, 97621909, 153469537, 184710895],[3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3037317, 3037317, 3037317, 4861439, 4861439, 4861439, 3037317, 4861439, 4861439, 4861439, 3037317, 5222159, 7544202, 4144991, 4064142, 2514837, 2059496]⟩]
private theorem success : checkAll pk2_29_13_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_8_0 lg mn ≤ 99543981945316120 := by decide +kernel
theorem cert : Cert pk2_29_13_8_0 ![5000000000000,1490000000000,0,0] 99543981945316120 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_8_0 99543981945316120 ≤ 101819625017850863 := by decide +kernel
end pk2_29_13_8_0_v

namespace pk2_29_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013808,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![733255172568,19720108820,8742632945,0],
![0,0,0,0],
![0,0,0,0],
![0,95543664417,0,1004658965],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9892303178,0,281020712],
![0,0,0,0],
![0,160790070147,5492391638,668991932],
![6797304475436,271580169574,72091232948,905381319],
![40299213726966,0,0,0],
![0,949591992980,41671642775,0],
![38408058643610,0,18512250727,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2060310425420,126403604691,24412618281,470193571]
  | some i => match i.val with
    | 1 => ![379918035612,113882893145,9823266256,451680206]
    | 3 => ![375235374036,114009576172,9794834461,457173444]
    | 4 => ![375235374036,114009576172,9794834461,457173444]
    | 5 => ![1826965646332,121996596998,21647719549,543889568]
    | 7 => ![1962443050780,123679672425,22808244558,505448239]
    | 9 => ![1833410278390,122087294478,21724081533,541307228]
    | 10 => ![2088561803920,124512055795,23298508948,494675191]
    | 12 => ![1835623589380,122118443129,21750306765,540420393]
    | 13 => ![2019322818412,125579039640,23926958596,480865483]
    | 15 => ![3491641414330,119584600852,19438252783,613921548]
    | 16 => ![4411594040420,271604534919,52433445408,383865567]
    | 17 => ![2723486940420,122784770365,22281150503,517030719]
    | 18 => ![2658945127128,122469146819,22045552021,523207688]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 130184903, 130184903, 123330220, 69492530, 69492530, 69492530, 130184903, 69492530, 69492530, 69492530, 130184903, 64873084, 46630904, 103657673, 103657689, 145831568, 177992547],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2991849, 2991849, 3177544, 5783510, 5783510, 5783510, 2991849, 5783510, 5783510, 5783510, 2991849, 6211256, 8719835, 3808828, 3808828, 2648028, 2140693]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 103628210, 103628226, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 103628210, 103628226, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 176372332, 176372332, 166979878, 94087693, 94087693, 94087693, 176372332, 94087693, 94087693, 94087693, 176372332, 87833309, 63174770, 111686303, 111890059, 147827509, 179358039],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2160274, 2160274, 2289705, 4218669, 4218669, 4218669, 2160274, 4218669, 4218669, 4218669, 2160274, 4534769, 6385722, 3527397, 3520308, 2608854, 2124190]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 183435247, 183435247, 173356388, 97680649, 97680649, 97680649, 183435247, 97680649, 97680649, 97680649, 129133695, 91187427, 66517743, 113092660, 113092676, 148230824, 179633960],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2074914, 2074914, 2196724, 4061657, 4061657, 4061657, 2074914, 4061657, 4061657, 4061657, 3014949, 4365250, 6053699, 3478467, 3478466, 2602133, 2120855]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 176816296, 176816296, 167399448, 94324108, 94324108, 94324108, 115173298, 94324108, 94324108, 94324108, 176816296, 88054008, 63333794, 111763222, 111969191, 147846695, 179371164],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2154909, 2154909, 2282713, 4206721, 4206721, 4206721, 3406077, 4206721, 4206721, 4206721, 2154909, 4523614, 6369385, 3524721, 3517555, 2608534, 2124031]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 186285621, 186285621, 176050148, 99198496, 99198496, 99198496, 186285621, 99198496, 99198496, 99198496, 146945235, 92604376, 69629789, 113600706, 113600722, 148606278, 179890821],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2040465, 2040465, 2164168, 3997452, 3997452, 3997452, 2040465, 3997452, 3997452, 3997452, 2623556, 4293637, 5771044, 3460791, 3460790, 2595877, 2117751]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 176968769, 176968769, 167543544, 94405301, 94405301, 94405301, 176968769, 94405301, 94405301, 94405301, 115173298, 88129804, 63388408, 111789638, 111996367, 147853284, 179375672],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2153066, 2153066, 2280312, 4202617, 4202617, 4202617, 2153066, 4202617, 4202617, 4202617, 3406077, 4519784, 6363775, 3523802, 3516610, 2608425, 2123977]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 189623722, 189623722, 179503169, 101144161, 101144161, 101144161, 189623722, 101144161, 101144161, 101144161, 189623722, 94420705, 67921283, 113982173, 114251965, 148400154, 179749805],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2000121, 2000121, 2122436, 3915150, 3915150, 3915150, 2000121, 3915150, 3915150, 3915150, 2000121, 4201839, 5926221, 3447519, 3438132, 2599312, 2119455]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 163842271, 163842271, 154839949, 87247238, 87247238, 87247238, 163842271, 87247238, 87247238, 87247238, 163842271, 81447566, 104251505, 109600441, 109600456, 152783229, 182748417],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2341989, 2341989, 2492001, 4564389, 4564389, 4564389, 2341989, 4564389, 4564389, 4564389, 2341989, 4907037, 3786071, 3599969, 3599969, 2526273, 2083214]⟩,
⟨0,271603754576,0,0,0,0,0,[250671239, 170456466, 202924353, 202924353, 170456466, 202924353, 250671239, 202924353, 202924353, 250671239, 202924353, 189399538, 189399538, 189399538, 202924353, 189399538, 189399538, 189399538, 202924353, 176809395, 126951810, 142535012, 143792366, 155521916, 184622048],[1445925, 2231772, 1839373, 1839373, 2231772, 1839373, 1445925, 1839373, 1839373, 1445925, 1839373, 2002831, 2002831, 2002831, 1839373, 2002831, 2002831, 2002831, 1839373, 2154992, 3076078, 2720467, 2692838, 2480637, 2060570]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 180370747, 180370747, 170460267, 96048779, 96048779, 96048779, 180370747, 96048779, 96048779, 96048779, 180370747, 89664034, 85296894, 112546449, 112546464, 150496442, 181183948],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2111950, 2111950, 2231726, 4130686, 4130686, 4130686, 2111950, 4130686, 4130686, 4130686, 2111950, 4442243, 4677951, 3497471, 3497470, 2564380, 2102122]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 170456466, 179000989, 169165770, 95319373, 95319373, 95319373, 170456466, 95319373, 95319373, 95319373, 129133695, 88983114, 83704295, 112302305, 112302321, 150304302, 181052498],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2231772, 2128505, 2253280, 4161540, 4161540, 4161540, 2231772, 4161540, 4161540, 4161540, 3014949, 4476657, 4772732, 3505965, 3505965, 2567582, 2103711]⟩,
⟨58839,126402814896,15723780925,0,0,0,0,[141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 192447324, 192447324, 182171628, 102647751, 102647751, 102647751, 192447324, 102647751, 102647751, 102647751, 170456466, 95824346, 68932669, 114471376, 114755239, 148522173, 179833283],[2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 1965996, 1965996, 2090185, 3851548, 3851548, 3851548, 1965996, 3851548, 3851548, 3851548, 2231772, 4140179, 5834361, 3430498, 3420622, 2597278, 2118446]⟩]
private theorem success : checkAll pk2_29_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_0_0 lg mn ≤ 108580804972731383 := by decide +kernel
theorem cert : Cert pk2_29_16_0_0 ![5000000000000,1490000000000,0,0] 108580804972731383 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_0_0 108580804972731383 ≤ 110918938751839394 := by decide +kernel
end pk2_29_16_0_0_v

namespace pk2_29_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![733255172568,19720108820,8742632945,0],
![0,0,0,0],
![0,0,0,0],
![0,95543664417,0,1004658965],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,281020712],
![0,9892303178,0,0],
![0,432370239720,77583624586,668991932],
![6797304475436,0,0,905381319],
![0,0,0,0],
![38171647123566,735096064256,54830986001,0],
![37615316822010,230489865619,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2060310425420,126403604691,24412618281,470193571]
  | some i => match i.val with
    | 1 => ![379918035611,113882812876,9823265946,451680206]
    | 3 => ![375235374035,114009576172,9794834088,457173444]
    | 4 => ![375235374035,114009576172,9794834088,457173444]
    | 5 => ![1826965646332,121996596998,21647719549,543889568]
    | 7 => ![1962443050780,123679672425,22808244727,505448239]
    | 9 => ![1833410278390,122087294478,21724081702,541307228]
    | 10 => ![2088561803920,124512055795,23298508750,494675191]
    | 12 => ![1835623589380,122118443129,21750306765,540420393]
    | 13 => ![2019322818412,125579039640,23926958612,480865483]
    | 15 => ![3491641414330,119584600853,19438252783,613921548]
    | 16 => ![4411594040420,174149174940,52433445577,451252415]
    | 17 => ![2723486940420,122784770365,22281150503,517030719]
    | 18 => ![2658945127128,122469146819,22045552021,523207688]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 130184903, 130184903, 123330220, 69492530, 69492530, 69492530, 130184903, 69492530, 69492530, 69492530, 130184903, 64873084, 46630904, 103657673, 103657707, 139497828, 172044872],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2991849, 2991849, 3177544, 5783510, 5783510, 5783510, 2991849, 5783510, 5783510, 5783510, 2991849, 6211256, 8719835, 3808828, 3808827, 2787206, 2212575]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 103628210, 103628244, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 103628210, 103628244, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 176372332, 170456466, 166979878, 94087693, 94087693, 94087693, 146945235, 94087693, 94087693, 94087693, 146945235, 87833309, 63174770, 111686303, 111890078, 141493769, 173410364],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2160274, 2231772, 2289705, 4218669, 4218669, 4218669, 2623556, 4218669, 4218669, 4218669, 2623556, 4534769, 6385722, 3527397, 3520308, 2743347, 2196072]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 183435247, 183435247, 173356388, 97680649, 97680649, 97680649, 183435247, 97680649, 97680649, 97680649, 183435247, 91187427, 66517743, 113092660, 113092695, 141897084, 173686285],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2074914, 2074914, 2196724, 4061657, 4061657, 4061657, 2074914, 4061657, 4061657, 4061657, 2074914, 4365250, 6053699, 3478467, 3478466, 2734485, 2192737]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 176816296, 176816296, 167399448, 94324108, 94324108, 94324108, 176816296, 94324108, 94324108, 94324108, 176816296, 88054008, 63333794, 111763222, 111969210, 141512955, 173423489],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2154909, 2154909, 2282713, 4206721, 4206721, 4206721, 2154909, 4206721, 4206721, 4206721, 2154909, 4523614, 6369385, 3524721, 3517554, 2742926, 2195913]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 170456466, 146945235, 176050148, 99198496, 99198496, 99198496, 146945235, 99198496, 99198496, 99198496, 186285621, 92604376, 69629789, 113600706, 113600740, 142272538, 173943146],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2231772, 2623556, 2164168, 3997452, 3997452, 3997452, 2623556, 3997452, 3997452, 3997452, 2040465, 4293637, 5771044, 3460791, 3460790, 2726234, 2189633]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 176968769, 176968769, 167543544, 94405301, 94405301, 94405301, 170456466, 94405301, 94405301, 94405301, 146945235, 88129804, 63388408, 111789638, 111996386, 141519544, 173427997],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2153066, 2153066, 2280312, 4202617, 4202617, 4202617, 2231772, 4202617, 4202617, 4202617, 2623556, 4519784, 6363775, 3523802, 3516609, 2742781, 2195859]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 189623722, 189623722, 179503169, 101144161, 101144161, 101144161, 170456466, 101144161, 101144161, 101144161, 170456466, 94420705, 67921283, 113982173, 114251984, 142066414, 173802130],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2000121, 2000121, 2122436, 3915150, 3915150, 3915150, 2231772, 3915150, 3915150, 3915150, 2231772, 4201839, 5926221, 3447519, 3438131, 2730764, 2191337]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 163842271, 163842271, 154839949, 87247238, 87247238, 87247238, 163842271, 87247238, 87247238, 87247238, 163842271, 81447566, 104251505, 109600441, 109600475, 146449489, 176800742],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2341989, 2341989, 2492001, 4564389, 4564389, 4564389, 2341989, 4564389, 4564389, 4564389, 2341989, 4907037, 3786071, 3599969, 3599968, 2634450, 2155097]⟩,
⟨0,174148384155,0,0,0,0,0,[202924353, 250671239, 170456466, 202924353, 170456466, 202924353, 146945235, 202924353, 250671239, 202924353, 202924353, 189399538, 189399538, 189399538, 170456466, 189399538, 189399538, 170456466, 250671239, 170456466, 126951810, 142535012, 143792385, 149188176, 178674373],[1839373, 1445925, 2231772, 1839373, 2231772, 1839373, 2623556, 1839373, 1445925, 1839373, 1839373, 2002831, 2002831, 2002831, 2231772, 2002831, 2002831, 2231772, 1445925, 2231772, 3076078, 2720467, 2692837, 2586180, 2132452]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 180370747, 180370747, 170460267, 96048779, 96048779, 96048779, 170456466, 96048779, 96048779, 96048779, 180370747, 89664034, 85296894, 112546449, 112546483, 144162702, 175236273],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2111950, 2111950, 2231726, 4130686, 4130686, 4130686, 2231772, 4130686, 4130686, 4130686, 2111950, 4442243, 4677951, 3497471, 3497470, 2684700, 2174004]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 179000989, 179000989, 146945235, 95319373, 95319373, 95319373, 170456466, 95319373, 95319373, 95319373, 170456466, 88983114, 83704295, 112302305, 112302305, 143970562, 175104823],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2128505, 2128505, 2623556, 4161540, 4161540, 4161540, 2231772, 4161540, 4161540, 4161540, 2231772, 4476657, 4772732, 3505965, 3505965, 2688922, 2175593]⟩,
⟨58839,126402814896,15723780925,0,0,0,0,[141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 192447324, 170456466, 182171628, 102647751, 102647751, 102647751, 192447324, 102647751, 102647751, 102647751, 129133695, 95824346, 68932669, 114471376, 114755258, 142188433, 173885608],[2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 1965996, 2231772, 2090185, 3851548, 3851548, 3851548, 1965996, 3851548, 3851548, 3851548, 3014949, 4140179, 5834361, 3430498, 3420621, 2728082, 2190328]⟩]
private theorem success : checkAll pk2_29_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_16_0 lg mn ≤ 106682704458512532 := by decide +kernel
theorem cert : Cert pk2_29_16_16_0 ![5000000000000,1490000000000,0,0] 106682704458512532 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_16_0 106682704458512532 ≤ 109020838237620543 := by decide +kernel
end pk2_29_16_16_0_v

namespace pk2_29_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![733255172568,19314811243,8742632945,0],
![0,0,0,0],
![0,0,0,0],
![0,95948961994,0,1004658965],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9892303178,0,0],
![0,0,0,281020712],
![0,432370239720,77583624586,668991932],
![6797304475436,0,0,905381319],
![0,0,0,0],
![40299213726966,710044090917,60183893502,0],
![38408058643610,239547902064,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1926896431448,123719668398,22831799295,504930691]
  | some i => match i.val with
    | 1 => ![379918035611,113882893145,9823266256,451680206]
    | 3 => ![375235374035,114009576172,9794834461,457173444]
    | 4 => ![375235374035,114009576172,9794834461,457173444]
    | 5 => ![1826965646332,121996596998,21647719549,543889568]
    | 7 => ![1962443050780,123679672425,22808244558,505448239]
    | 9 => ![1833410278390,122087294478,21724081533,541307228]
    | 10 => ![2088561803920,124512055795,23298508948,494675191]
    | 12 => ![1835623589380,122118443129,21750306765,540420393]
    | 13 => ![2019322818412,125579039946,23926958596,480865483]
    | 15 => ![2904233917780,119584600853,19438252783,613921548]
    | 16 => ![3774172963960,234768964497,44854040118,383865567]
    | 17 => ![2226449628828,122784770365,22281150503,517030719]
    | 18 => ![2169438854620,122469146819,22045552021,523207688]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 130184903, 130184903, 123330220, 69492530, 69492530, 69492530, 130184903, 69492530, 69492530, 69492530, 130184903, 64873084, 46630904, 103657673, 103657689, 145831568, 177992547],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2991849, 2991849, 3177544, 5783510, 5783510, 5783510, 2991849, 5783510, 5783510, 5783510, 2991849, 6211256, 8719835, 3808828, 3808828, 2648028, 2140693]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 103628210, 103628226, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 103628210, 103628226, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 176372332, 176372332, 166979878, 94087693, 94087693, 94087693, 176372332, 94087693, 94087693, 94087693, 176372332, 87833309, 63174770, 111686303, 111890059, 147827509, 179358039],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2160274, 2160274, 2289705, 4218669, 4218669, 4218669, 2160274, 4218669, 4218669, 4218669, 2160274, 4534769, 6385722, 3527397, 3520308, 2608854, 2124190]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 170456466, 183435247, 173356388, 97680649, 97680649, 97680649, 170456466, 97680649, 97680649, 97680649, 146945235, 91187427, 66517743, 113092660, 113092676, 148230824, 179633960],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2231772, 2074914, 2196724, 4061657, 4061657, 4061657, 2231772, 4061657, 4061657, 4061657, 2623556, 4365250, 6053699, 3478467, 3478466, 2602133, 2120855]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 170456466, 170456466, 167399448, 94324108, 94324108, 94324108, 170456466, 94324108, 94324108, 94324108, 176816296, 88054008, 63333794, 111763222, 111969191, 147846695, 179371164],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2231772, 2231772, 2282713, 4206721, 4206721, 4206721, 2231772, 4206721, 4206721, 4206721, 2154909, 4523614, 6369385, 3524721, 3517555, 2608534, 2124031]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 186285621, 186285621, 176050148, 99198496, 99198496, 99198496, 186285621, 99198496, 99198496, 99198496, 186285621, 92604376, 69629789, 113600706, 113600722, 148606278, 179890821],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2040465, 2040465, 2164168, 3997452, 3997452, 3997452, 2040465, 3997452, 3997452, 3997452, 2040465, 4293637, 5771044, 3460791, 3460790, 2595877, 2117751]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 176968769, 176968769, 167543544, 94405301, 94405301, 94405301, 176968769, 94405301, 94405301, 94405301, 146945235, 88129804, 63388408, 111789638, 111996367, 147853284, 179375672],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2153066, 2153066, 2280312, 4202617, 4202617, 4202617, 2153066, 4202617, 4202617, 4202617, 2623556, 4519784, 6363775, 3523802, 3516610, 2608425, 2123977]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 189623722, 189623722, 179503169, 101144161, 101144161, 101144161, 189623722, 101144161, 101144161, 101144161, 189623722, 94420705, 67921283, 113982173, 114251965, 148400154, 179749805],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2000121, 2000121, 2122436, 3915150, 3915150, 3915150, 2000121, 3915150, 3915150, 3915150, 2000121, 4201839, 5926221, 3447519, 3438132, 2599312, 2119455]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 163842271, 163842271, 154839949, 87247238, 87247238, 87247238, 146945235, 87247238, 87247238, 87247238, 163842271, 81447566, 89756920, 109600441, 109600456, 151034524, 181552068],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2341989, 2341989, 2492001, 4564389, 4564389, 4564389, 2623556, 4564389, 4564389, 4564389, 2341989, 4907037, 4437549, 3599969, 3599969, 2555413, 2097673]⟩,
⟨0,234768184154,0,0,0,0,0,[202924353, 170456466, 202924353, 250671239, 202924353, 202924353, 250671239, 202924353, 250671239, 202924353, 202924353, 165933887, 165933887, 165933887, 202924353, 165933887, 165933887, 165933887, 170456466, 154903599, 111223118, 134927104, 135938060, 153624322, 183323838],[1839373, 2231772, 1839373, 1445925, 1839373, 1839373, 1445925, 1839373, 1445925, 1839373, 1839373, 2307135, 2307135, 2307135, 1839373, 2307135, 2307135, 2307135, 2231772, 2490940, 3543513, 2887644, 2865429, 2512258, 2076260]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 180370747, 180370747, 170460267, 96048779, 96048779, 96048779, 170456466, 96048779, 96048779, 96048779, 180370747, 89664034, 73032245, 112546449, 112546464, 149016768, 180171652],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2111950, 2111950, 2231726, 4130686, 4130686, 4130686, 2231772, 4130686, 4130686, 4130686, 2111950, 4442243, 5497455, 3497471, 3497470, 2589037, 2114357]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 179000989, 179000989, 169165770, 95319373, 95319373, 95319373, 170456466, 95319373, 95319373, 95319373, 146945235, 88983114, 71625474, 112302305, 112302321, 148847048, 180055540],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2128505, 2128505, 2253280, 4161540, 4161540, 4161540, 2231772, 4161540, 4161540, 4161540, 2623556, 4476657, 5609512, 3505965, 3505965, 2591865, 2115760]⟩,
⟨52591,123718879039,11846492515,0,0,0,0,[132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 183256516, 183256516, 173485810, 97753575, 97753575, 97753575, 183256516, 97753575, 97753575, 97753575, 146945235, 91255505, 65640615, 112879022, 113117085, 148125002, 179561564],[2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2077074, 2077074, 2195160, 4058573, 4058573, 4058573, 2077074, 4058573, 4058573, 4058573, 2623556, 4361809, 6133366, 3485900, 3477617, 2603897, 2121730]⟩]
private theorem success : checkAll pk2_29_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_0_0 lg mn ≤ 106193147762178139 := by decide +kernel
theorem cert : Cert pk2_29_17_0_0 ![5000000000000,1490000000000,0,0] 106193147762178139 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_0_0 106193147762178139 ≤ 108468790834712882 := by decide +kernel
end pk2_29_17_0_0_v

namespace pk2_29_17_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![733255172568,19314811243,8742632945,0],
![0,0,0,0],
![0,0,0,0],
![0,95948961994,0,1004658965],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,281020712],
![0,9892303178,0,0],
![0,160790070147,810640720,668991932],
![6797304475436,271580169574,76772983866,905381319],
![38171647123566,0,0,0],
![0,965585929875,34600981397,0],
![37615316822010,0,20230004605,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1926896431448,123719668398,22831799412,504930691]
  | some i => match i.val with
    | 1 => ![379918035611,113882812875,9823265946,451680206]
    | 3 => ![375235374035,114009576172,9794834088,457173444]
    | 4 => ![375235374035,114009576172,9794834088,457173444]
    | 5 => ![1826965646332,121996596998,21647719549,543889568]
    | 7 => ![1962443050780,123679672425,22808244727,505448239]
    | 9 => ![1833410278390,122087294478,21724081702,541307228]
    | 10 => ![2088561803920,124512055795,23298508750,494675191]
    | 12 => ![1835623589380,122118443129,21750306765,540420393]
    | 13 => ![2019322818412,125579039946,23926958612,480865483]
    | 15 => ![2904233917780,119584600852,19438252783,613921548]
    | 16 => ![3774172963960,234768964497,44854040287,451252415]
    | 17 => ![2226449628828,122784770365,22281150503,517030719]
    | 18 => ![2169438854620,122469146819,22045552152,523207688]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 130184903, 130184903, 123330220, 69492530, 69492530, 69492530, 130184903, 69492530, 69492530, 69492530, 130184903, 64873084, 46630904, 103657673, 103657707, 139497828, 172044872],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2991849, 2991849, 3177544, 5783510, 5783510, 5783510, 2991849, 5783510, 5783510, 5783510, 2991849, 6211256, 8719835, 3808828, 3808827, 2787206, 2212575]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 103628210, 103628244, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 103628210, 103628244, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 176372332, 176372332, 166979878, 94087693, 94087693, 94087693, 170456466, 94087693, 94087693, 94087693, 170456466, 87833309, 63174770, 111686303, 111890078, 141493769, 173410364],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2160274, 2160274, 2289705, 4218669, 4218669, 4218669, 2231772, 4218669, 4218669, 4218669, 2231772, 4534769, 6385722, 3527397, 3520308, 2743347, 2196072]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 183435247, 183435247, 173356388, 97680649, 97680649, 97680649, 183435247, 97680649, 97680649, 97680649, 170456466, 91187427, 66517743, 113092660, 113092695, 141897084, 173686285],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2074914, 2074914, 2196724, 4061657, 4061657, 4061657, 2074914, 4061657, 4061657, 4061657, 2231772, 4365250, 6053699, 3478467, 3478466, 2734485, 2192737]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 176816296, 176816296, 167399448, 94324108, 94324108, 94324108, 176816296, 94324108, 94324108, 94324108, 176816296, 88054008, 63333794, 111763222, 111969210, 141512955, 173423489],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2154909, 2154909, 2282713, 4206721, 4206721, 4206721, 2154909, 4206721, 4206721, 4206721, 2154909, 4523614, 6369385, 3524721, 3517554, 2742926, 2195913]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 186285621, 186285621, 170456466, 99198496, 99198496, 99198496, 129133695, 99198496, 99198496, 99198496, 186285621, 92604376, 69629789, 113600706, 113600740, 142272538, 173943146],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2040465, 2040465, 2231772, 3997452, 3997452, 3997452, 3014949, 3997452, 3997452, 3997452, 2040465, 4293637, 5771044, 3460791, 3460790, 2726234, 2189633]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 176968769, 176968769, 167543544, 94405301, 94405301, 94405301, 170456466, 94405301, 94405301, 94405301, 176968769, 88129804, 63388408, 111789638, 111996386, 141519544, 173427997],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2153066, 2153066, 2280312, 4202617, 4202617, 4202617, 2231772, 4202617, 4202617, 4202617, 2153066, 4519784, 6363775, 3523802, 3516609, 2742781, 2195859]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 189623722, 189623722, 179503169, 101144161, 101144161, 101144161, 189623722, 101144161, 101144161, 101144161, 189623722, 94420705, 67921283, 113982173, 114251984, 142066414, 173802130],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2000121, 2000121, 2122436, 3915150, 3915150, 3915150, 2000121, 3915150, 3915150, 3915150, 2000121, 4201839, 5926221, 3447519, 3438131, 2730764, 2191337]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 163842271, 163842271, 154839949, 87247238, 87247238, 87247238, 163842271, 87247238, 87247238, 87247238, 163842271, 81447566, 89756920, 109600441, 109600475, 144700784, 175604393],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2341989, 2341989, 2492001, 4564389, 4564389, 4564389, 2341989, 4564389, 4564389, 4564389, 2341989, 4907037, 4437549, 3599969, 3599968, 2672876, 2169555]⟩,
⟨0,234768184154,0,0,0,0,0,[202924353, 170456466, 202924353, 146945235, 202924353, 250671239, 202924353, 202924353, 202924353, 202924353, 202924353, 165933887, 165933887, 165933887, 170456466, 165933887, 165933887, 165933887, 250671239, 154903599, 111223118, 134927104, 135938079, 147290582, 177376163],[1839373, 2231772, 1839373, 2623556, 1839373, 1445925, 1839373, 1839373, 1839373, 1839373, 1839373, 2307135, 2307135, 2307135, 2231772, 2307135, 2307135, 2307135, 1445925, 2490940, 3543513, 2887644, 2865428, 2617801, 2148142]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 180370747, 180370747, 170460267, 96048779, 96048779, 96048779, 180370747, 96048779, 96048779, 96048779, 180370747, 89664034, 73032245, 112546449, 112546483, 142683028, 174223977],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2111950, 2111950, 2231726, 4130686, 4130686, 4130686, 2111950, 4130686, 4130686, 4130686, 2111950, 4442243, 5497455, 3497471, 3497470, 2717214, 2186239]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 179000989, 179000989, 169165770, 95319373, 95319373, 95319373, 170456466, 95319373, 95319373, 95319373, 115173298, 88983114, 71625474, 112302305, 112302340, 142513308, 174107865],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2128505, 2128505, 2253280, 4161540, 4161540, 4161540, 2231772, 4161540, 4161540, 4161540, 3406077, 4476657, 5609512, 3505965, 3505964, 2720944, 2187642]⟩,
⟨52591,123718879039,11846492515,0,0,0,0,[132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 183256516, 183256516, 170456466, 97753575, 97753575, 97753575, 183256516, 97753575, 97753575, 97753575, 129133695, 91255505, 65640615, 112879022, 113117104, 141791262, 173613889],[2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2077074, 2077074, 2231772, 4058573, 4058573, 4058573, 2077074, 4058573, 4058573, 4058573, 3014949, 4361809, 6133366, 3485900, 3477617, 2736810, 2193612]⟩]
private theorem success : checkAll pk2_29_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_16_0 lg mn ≤ 104295047264895384 := by decide +kernel
theorem cert : Cert pk2_29_17_16_0 ![5000000000000,1490000000000,0,0] 104295047264895384 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_16_0 104295047264895384 ≤ 106570690337430127 := by decide +kernel
end pk2_29_17_16_0_v

namespace pk2_29_17_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![733255172568,19314811243,8742632945,0],
![0,0,0,0],
![0,0,0,0],
![0,95948961994,0,1004658965],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9892303178,0,281020712],
![0,0,0,0],
![0,160790070147,77583624586,668991932],
![6797304475436,271580169574,0,905381319],
![0,0,0,0],
![40299213726966,710044090917,40713040496,0],
![38408058643610,239547902064,19470853006,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1775204477620,121268085146,21034401955,564632243]
  | some i => match i.val with
    | 1 => ![379918035611,113882893144,9823266256,451680206]
    | 3 => ![375235374035,114009576172,9794834461,457173444]
    | 4 => ![375235374035,114009576172,9794834461,457173444]
    | 5 => ![1826965646332,121996596998,21647719549,543889568]
    | 7 => ![1962443050780,123679672425,22808244558,505448239]
    | 9 => ![1833410278390,122087294478,21724081533,541307228]
    | 10 => ![2088561803920,124512055795,23298508948,494675191]
    | 12 => ![1835623589380,122118443129,21750306765,540420393]
    | 13 => ![2019322818412,125579039946,23926958596,480865483]
    | 15 => ![2669679232420,119584600852,19438252783,613921548]
    | 16 => ![3519647859420,217832003441,41827546323,383865567]
    | 17 => ![2027980230618,122784770365,22281150503,517030719]
    | 18 => ![1973976579850,122469146819,22045552021,523207688]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 130184903, 130184903, 123330220, 69492530, 69492530, 69492530, 130184903, 69492530, 69492530, 69492530, 130184903, 64873084, 46630904, 103657673, 103657689, 145831568, 177992547],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2991849, 2991849, 3177544, 5783510, 5783510, 5783510, 2991849, 5783510, 5783510, 5783510, 2991849, 6211256, 8719835, 3808828, 3808828, 2648028, 2140693]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 103628210, 103628226, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 103628210, 103628226, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 176372332, 176372332, 166979878, 94087693, 94087693, 94087693, 176372332, 94087693, 94087693, 94087693, 176372332, 87833309, 63174770, 111686303, 111890059, 147827509, 179358039],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2160274, 2160274, 2289705, 4218669, 4218669, 4218669, 2160274, 4218669, 4218669, 4218669, 2160274, 4534769, 6385722, 3527397, 3520308, 2608854, 2124190]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 170456466, 170456466, 173356388, 97680649, 97680649, 97680649, 183435247, 97680649, 97680649, 97680649, 170456466, 91187427, 66517743, 113092660, 113092676, 148230824, 179633960],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2231772, 2231772, 2196724, 4061657, 4061657, 4061657, 2074914, 4061657, 4061657, 4061657, 2231772, 4365250, 6053699, 3478467, 3478466, 2602133, 2120855]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 176816296, 176816296, 167399448, 94324108, 94324108, 94324108, 129133695, 94324108, 94324108, 94324108, 176816296, 88054008, 63333794, 111763222, 111969191, 147846695, 179371164],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2154909, 2154909, 2282713, 4206721, 4206721, 4206721, 3014949, 4206721, 4206721, 4206721, 2154909, 4523614, 6369385, 3524721, 3517555, 2608534, 2124031]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 186285621, 186285621, 176050148, 99198496, 99198496, 99198496, 170456466, 99198496, 99198496, 99198496, 170456466, 92604376, 69629789, 113600706, 113600722, 148606278, 179890821],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2040465, 2040465, 2164168, 3997452, 3997452, 3997452, 2231772, 3997452, 3997452, 3997452, 2231772, 4293637, 5771044, 3460791, 3460790, 2595877, 2117751]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 176968769, 170456466, 167543544, 94405301, 94405301, 94405301, 176968769, 94405301, 94405301, 94405301, 146945235, 88129804, 63388408, 111789638, 111996367, 147853284, 179375672],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2153066, 2231772, 2280312, 4202617, 4202617, 4202617, 2153066, 4202617, 4202617, 4202617, 2623556, 4519784, 6363775, 3523802, 3516610, 2608425, 2123977]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 189623722, 189623722, 179503169, 101144161, 101144161, 101144161, 170456466, 101144161, 101144161, 101144161, 189623722, 94420705, 67921283, 113982173, 114251965, 148400154, 179749805],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2000121, 2000121, 2122436, 3915150, 3915150, 3915150, 2231772, 3915150, 3915150, 3915150, 2000121, 4201839, 5926221, 3447519, 3438132, 2599312, 2119455]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 163842271, 163842271, 154839949, 87247238, 87247238, 87247238, 163842271, 87247238, 87247238, 87247238, 163842271, 81447566, 83969161, 109600441, 109600456, 150336257, 181074360],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2341989, 2341989, 2492001, 4564389, 4564389, 4564389, 2341989, 4564389, 4564389, 4564389, 2341989, 4907037, 4756969, 3599969, 3599969, 2567049, 2103447]⟩,
⟨0,217831223098,0,0,0,0,0,[242466769, 202924353, 242466769, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 156563937, 156563937, 156563937, 250671239, 156563937, 156563937, 156563937, 250671239, 146156507, 104942574, 131889229, 132801797, 152866603, 182805457],[1513532, 1839373, 1513532, 1839373, 1839373, 1839373, 1839373, 2231772, 1839373, 1839373, 1839373, 2463273, 2463273, 2463273, 1445925, 2463273, 2463273, 2463273, 1445925, 2640888, 3762027, 2954398, 2934345, 2524884, 2082525]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 180370747, 180370747, 170460267, 96048779, 96048779, 96048779, 180370747, 96048779, 96048779, 96048779, 180370747, 89664034, 68134910, 112546449, 112546464, 148425927, 179767437],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2111950, 2111950, 2231726, 4130686, 4130686, 4130686, 2111950, 4130686, 4130686, 4130686, 2111950, 4442243, 5906818, 3497471, 3497470, 2598882, 2119242]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 179000989, 179000989, 169165770, 95319373, 95319373, 95319373, 179000989, 95319373, 95319373, 95319373, 146945235, 88983114, 66802342, 112302305, 112302321, 148265159, 179657450],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2128505, 2128505, 2253280, 4161540, 4161540, 4161540, 2128505, 4161540, 4161540, 4161540, 2623556, 4476657, 6027850, 3505965, 3505965, 2601561, 2120571]⟩,
⟨45487,121267292951,7307507225,0,0,0,0,[122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 172806532, 172806532, 163610001, 92188877, 92188877, 92188877, 170456466, 92188877, 92188877, 92188877, 103936881, 86060715, 61897537, 111068510, 111254497, 147673417, 179252619],[3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 2203370, 2203370, 2345859, 4314636, 4314636, 4314636, 2231772, 4314636, 4314636, 4314636, 3797018, 4632494, 6516931, 3548892, 3542421, 2611422, 2125464]⟩]
private theorem success : checkAll pk2_29_17_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_1_0 lg mn ≤ 105192041736903360 := by decide +kernel
theorem cert : Cert pk2_29_17_1_0 ![5000000000000,1490000000000,0,0] 105192041736903360 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_1_0 105192041736903360 ≤ 107467684809438103 := by decide +kernel
end pk2_29_17_1_0_v

namespace pk2_29_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![733255172568,19314811243,8742632945,0],
![0,0,0,0],
![0,0,0,0],
![0,95948961994,0,1004658965],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9892303178,0,0],
![0,0,0,281020712],
![0,439749077665,78334099320,668991932],
![7066471756426,0,0,879270625],
![147834000878,0,0,0],
![41868540986259,687837981923,64430979267,0],
![39148176997450,239442976496,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1926896444874,123719668398,22831799295,510923927]
  | some i => match i.val with
    | 1 => ![379918035610,113882774038,9823265946,451680206]
    | 3 => ![375235374035,114009576172,9794834088,457173444]
    | 4 => ![375235374035,114009576172,9794834088,457173444]
    | 5 => ![1826965633568,121996596998,21647719678,550055642]
    | 7 => ![1962443050779,123679672425,22808244369,505448239]
    | 9 => ![1833410278389,122087294478,21724081426,547532167]
    | 10 => ![2088561803919,124512055795,23298508750,494675191]
    | 12 => ![1835623589379,122118443129,21750306898,546665597]
    | 13 => ![2019322792240,125579039946,23926958968,480865483]
    | 15 => ![2904233917779,119584662060,19438252783,613922237]
    | 16 => ![3774172963959,234768964497,44854040043,383865567]
    | 17 => ![2226449628828,122784770365,22281150503,517030719]
    | 18 => ![2169438854619,122469146819,22045552021,523208377]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 130184903, 130184903, 123330220, 69492530, 69492530, 69492530, 130184903, 69492530, 69492530, 69492530, 130184903, 64873084, 46630904, 104435365, 104435365, 151744844, 183545392],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2991849, 2991849, 3177544, 5783510, 5783510, 5783510, 2991849, 5783510, 5783510, 5783510, 2991849, 6211256, 8719835, 3779674, 3779674, 2543577, 2073582]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 104405902, 104405902, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 104405902, 104405902, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 176372332, 176372332, 166979878, 94087693, 94087693, 94087693, 176372332, 94087693, 94087693, 94087693, 176372332, 87833309, 63174770, 112280348, 112667736, 153740785, 184910884],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2160274, 2160274, 2289705, 4218669, 4218669, 4218669, 2160274, 4218669, 4218669, 4218669, 2160274, 4534769, 6385722, 3506729, 3493251, 2510317, 2057079]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 170456466, 183435247, 173356388, 97680649, 97680649, 97680649, 170456466, 97680649, 97680649, 97680649, 146945235, 91187427, 66517743, 113860479, 113870352, 154144100, 185186805],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2231772, 2074914, 2196724, 4061657, 4061657, 4061657, 2231772, 4061657, 4061657, 4061657, 2623556, 4365250, 6053699, 3451753, 3451409, 2503596, 2053745]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 170456466, 170456466, 167399448, 94324108, 94324108, 94324108, 170456466, 94324108, 94324108, 94324108, 176816296, 88054008, 63333794, 112355514, 112746867, 153759971, 184924009],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2231772, 2231772, 2282713, 4206721, 4206721, 4206721, 2231772, 4206721, 4206721, 4206721, 2154909, 4523614, 6369385, 3504114, 3490498, 2509997, 2056921]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 186285621, 186285621, 176050148, 99198496, 99198496, 99198496, 186285621, 99198496, 99198496, 99198496, 186285621, 92604376, 69629789, 114378398, 114378398, 154519554, 185443666],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2040465, 2040465, 2164168, 3997452, 3997452, 3997452, 2040465, 3997452, 3997452, 3997452, 2040465, 4293637, 5771044, 3433733, 3433733, 2497340, 2050640]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 176968769, 176968769, 167543544, 94405301, 94405301, 94405301, 176968769, 94405301, 94405301, 94405301, 146945235, 88129804, 63388408, 112381328, 112774044, 153766560, 184928517],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2153066, 2153066, 2280312, 4202617, 4202617, 4202617, 2153066, 4202617, 4202617, 4202617, 2623556, 4519784, 6363775, 3503216, 3489552, 2509888, 2056866]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 189623722, 189623722, 179503169, 101144161, 101144161, 101144161, 189623722, 101144161, 101144161, 101144161, 189623722, 94420705, 67921283, 114523894, 115029642, 154313430, 185302650],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2000121, 2000121, 2122436, 3915150, 3915150, 3915150, 2000121, 3915150, 3915150, 3915150, 2000121, 4201839, 5926221, 3428671, 3411075, 2500775, 2052345]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 163842271, 163842271, 154839949, 87247238, 87247238, 87247238, 146945235, 87247238, 87247238, 87247238, 163842271, 81447566, 89756920, 110378133, 110378133, 156947800, 187104913],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2341989, 2341989, 2492001, 4564389, 4564389, 4564389, 2623556, 4564389, 4564389, 4564389, 2341989, 4907037, 4437549, 3572912, 3572912, 2456876, 2030563]⟩,
⟨0,234768184154,0,0,0,0,0,[202924353, 170456466, 202924353, 250671239, 202924353, 202924353, 250671239, 202924353, 250671239, 202924353, 202924353, 165933887, 165933887, 165933887, 202924353, 165933887, 165933887, 165933887, 170456466, 154903599, 111223118, 134991483, 136715736, 159537598, 188876683],[1839373, 2231772, 1839373, 1445925, 1839373, 1839373, 1445925, 1839373, 1445925, 1839373, 1839373, 2307135, 2307135, 2307135, 1839373, 2307135, 2307135, 2307135, 2231772, 2490940, 3543513, 2886229, 2848340, 2413721, 2009150]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 180370747, 180370747, 170460267, 96048779, 96048779, 96048779, 170456466, 96048779, 96048779, 96048779, 180370747, 89664034, 73032245, 113324141, 113324141, 154930044, 185724497],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2111950, 2111950, 2231726, 4130686, 4130686, 4130686, 2231772, 4130686, 4130686, 4130686, 2111950, 4442243, 5497455, 3470413, 3470413, 2490500, 2047246]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 179000989, 179000989, 169165770, 95319373, 95319373, 95319373, 170456466, 95319373, 95319373, 95319373, 146945235, 88983114, 71625474, 113079997, 113079997, 154760324, 185608385],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2128505, 2128505, 2253280, 4161540, 4161540, 4161540, 2231772, 4161540, 4161540, 4161540, 2623556, 4476657, 5609512, 3478908, 3478908, 2493328, 2048650]⟩,
⟨52591,123718879039,11846492515,0,0,0,0,[132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 183256516, 183256516, 173485810, 97753575, 97753575, 97753575, 183256516, 97753575, 97753575, 97753575, 146945235, 91255505, 65640615, 113445885, 113894761, 154038278, 185114409],[2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2077074, 2077074, 2195160, 4058573, 4058573, 4058573, 2077074, 4058573, 4058573, 4058573, 2623556, 4361809, 6133366, 3466178, 3450560, 2505360, 2054620]⟩]
private theorem success : checkAll pk2_29_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_0_0 lg mn ≤ 108021278122318980 := by decide +kernel
theorem cert : Cert pk2_29_1_0_0 ![5000000000000,1490000000000,0,0] 108021278122318980 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_0_0 108021278122318980 ≤ 110296921194853723 := by decide +kernel
end pk2_29_1_0_0_v
end
end Band78A1.Early80
