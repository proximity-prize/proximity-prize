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
def pk1_18_2_0_0 : Profile := ⟨HS176, ML346, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_18_2_0_0_seedTab (i : ℕ) : Mass := ML347.getD i (fun _ => 0)
private theorem pk1_18_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 0) i k = pk1_18_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_seedLimit_eq : pk1_18_2_0_0.seedLimit = (101058655986902908308494699511651416476326941 / 90499067477539427155427806067042670 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0.history pk1_18_2_0_0_seedTab pk1_18_2_0_0_seedRun]; decide +kernel
private def pk1_18_2_0_0_pointTab (i : ℕ) : Mass := ML348.getD i (fun _ => 0)
private theorem pk1_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 2) i k = pk1_18_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 2) pk1_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_pointLimit_eq : pk1_18_2_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 2) (fun _ => pk1_18_2_0_0.initialMass) pk1_18_2_0_0_pointTab pk1_18_2_0_0_pointRun]; decide +kernel
theorem pk1_18_2_0_0_valid : pk1_18_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_0_0 W114 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_0_0

section Prof_pk1_18_2_2_0
def pk1_18_2_2_0 : Profile := ⟨HS177, ML349, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_18_2_2_0_seedTab (i : ℕ) : Mass := ML350.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 0) i k = pk1_18_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_seedLimit_eq : pk1_18_2_2_0.seedLimit = (126116339477151651862803877042748175339703 / 121537187136001114090636164493275 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0.history pk1_18_2_2_0_seedTab pk1_18_2_2_0_seedRun]; decide +kernel
private def pk1_18_2_2_0_pointTab (i : ℕ) : Mass := ML351.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 2) i k = pk1_18_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 2) pk1_18_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_pointLimit_eq : pk1_18_2_2_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 2) (fun _ => pk1_18_2_2_0.initialMass) pk1_18_2_2_0_pointTab pk1_18_2_2_0_pointRun]; decide +kernel
theorem pk1_18_2_2_0_valid : pk1_18_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_2_0 W115 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_2_0

section Prof_pk1_22_18_0_0
def pk1_22_18_0_0 : Profile := ⟨HS178, ML352, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_22_18_0_0_seedTab (i : ℕ) : Mass := ML353.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 0) i k = pk1_22_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_seedLimit_eq : pk1_22_18_0_0.seedLimit = (496667333703004621747744077790660093510588081 / 452495337387697135777139030335213350 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0.history pk1_22_18_0_0_seedTab pk1_22_18_0_0_seedRun]; decide +kernel
private def pk1_22_18_0_0_pointTab (i : ℕ) : Mass := ML354.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 2) i k = pk1_22_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 2) pk1_22_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_pointLimit_eq : pk1_22_18_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 2) (fun _ => pk1_22_18_0_0.initialMass) pk1_22_18_0_0_pointTab pk1_22_18_0_0_pointRun]; decide +kernel
theorem pk1_22_18_0_0_valid : pk1_22_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_22_18_0_0 W116 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_18_0_0

section Prof_pk1_22_22_4_0
def pk1_22_22_4_0 : Profile := ⟨HS179, ML355, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_22_22_4_0_seedTab (i : ℕ) : Mass := ML356.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 0) i k = pk1_22_22_4_0_seedTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_seedLimit_eq : pk1_22_22_4_0.seedLimit = (21577546623919966783383547651549292059824485233 / 20167143913005670451313027285927316650 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0.history pk1_22_22_4_0_seedTab pk1_22_22_4_0_seedRun]; decide +kernel
private def pk1_22_22_4_0_pointTab (i : ℕ) : Mass := ML357.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 2) i k = pk1_22_22_4_0_pointTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 2) pk1_22_22_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_pointLimit_eq : pk1_22_22_4_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 2) (fun _ => pk1_22_22_4_0.initialMass) pk1_22_22_4_0_pointTab pk1_22_22_4_0_pointRun]; decide +kernel
theorem pk1_22_22_4_0_valid : pk1_22_22_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_22_22_4_0 W117 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_22_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_22_4_0

section Prof_pk1_26_10_0_0
def pk1_26_10_0_0 : Profile := ⟨HS180, ML358, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_26_10_0_0_seedTab (i : ℕ) : Mass := ML359.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 0) i k = pk1_26_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_seedLimit_eq : pk1_26_10_0_0.seedLimit = (705243950216669396994390275174744356943164189 / 663709723264104211279879523664032430 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0.history pk1_26_10_0_0_seedTab pk1_26_10_0_0_seedRun]; decide +kernel
private def pk1_26_10_0_0_pointTab (i : ℕ) : Mass := ML360.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 2) i k = pk1_26_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 2) pk1_26_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_pointLimit_eq : pk1_26_10_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 2) (fun _ => pk1_26_10_0_0.initialMass) pk1_26_10_0_0_pointTab pk1_26_10_0_0_pointRun]; decide +kernel
theorem pk1_26_10_0_0_valid : pk1_26_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_0_0 W118 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_0_0

section Prof_pk1_26_10_2_0
def pk1_26_10_2_0 : Profile := ⟨HS181, ML361, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_26_10_2_0_seedTab (i : ℕ) : Mass := ML362.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 0) i k = pk1_26_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_seedLimit_eq : pk1_26_10_2_0.seedLimit = (876698683271548280847113857132616720814887 / 891339713089893951289960663892475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0.history pk1_26_10_2_0_seedTab pk1_26_10_2_0_seedRun]; decide +kernel
private def pk1_26_10_2_0_pointTab (i : ℕ) : Mass := ML363.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 2) i k = pk1_26_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 2) pk1_26_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_pointLimit_eq : pk1_26_10_2_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 2) (fun _ => pk1_26_10_2_0.initialMass) pk1_26_10_2_0_pointTab pk1_26_10_2_0_pointRun]; decide +kernel
theorem pk1_26_10_2_0_valid : pk1_26_10_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_2_0 W119 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_2_0

section Prof_pk1_26_10_8_0
def pk1_26_10_8_0 : Profile := ⟨HS182, ML364, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_26_10_8_0_seedTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 0) i k = pk1_26_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_seedLimit_eq : pk1_26_10_8_0.seedLimit = (1593953010491080892648645038932425232211136827 / 1538376006819258083428400898142837290 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0.history pk1_26_10_8_0_seedTab pk1_26_10_8_0_seedRun]; decide +kernel
private def pk1_26_10_8_0_pointTab (i : ℕ) : Mass := ML148.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 2) i k = pk1_26_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 2) pk1_26_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_pointLimit_eq : pk1_26_10_8_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 2) (fun _ => pk1_26_10_8_0.initialMass) pk1_26_10_8_0_pointTab pk1_26_10_8_0_pointRun]; decide +kernel
theorem pk1_26_10_8_0_valid : pk1_26_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_8_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_8_0

section Prof_pk1_26_18_0_0
def pk1_26_18_0_0 : Profile := ⟨HS183, ML365, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_26_18_0_0_seedTab (i : ℕ) : Mass := ML366.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 0) i k = pk1_26_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_seedLimit_eq : pk1_26_18_0_0.seedLimit = (844937981004409409119130416126214495891635032203 / 780565489684441644215863041789550673610 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0.history pk1_26_18_0_0_seedTab pk1_26_18_0_0_seedRun]; decide +kernel
private def pk1_26_18_0_0_pointTab (i : ℕ) : Mass := ML367.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 2) i k = pk1_26_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 2) pk1_26_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_pointLimit_eq : pk1_26_18_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 2) (fun _ => pk1_26_18_0_0.initialMass) pk1_26_18_0_0_pointTab pk1_26_18_0_0_pointRun]; decide +kernel
theorem pk1_26_18_0_0_valid : pk1_26_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_0_0 W120 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_0_0

section Prof_pk1_26_18_16_0
def pk1_26_18_16_0 : Profile := ⟨HS184, ML368, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk1_26_18_16_0_seedTab (i : ℕ) : Mass := ML369.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 0) i k = pk1_26_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_seedLimit_eq : pk1_26_18_16_0.seedLimit = (842129241745542144963854348368976437655271390353 / 780565489684441644215863041789550673610 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0.history pk1_26_18_16_0_seedTab pk1_26_18_16_0_seedRun]; decide +kernel
private def pk1_26_18_16_0_pointTab (i : ℕ) : Mass := ML370.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 2) i k = pk1_26_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 2) pk1_26_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_pointLimit_eq : pk1_26_18_16_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 2) (fun _ => pk1_26_18_16_0.initialMass) pk1_26_18_16_0_pointTab pk1_26_18_16_0_pointRun]; decide +kernel
theorem pk1_26_18_16_0_valid : pk1_26_18_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_16_0 W121 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_16_0

section Prof_pk1_26_18_18_0
def pk1_26_18_18_0 : Profile := ⟨HS185, ML371, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk1_26_18_18_0_seedTab (i : ℕ) : Mass := ML372.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 0) i k = pk1_26_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_seedLimit_eq : pk1_26_18_18_0.seedLimit = (1048132517469491169867172616215616855843257774 / 1048273055578469299114715572199631825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0.history pk1_26_18_18_0_seedTab pk1_26_18_18_0_seedRun]; decide +kernel
private def pk1_26_18_18_0_pointTab (i : ℕ) : Mass := ML373.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 2) i k = pk1_26_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 2) pk1_26_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_pointLimit_eq : pk1_26_18_18_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 2) (fun _ => pk1_26_18_18_0.initialMass) pk1_26_18_18_0_pointTab pk1_26_18_18_0_pointRun]; decide +kernel
theorem pk1_26_18_18_0_valid : pk1_26_18_18_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_18_0 W122 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_18_0

section Prof_pk1_26_18_2_0
def pk1_26_18_2_0 : Profile := ⟨HS186, ML374, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_26_18_2_0_seedTab (i : ℕ) : Mass := ML375.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 0) i k = pk1_26_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_seedLimit_eq : pk1_26_18_2_0.seedLimit = (1051904559308551069359653232956299738045225399 / 1048273055578469299114715572199631825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0.history pk1_26_18_2_0_seedTab pk1_26_18_2_0_seedRun]; decide +kernel
private def pk1_26_18_2_0_pointTab (i : ℕ) : Mass := ML376.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 2) i k = pk1_26_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 2) pk1_26_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_pointLimit_eq : pk1_26_18_2_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 2) (fun _ => pk1_26_18_2_0.initialMass) pk1_26_18_2_0_pointTab pk1_26_18_2_0_pointRun]; decide +kernel
theorem pk1_26_18_2_0_valid : pk1_26_18_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_2_0 W123 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_2_0

section Prof_pk1_26_26_10_0
def pk1_26_26_10_0 : Profile := ⟨HS187, ML377, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_26_26_10_0_seedTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 0) i k = pk1_26_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_seedLimit_eq : pk1_26_26_10_0.seedLimit = (1969830213518594815909125590550376784192261 / 2065986952547655213665651133727425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0.history pk1_26_26_10_0_seedTab pk1_26_26_10_0_seedRun]; decide +kernel
private def pk1_26_26_10_0_pointTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 2) i k = pk1_26_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 2) pk1_26_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_pointLimit_eq : pk1_26_26_10_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 2) (fun _ => pk1_26_26_10_0.initialMass) pk1_26_26_10_0_pointTab pk1_26_26_10_0_pointRun]; decide +kernel
theorem pk1_26_26_10_0_valid : pk1_26_26_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_10_0 W62 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_10_0

section Prof_pk1_26_26_18_0
def pk1_26_26_18_0 : Profile := ⟨HS188, ML378, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk1_26_26_18_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 0) i k = pk1_26_26_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_seedLimit_eq : pk1_26_26_18_0.seedLimit = (869931539025214780046581462851852946188887 / 891339713089893951289960663892475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0.history pk1_26_26_18_0_seedTab pk1_26_26_18_0_seedRun]; decide +kernel
private def pk1_26_26_18_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 2) i k = pk1_26_26_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 2) pk1_26_26_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_pointLimit_eq : pk1_26_26_18_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 2) (fun _ => pk1_26_26_18_0.initialMass) pk1_26_26_18_0_pointTab pk1_26_26_18_0_pointRun]; decide +kernel
theorem pk1_26_26_18_0_valid : pk1_26_26_18_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_18_0 W63 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_18_0

section Prof_pk1_26_26_24_0
def pk1_26_26_24_0 : Profile := ⟨HS189, ML379, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk1_26_26_24_0_seedTab (i : ℕ) : Mass := ML174.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 0) i k = pk1_26_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_seedLimit_eq : pk1_26_26_24_0.seedLimit = (226039071298254912956971709297635780660914061 / 219768000974179726204057271163262470 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0.history pk1_26_26_24_0_seedTab pk1_26_26_24_0_seedRun]; decide +kernel
private def pk1_26_26_24_0_pointTab (i : ℕ) : Mass := ML175.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 2) i k = pk1_26_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 2) pk1_26_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_pointLimit_eq : pk1_26_26_24_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 2) (fun _ => pk1_26_26_24_0.initialMass) pk1_26_26_24_0_pointTab pk1_26_26_24_0_pointRun]; decide +kernel
theorem pk1_26_26_24_0_valid : pk1_26_26_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_24_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_24_0

section Prof_pk1_26_26_2_0
def pk1_26_26_2_0 : Profile := ⟨HS190, ML380, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_26_26_2_0_seedTab (i : ℕ) : Mass := ML186.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 0) i k = pk1_26_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_seedLimit_eq : pk1_26_26_2_0.seedLimit = (873431879070171909190729283879881269931937 / 891339713089893951289960663892475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0.history pk1_26_26_2_0_seedTab pk1_26_26_2_0_seedRun]; decide +kernel
private def pk1_26_26_2_0_pointTab (i : ℕ) : Mass := ML187.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 2) i k = pk1_26_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 2) pk1_26_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_pointLimit_eq : pk1_26_26_2_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 2) (fun _ => pk1_26_26_2_0.initialMass) pk1_26_26_2_0_pointTab pk1_26_26_2_0_pointRun]; decide +kernel
theorem pk1_26_26_2_0_valid : pk1_26_26_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_2_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_2_0

section Prof_pk1_26_26_8_0
def pk1_26_26_8_0 : Profile := ⟨HS191, ML381, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_26_26_8_0_seedTab (i : ℕ) : Mass := ML382.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 0) i k = pk1_26_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_seedLimit_eq : pk1_26_26_8_0.seedLimit = (1588314786221961049423769199694511843554199047 / 1538376006819258083428400898142837290 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0.history pk1_26_26_8_0_seedTab pk1_26_26_8_0_seedRun]; decide +kernel
private def pk1_26_26_8_0_pointTab (i : ℕ) : Mass := ML383.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 2) i k = pk1_26_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 2) pk1_26_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_pointLimit_eq : pk1_26_26_8_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 2) (fun _ => pk1_26_26_8_0.initialMass) pk1_26_26_8_0_pointTab pk1_26_26_8_0_pointRun]; decide +kernel
theorem pk1_26_26_8_0_valid : pk1_26_26_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_8_0 W124 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_8_0

section Prof_pk1_26_2_0_0
def pk1_26_2_0_0 : Profile := ⟨HS192, ML384, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_26_2_0_0_seedTab (i : ℕ) : Mass := ML140.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 0) i k = pk1_26_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_seedLimit_eq : pk1_26_2_0_0.seedLimit = (847798792189755269763609119094952426009904788223 / 780565489684441644215863041789550673610 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0.history pk1_26_2_0_0_seedTab pk1_26_2_0_0_seedRun]; decide +kernel
private def pk1_26_2_0_0_pointTab (i : ℕ) : Mass := ML141.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 2) i k = pk1_26_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 2) pk1_26_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_pointLimit_eq : pk1_26_2_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 2) (fun _ => pk1_26_2_0_0.initialMass) pk1_26_2_0_0_pointTab pk1_26_2_0_0_pointRun]; decide +kernel
theorem pk1_26_2_0_0_valid : pk1_26_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_2_0_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_2_0_0

section Prof_pk1_2_2_0_0
def pk1_2_2_0_0 : Profile := ⟨HS193, ML385, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk1_2_2_0_0_seedTab (i : ℕ) : Mass := ML386.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 0) i k = pk1_2_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_seedLimit_eq : pk1_2_2_0_0.seedLimit = (711489278848662390612373007040699422600208677 / 633493472342775990087994642469298690 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0.history pk1_2_2_0_0_seedTab pk1_2_2_0_0_seedRun]; decide +kernel
private def pk1_2_2_0_0_pointTab (i : ℕ) : Mass := ML387.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 2) i k = pk1_2_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 2) pk1_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_pointLimit_eq : pk1_2_2_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 2) (fun _ => pk1_2_2_0_0.initialMass) pk1_2_2_0_0_pointTab pk1_2_2_0_0_pointRun]; decide +kernel
theorem pk1_2_2_0_0_valid : pk1_2_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_0_0 W125 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_0_0

section Prof_pk1_2_2_2_0
def pk1_2_2_2_0 : Profile := ⟨HS194, ML388, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk1_2_2_2_0_seedTab (i : ℕ) : Mass := ML389.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 0) i k = pk1_2_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_seedLimit_eq : pk1_2_2_2_0.seedLimit = (888291914968407563018839882836779688756346 / 850760309952007798634453151452925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0.history pk1_2_2_2_0_seedTab pk1_2_2_2_0_seedRun]; decide +kernel
private def pk1_2_2_2_0_pointTab (i : ℕ) : Mass := ML390.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 2) i k = pk1_2_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 2) pk1_2_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_pointLimit_eq : pk1_2_2_2_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 2) (fun _ => pk1_2_2_2_0.initialMass) pk1_2_2_2_0_pointTab pk1_2_2_2_0_pointRun]; decide +kernel
theorem pk1_2_2_2_0_valid : pk1_2_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_2_0 W126 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_2_0

section Prof_pk1_30_10_0_0
def pk1_30_10_0_0 : Profile := ⟨HS195, ML391, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_30_10_0_0_seedTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 0) i k = pk1_30_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_seedLimit_eq : pk1_30_10_0_0.seedLimit = (3482333257058204969525017235188856291731554449 / 3318548616320521056399397618320162150 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0.history pk1_30_10_0_0_seedTab pk1_30_10_0_0_seedRun]; decide +kernel
private def pk1_30_10_0_0_pointTab (i : ℕ) : Mass := ML215.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 2) i k = pk1_30_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 2) pk1_30_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_pointLimit_eq : pk1_30_10_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 2) (fun _ => pk1_30_10_0_0.initialMass) pk1_30_10_0_0_pointTab pk1_30_10_0_0_pointRun]; decide +kernel
theorem pk1_30_10_0_0_valid : pk1_30_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_0_0 W72 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_0_0

section Prof_pk1_30_10_10_0
def pk1_30_10_10_0 : Profile := ⟨HS196, ML392, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_30_10_10_0_seedTab (i : ℕ) : Mass := ML393.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 0) i k = pk1_30_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_seedLimit_eq : pk1_30_10_10_0.seedLimit = (703210757366791906048962581811469845148895459 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0.history pk1_30_10_10_0_seedTab pk1_30_10_10_0_seedRun]; decide +kernel
private def pk1_30_10_10_0_pointTab (i : ℕ) : Mass := ML394.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 2) i k = pk1_30_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 2) pk1_30_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_pointLimit_eq : pk1_30_10_10_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 2) (fun _ => pk1_30_10_10_0.initialMass) pk1_30_10_10_0_pointTab pk1_30_10_10_0_pointRun]; decide +kernel
theorem pk1_30_10_10_0_valid : pk1_30_10_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_10_0 W127 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_10_0

section Prof_pk1_30_10_2_0
def pk1_30_10_2_0 : Profile := ⟨HS197, ML395, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_30_10_2_0_seedTab (i : ℕ) : Mass := ML396.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 0) i k = pk1_30_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_seedLimit_eq : pk1_30_10_2_0.seedLimit = (864911067806006687519601839424646230925223 / 891339713089893951289960663892475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0.history pk1_30_10_2_0_seedTab pk1_30_10_2_0_seedRun]; decide +kernel
private def pk1_30_10_2_0_pointTab (i : ℕ) : Mass := ML397.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 2) i k = pk1_30_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 2) pk1_30_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_pointLimit_eq : pk1_30_10_2_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 2) (fun _ => pk1_30_10_2_0.initialMass) pk1_30_10_2_0_pointTab pk1_30_10_2_0_pointRun]; decide +kernel
theorem pk1_30_10_2_0_valid : pk1_30_10_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_2_0 W128 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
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
def pk1_30_10_8_0 : Profile := ⟨HS198, ML398, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_30_10_8_0_seedTab (i : ℕ) : Mass := ML217.getD i (fun _ => 0)
private theorem pk1_30_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 0) i k = pk1_30_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_seedLimit_eq : pk1_30_10_8_0.seedLimit = (2837503317218915049471641511028254371153310254567 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0.history pk1_30_10_8_0_seedTab pk1_30_10_8_0_seedRun]; decide +kernel
private def pk1_30_10_8_0_pointTab (i : ℕ) : Mass := ML218.getD i (fun _ => 0)
private theorem pk1_30_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 2) i k = pk1_30_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 2) pk1_30_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_pointLimit_eq : pk1_30_10_8_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 2) (fun _ => pk1_30_10_8_0.initialMass) pk1_30_10_8_0_pointTab pk1_30_10_8_0_pointRun]; decide +kernel
theorem pk1_30_10_8_0_valid : pk1_30_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_8_0 W73 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_8_0

section Prof_pk1_30_12_12_0
def pk1_30_12_12_0 : Profile := ⟨HS199, ML399, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_30_12_12_0_seedTab (i : ℕ) : Mass := ML400.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 0) i k = pk1_30_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_seedLimit_eq : pk1_30_12_12_0.seedLimit = (4174271591375951421885913101805395028825438947239 / 3899393687123582724908967651408089330175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0.history pk1_30_12_12_0_seedTab pk1_30_12_12_0_seedRun]; decide +kernel
private def pk1_30_12_12_0_pointTab (i : ℕ) : Mass := ML401.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 2) i k = pk1_30_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 2) pk1_30_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_pointLimit_eq : pk1_30_12_12_0.pointLimit = 642345658867 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 2) (fun _ => pk1_30_12_12_0.initialMass) pk1_30_12_12_0_pointTab pk1_30_12_12_0_pointRun]; decide +kernel
theorem pk1_30_12_12_0_valid : pk1_30_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_12_12_0 W129 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_12_12_0

section Prof_pk1_30_14_12_0
def pk1_30_14_12_0 : Profile := ⟨HS200, ML402, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_30_14_12_0_seedTab (i : ℕ) : Mass := ML403.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 0) i k = pk1_30_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_seedLimit_eq : pk1_30_14_12_0.seedLimit = (2777012872573875281032689107813732157733525743719 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0.history pk1_30_14_12_0_seedTab pk1_30_14_12_0_seedRun]; decide +kernel
private def pk1_30_14_12_0_pointTab (i : ℕ) : Mass := ML404.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 2) i k = pk1_30_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 2) pk1_30_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_pointLimit_eq : pk1_30_14_12_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 2) (fun _ => pk1_30_14_12_0.initialMass) pk1_30_14_12_0_pointTab pk1_30_14_12_0_pointRun]; decide +kernel
theorem pk1_30_14_12_0_valid : pk1_30_14_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_12_0 W130 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_12_0

section Prof_pk1_30_14_4_0
def pk1_30_14_4_0 : Profile := ⟨HS201, ML405, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_30_14_4_0_seedTab (i : ℕ) : Mass := ML406.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 0) i k = pk1_30_14_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_seedLimit_eq : pk1_30_14_4_0.seedLimit = (3410040421888523288497822872801791637611390993 / 3318548616320521056399397618320162150 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0.history pk1_30_14_4_0_seedTab pk1_30_14_4_0_seedRun]; decide +kernel
private def pk1_30_14_4_0_pointTab (i : ℕ) : Mass := ML407.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 2) i k = pk1_30_14_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 2) pk1_30_14_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_pointLimit_eq : pk1_30_14_4_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 2) (fun _ => pk1_30_14_4_0.initialMass) pk1_30_14_4_0_pointTab pk1_30_14_4_0_pointRun]; decide +kernel
theorem pk1_30_14_4_0_valid : pk1_30_14_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_4_0 W131 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_4_0

section Prof_pk1_30_14_8_0
def pk1_30_14_8_0 : Profile := ⟨HS202, ML408, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_30_14_8_0_seedTab (i : ℕ) : Mass := ML409.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 0) i k = pk1_30_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_seedLimit_eq : pk1_30_14_8_0.seedLimit = (2809656778714331132998482816397776769661938653863 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0.history pk1_30_14_8_0_seedTab pk1_30_14_8_0_seedRun]; decide +kernel
private def pk1_30_14_8_0_pointTab (i : ℕ) : Mass := ML410.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 2) i k = pk1_30_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 2) pk1_30_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_pointLimit_eq : pk1_30_14_8_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 2) (fun _ => pk1_30_14_8_0.initialMass) pk1_30_14_8_0_pointTab pk1_30_14_8_0_pointRun]; decide +kernel
theorem pk1_30_14_8_0_valid : pk1_30_14_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_8_0 W132 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_8_0

section Prof_pk1_30_18_0_0
def pk1_30_18_0_0 : Profile := ⟨HS203, ML411, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_30_18_0_0_seedTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 0) i k = pk1_30_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_seedLimit_eq : pk1_30_18_0_0.seedLimit = (4173076554337960417506150636966368355071329220023 / 3902827448422208221079315208947753368050 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0.history pk1_30_18_0_0_seedTab pk1_30_18_0_0_seedRun]; decide +kernel
private def pk1_30_18_0_0_pointTab (i : ℕ) : Mass := ML238.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 2) i k = pk1_30_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 2) pk1_30_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_pointLimit_eq : pk1_30_18_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 2) (fun _ => pk1_30_18_0_0.initialMass) pk1_30_18_0_0_pointTab pk1_30_18_0_0_pointRun]; decide +kernel
theorem pk1_30_18_0_0_valid : pk1_30_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_0_0 W80 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_0_0

section Prof_pk1_30_18_16_0
def pk1_30_18_16_0 : Profile := ⟨HS204, ML412, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk1_30_18_16_0_seedTab (i : ℕ) : Mass := ML240.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 0) i k = pk1_30_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_seedLimit_eq : pk1_30_18_16_0.seedLimit = (4159032858043624096729770298180178063889511010773 / 3902827448422208221079315208947753368050 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0.history pk1_30_18_16_0_seedTab pk1_30_18_16_0_seedRun]; decide +kernel
private def pk1_30_18_16_0_pointTab (i : ℕ) : Mass := ML241.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 2) i k = pk1_30_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 2) pk1_30_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_pointLimit_eq : pk1_30_18_16_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 2) (fun _ => pk1_30_18_16_0.initialMass) pk1_30_18_16_0_pointTab pk1_30_18_16_0_pointRun]; decide +kernel
theorem pk1_30_18_16_0_valid : pk1_30_18_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_16_0 W81 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_16_0

section Prof_pk1_30_18_2_0
def pk1_30_18_2_0 : Profile := ⟨HS205, ML413, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_30_18_2_0_seedTab (i : ℕ) : Mass := ML243.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 0) i k = pk1_30_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_seedLimit_eq : pk1_30_18_2_0.seedLimit = (1038041562405594601004408949965986988021174071 / 1048273055578469299114715572199631825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0.history pk1_30_18_2_0_seedTab pk1_30_18_2_0_seedRun]; decide +kernel
private def pk1_30_18_2_0_pointTab (i : ℕ) : Mass := ML244.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 2) i k = pk1_30_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 2) pk1_30_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_pointLimit_eq : pk1_30_18_2_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 2) (fun _ => pk1_30_18_2_0.initialMass) pk1_30_18_2_0_pointTab pk1_30_18_2_0_pointRun]; decide +kernel
theorem pk1_30_18_2_0_valid : pk1_30_18_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_2_0 W82 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_2_0

section Prof_pk1_30_22_16_0
def pk1_30_22_16_0 : Profile := ⟨HS206, ML414, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk1_30_22_16_0_seedTab (i : ℕ) : Mass := ML415.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 0) i k = pk1_30_22_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_seedLimit_eq : pk1_30_22_16_0.seedLimit = (4119893755416795935167838383952252192843191374997 / 3902827448422208221079315208947753368050 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0.history pk1_30_22_16_0_seedTab pk1_30_22_16_0_seedRun]; decide +kernel
private def pk1_30_22_16_0_pointTab (i : ℕ) : Mass := ML416.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 2) i k = pk1_30_22_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 2) pk1_30_22_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_pointLimit_eq : pk1_30_22_16_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 2) (fun _ => pk1_30_22_16_0.initialMass) pk1_30_22_16_0_pointTab pk1_30_22_16_0_pointRun]; decide +kernel
theorem pk1_30_22_16_0_valid : pk1_30_22_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_22_16_0 W133 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_22_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_22_16_0

section Prof_pk1_30_24_0_0
def pk1_30_24_0_0 : Profile := ⟨HS207, ML417, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_30_24_0_0_seedTab (i : ℕ) : Mass := ML251.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 0) i k = pk1_30_24_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_seedLimit_eq : pk1_30_24_0_0.seedLimit = (5194965097980492758631909713198803163493364277 / 4660210827331688182350298811346265725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0.history pk1_30_24_0_0_seedTab pk1_30_24_0_0_seedRun]; decide +kernel
private def pk1_30_24_0_0_pointTab (i : ℕ) : Mass := ML252.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 2) i k = pk1_30_24_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 2) pk1_30_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_pointLimit_eq : pk1_30_24_0_0.pointLimit = 642345658867 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 2) (fun _ => pk1_30_24_0_0.initialMass) pk1_30_24_0_0_pointTab pk1_30_24_0_0_pointRun]; decide +kernel
theorem pk1_30_24_0_0_valid : pk1_30_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_24_0_0 W134 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_24_0_0

section Prof_pk1_30_26_0_0
def pk1_30_26_0_0 : Profile := ⟨HS208, ML418, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_30_26_0_0_seedTab (i : ℕ) : Mass := ML419.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 0) i k = pk1_30_26_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_seedLimit_eq : pk1_30_26_0_0.seedLimit = (3470170611993635435679866655550387070704458149 / 3318548616320521056399397618320162150 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0.history pk1_30_26_0_0_seedTab pk1_30_26_0_0_seedRun]; decide +kernel
private def pk1_30_26_0_0_pointTab (i : ℕ) : Mass := ML420.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 2) i k = pk1_30_26_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 2) pk1_30_26_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_pointLimit_eq : pk1_30_26_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 2) (fun _ => pk1_30_26_0_0.initialMass) pk1_30_26_0_0_pointTab pk1_30_26_0_0_pointRun]; decide +kernel
theorem pk1_30_26_0_0_valid : pk1_30_26_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_0_0 W135 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_0_0

section Prof_pk1_30_26_10_0
def pk1_30_26_10_0 : Profile := ⟨HS209, ML421, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_30_26_10_0_seedTab (i : ℕ) : Mass := ML422.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 0) i k = pk1_30_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_seedLimit_eq : pk1_30_26_10_0.seedLimit = (700477285394836170201104896660329652278560609 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0.history pk1_30_26_10_0_seedTab pk1_30_26_10_0_seedRun]; decide +kernel
private def pk1_30_26_10_0_pointTab (i : ℕ) : Mass := ML423.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 2) i k = pk1_30_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 2) pk1_30_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_pointLimit_eq : pk1_30_26_10_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 2) (fun _ => pk1_30_26_10_0.initialMass) pk1_30_26_10_0_pointTab pk1_30_26_10_0_pointRun]; decide +kernel
theorem pk1_30_26_10_0_valid : pk1_30_26_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_10_0 W136 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_10_0

section Prof_pk1_30_26_16_0
def pk1_30_26_16_0 : Profile := ⟨HS210, ML424, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk1_30_26_16_0_seedTab (i : ℕ) : Mass := ML425.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 0) i k = pk1_30_26_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_seedLimit_eq : pk1_30_26_16_0.seedLimit = (3457138489176425918643709676093478266340990449 / 3318548616320521056399397618320162150 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0.history pk1_30_26_16_0_seedTab pk1_30_26_16_0_seedRun]; decide +kernel
private def pk1_30_26_16_0_pointTab (i : ℕ) : Mass := ML426.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 2) i k = pk1_30_26_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 2) pk1_30_26_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_pointLimit_eq : pk1_30_26_16_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 2) (fun _ => pk1_30_26_16_0.initialMass) pk1_30_26_16_0_pointTab pk1_30_26_16_0_pointRun]; decide +kernel
theorem pk1_30_26_16_0_valid : pk1_30_26_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_16_0 W137 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_16_0

section Prof_pk1_30_26_24_0
def pk1_30_26_24_0 : Profile := ⟨HS211, ML427, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk1_30_26_24_0_seedTab (i : ℕ) : Mass := ML258.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 0) i k = pk1_30_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_seedLimit_eq : pk1_30_26_24_0.seedLimit = (2816421799135964863452174762730854915662857442567 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0.history pk1_30_26_24_0_seedTab pk1_30_26_24_0_seedRun]; decide +kernel
private def pk1_30_26_24_0_pointTab (i : ℕ) : Mass := ML259.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 2) i k = pk1_30_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 2) pk1_30_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_pointLimit_eq : pk1_30_26_24_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 2) (fun _ => pk1_30_26_24_0.initialMass) pk1_30_26_24_0_pointTab pk1_30_26_24_0_pointRun]; decide +kernel
theorem pk1_30_26_24_0_valid : pk1_30_26_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_24_0 W87 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_24_0

section Prof_pk1_30_26_26_0
def pk1_30_26_26_0 : Profile := ⟨HS212, ML428, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk1_30_26_26_0_seedTab (i : ℕ) : Mass := ML429.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 0) i k = pk1_30_26_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_seedLimit_eq : pk1_30_26_26_0.seedLimit = (697548404196148668879164191903009094080937459 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0.history pk1_30_26_26_0_seedTab pk1_30_26_26_0_seedRun]; decide +kernel
private def pk1_30_26_26_0_pointTab (i : ℕ) : Mass := ML430.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 2) i k = pk1_30_26_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 2) pk1_30_26_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_pointLimit_eq : pk1_30_26_26_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 2) (fun _ => pk1_30_26_26_0.initialMass) pk1_30_26_26_0_pointTab pk1_30_26_26_0_pointRun]; decide +kernel
theorem pk1_30_26_26_0_valid : pk1_30_26_26_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_26_0 W138 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_26_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_26_0

section Prof_pk1_30_26_2_0
def pk1_30_26_2_0 : Profile := ⟨HS213, ML431, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_30_26_2_0_seedTab (i : ℕ) : Mass := ML261.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 0) i k = pk1_30_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_seedLimit_eq : pk1_30_26_2_0.seedLimit = (861644263604630315863217266171910780042273 / 891339713089893951289960663892475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0.history pk1_30_26_2_0_seedTab pk1_30_26_2_0_seedRun]; decide +kernel
private def pk1_30_26_2_0_pointTab (i : ℕ) : Mass := ML262.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 2) i k = pk1_30_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 2) pk1_30_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_pointLimit_eq : pk1_30_26_2_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 2) (fun _ => pk1_30_26_2_0.initialMass) pk1_30_26_2_0_pointTab pk1_30_26_2_0_pointRun]; decide +kernel
theorem pk1_30_26_2_0_valid : pk1_30_26_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_2_0 W88 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_2_0

section Prof_pk1_30_26_8_0
def pk1_30_26_8_0 : Profile := ⟨HS214, ML432, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_30_26_8_0_seedTab (i : ℕ) : Mass := ML264.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 0) i k = pk1_30_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_seedLimit_eq : pk1_30_26_8_0.seedLimit = (2827326322413153732450740621203820704627537561667 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0.history pk1_30_26_8_0_seedTab pk1_30_26_8_0_seedRun]; decide +kernel
private def pk1_30_26_8_0_pointTab (i : ℕ) : Mass := ML265.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 2) i k = pk1_30_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 2) pk1_30_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_pointLimit_eq : pk1_30_26_8_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 2) (fun _ => pk1_30_26_8_0.initialMass) pk1_30_26_8_0_pointTab pk1_30_26_8_0_pointRun]; decide +kernel
theorem pk1_30_26_8_0_valid : pk1_30_26_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_8_0 W89 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_8_0

section Prof_pk1_30_2_0_0
def pk1_30_2_0_0 : Profile := ⟨HS215, ML433, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_30_2_0_0_seedTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 0) i k = pk1_30_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_seedLimit_eq : pk1_30_2_0_0.seedLimit = (4187380610264689720728544151810058005662678000123 / 3902827448422208221079315208947753368050 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0.history pk1_30_2_0_0_seedTab pk1_30_2_0_0_seedRun]; decide +kernel
private def pk1_30_2_0_0_pointTab (i : ℕ) : Mass := ML292.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 2) i k = pk1_30_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 2) pk1_30_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_pointLimit_eq : pk1_30_2_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 2) (fun _ => pk1_30_2_0_0.initialMass) pk1_30_2_0_0_pointTab pk1_30_2_0_0_pointRun]; decide +kernel
theorem pk1_30_2_0_0_valid : pk1_30_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_0_0 W98 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_0_0

section Prof_pk1_30_2_2_0
def pk1_30_2_2_0 : Profile := ⟨HS216, ML434, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk1_30_2_2_0_seedTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 0) i k = pk1_30_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_seedLimit_eq : pk1_30_2_2_0.seedLimit = (1041883535080953249759278031506364207326883721 / 1048273055578469299114715572199631825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0.history pk1_30_2_2_0_seedTab pk1_30_2_2_0_seedRun]; decide +kernel
private def pk1_30_2_2_0_pointTab (i : ℕ) : Mass := ML295.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 2) i k = pk1_30_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 2) pk1_30_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_pointLimit_eq : pk1_30_2_2_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 2) (fun _ => pk1_30_2_2_0.initialMass) pk1_30_2_2_0_pointTab pk1_30_2_2_0_pointRun]; decide +kernel
theorem pk1_30_2_2_0_valid : pk1_30_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_2_0 W99 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_2_0

section Prof_pk1_30_30_0_0
def pk1_30_30_0_0 : Profile := ⟨HS217, ML435, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_30_30_0_0_seedTab (i : ℕ) : Mass := ML267.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 0) i k = pk1_30_30_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_seedLimit_eq : pk1_30_30_0_0.seedLimit = (3436890889386683919215653533427718879171852261 / 3318548616320521056399397618320162150 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0.history pk1_30_30_0_0_seedTab pk1_30_30_0_0_seedRun]; decide +kernel
private def pk1_30_30_0_0_pointTab (i : ℕ) : Mass := ML268.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 2) i k = pk1_30_30_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 2) pk1_30_30_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_pointLimit_eq : pk1_30_30_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 2) (fun _ => pk1_30_30_0_0.initialMass) pk1_30_30_0_0_pointTab pk1_30_30_0_0_pointRun]; decide +kernel
theorem pk1_30_30_0_0_valid : pk1_30_30_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_0_0 W90 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_0_0

section Prof_pk1_30_30_10_0
def pk1_30_30_10_0 : Profile := ⟨HS218, ML436, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_30_30_10_0_seedTab (i : ℕ) : Mass := ML270.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 0) i k = pk1_30_30_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_seedLimit_eq : pk1_30_30_10_0.seedLimit = (692997893494667843700246645008641607830305473 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0.history pk1_30_30_10_0_seedTab pk1_30_30_10_0_seedRun]; decide +kernel
private def pk1_30_30_10_0_pointTab (i : ℕ) : Mass := ML271.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 2) i k = pk1_30_30_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 2) pk1_30_30_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_pointLimit_eq : pk1_30_30_10_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 2) (fun _ => pk1_30_30_10_0.initialMass) pk1_30_30_10_0_pointTab pk1_30_30_10_0_pointRun]; decide +kernel
theorem pk1_30_30_10_0_valid : pk1_30_30_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_10_0 W91 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_10_0

section Prof_pk1_30_30_12_0
def pk1_30_30_12_0 : Profile := ⟨HS219, ML437, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_30_30_12_0_seedTab (i : ℕ) : Mass := ML438.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 0) i k = pk1_30_30_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_seedLimit_eq : pk1_30_30_12_0.seedLimit = (2766835877768113964011788217989298491207753050819 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0.history pk1_30_30_12_0_seedTab pk1_30_30_12_0_seedRun]; decide +kernel
private def pk1_30_30_12_0_pointTab (i : ℕ) : Mass := ML439.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 2) i k = pk1_30_30_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 2) pk1_30_30_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_pointLimit_eq : pk1_30_30_12_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 2) (fun _ => pk1_30_30_12_0.initialMass) pk1_30_30_12_0_pointTab pk1_30_30_12_0_pointRun]; decide +kernel
theorem pk1_30_30_12_0_valid : pk1_30_30_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_12_0 W139 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![295314272473,0,0,506912459],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![412954609228,56919064402,0,235073249],
![0,0,0,0],
![1625936938569,0,13101293340,0],
![0,0,0,0],
![0,0,0,0],
![0,101514363238,0,570352150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10234455482,0,210997162],
![0,0,0,0],
![0,52777102707,83741717070,75996690],
![7057132663468,370280810048,0,1550640604],
![510116925040,0,0,0],
![40691237521163,683271238298,55257744272,0],
![39148176997450,239749652718,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562161942082,110919946281,28942583665,396755331]
  | some i => match i.val with
    | 1 => ![379917954009,99323822011,13082006767,451680044]
    | 3 => ![375235371303,99323927545,13082006767,457173445]
    | 4 => ![375235371303,99323927545,13082006767,457173445]
    | 5 => ![1059475160082,96882486655,16262973280,610987219]
    | 7 => ![1229270874452,97554293877,16962410560,573715657]
    | 9 => ![1068397121082,96833879427,16399923443,602836843]
    | 10 => ![1390513743082,97964655267,17282713936,562572246]
    | 12 => ![1083368586952,109493638151,16629736764,590529099]
    | 13 => ![1184513803764,99161384005,20981328051,531950188]
    | 15 => ![4407072742522,98157878657,17429414418,557467396]
    | 16 => ![5440303014262,172501502155,62282510558,350388918]
    | 17 => ![3579021673342,96932550055,16477160542,598240401]
    | 18 => ![2628621567477,96672448667,16246908007,611943563]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99323015490,13080998725,127574842,3058623,88188923,4516796,[66018004, 66018004, 66018004, 66018004, 66018004, 66018004, 60846944, 60846944, 166772546, 166772546, 143864187, 81062744, 81062744, 81062744, 151762675, 81062744, 81062744, 81062744, 151762675, 75674180, 66972404, 113911845, 113911845, 151744844, 183535855],[6099089, 6099089, 6099089, 6099089, 6099089, 6099089, 6636388, 6636388, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2543280, 4929939, 4929939, 4929939, 2543280, 5296533, 6012404, 3449966, 3449966, 2543577, 2073698]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 166772546, 166772546, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113911845, 113911845, 151730904, 183535855],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 166772546, 166772546, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113911845, 113911845, 151730904, 183535855],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82332233, 82332233, 187033478, 187033478, 161342024, 90910937, 90910937, 90910937, 170456466, 90910937, 90910937, 90910937, 170722375, 84867725, 76453797, 117121116, 117121116, 152888730, 184327964],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4854387, 4854387, 2031426, 2031426, 2383652, 4379224, 4379224, 4379224, 2231772, 4379224, 4379224, 4379224, 2228558, 4703492, 5242569, 3351505, 3351505, 2524515, 2064124]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91826519, 91826519, 191488493, 191488493, 165185087, 93076378, 93076378, 93076378, 174788871, 93076378, 93076378, 93076378, 174788871, 86889220, 80643596, 117777229, 117777229, 153394210, 184673780],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4332950, 4332950, 1977584, 1977584, 2319613, 4269782, 4269782, 4269782, 2179412, 4269782, 4269782, 4269782, 2179412, 4583187, 4954884, 3333123, 3333123, 2516092, 2059945]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82831105, 82831105, 187905772, 187905772, 162094498, 91334932, 91334932, 91334932, 171518596, 91334932, 91334932, 91334932, 170456466, 85263534, 76673947, 117073393, 117073393, 152915290, 184346135],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4824698, 4824698, 2020884, 2020884, 2371113, 4357795, 4357795, 4357795, 2218935, 4357795, 4357795, 4357795, 2231772, 4679936, 5227331, 3352842, 3352842, 2524073, 2063905]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 193528642, 193528642, 166944995, 94068029, 94068029, 94068029, 146945235, 94068029, 94068029, 94068029, 176651100, 87814952, 84622342, 118178021, 118178021, 153874228, 185002177],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 1952927, 1952927, 2290286, 4219663, 4219663, 4219663, 2623556, 4219663, 4219663, 4219663, 2156905, 4535696, 4718096, 3321894, 3321894, 2508093, 2055976]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83668252, 83668252, 189369552, 189369552, 163357209, 92046428, 92046428, 92046428, 170456466, 92046428, 92046428, 92046428, 172854721, 85927735, 77043378, 117588249, 117588249, 152959861, 184376626],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4774877, 4774877, 2003193, 2003193, 2350072, 4321836, 4321836, 4321836, 2231772, 4321836, 4321836, 4321836, 2202787, 4640408, 5201760, 3338417, 3338417, 2523330, 2063536]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89323887, 89323887, 217086694, 217086694, 180239618, 96439843, 96439843, 96439843, 180239618, 96439843, 96439843, 96439843, 180239618, 96439843, 79539192, 119346845, 119346845, 153260969, 184582625],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4459434, 4459434, 1722671, 1722671, 2113535, 4114144, 4114144, 4114144, 2113535, 4114144, 4114144, 4114144, 2113535, 4114144, 5029003, 3289147, 3289147, 2518313, 2061047]⟩,
⟨42118,98157085087,8008960103,0,0,0,0,[111015311, 111015311, 111015311, 111015311, 111015311, 111015311, 101333698, 101333698, 194463039, 194463039, 167751041, 94522210, 94522210, 94522210, 177504008, 94522210, 94522210, 94522210, 177504008, 88238941, 159057500, 118366806, 118366806, 162854488, 188366308],[3550743, 3550743, 3550743, 3550743, 3550743, 3550743, 3907133, 3907133, 1941634, 1941634, 2276854, 4196709, 4196709, 4196709, 2146597, 4196709, 4196709, 4196709, 2146597, 4514268, 2421721, 3316604, 3316604, 2358449, 2015318]⟩,
⟨0,172500699946,0,0,0,0,0,[170456466, 250671239, 202924353, 202924353, 202924353, 250671239, 202924353, 170456466, 146945235, 202924353, 327800809, 223767185, 223767185, 223767185, 170456466, 223767185, 223767185, 223767185, 170456466, 217872168, 184552988, 164896823, 164896823, 165930402, 193250220],[2231772, 1445925, 1839373, 1839373, 1839373, 1445925, 1839373, 2231772, 2623556, 1839373, 1050459, 1667622, 1667622, 1667622, 2231772, 1667622, 1667622, 1667622, 2231772, 1716199, 2061405, 2324416, 2324416, 2307193, 1956292]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 188397729, 188397729, 162518878, 91574056, 91574056, 91574056, 170456466, 91574056, 91574056, 91574056, 171967650, 85486763, 138624909, 117170039, 117170039, 160389390, 187308248],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2014938, 2014938, 2364042, 4345710, 4345710, 4345710, 2231772, 4345710, 4345710, 4345710, 2213508, 4666651, 2806388, 3350134, 3350134, 2399527, 2028105]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 186931152, 170456466, 161253754, 90861200, 90861200, 90861200, 170628972, 90861200, 90861200, 90861200, 146945235, 84821293, 115173298, 116915935, 116915935, 157560060, 184406087],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2032663, 2231772, 2385123, 4381738, 4381738, 4381738, 2229687, 4381738, 4381738, 4381738, 2623556, 4706256, 3406077, 3357253, 3357253, 2446674, 2063180]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 110440421, 110440421, 170456466, 170456466, 201356152, 107738553, 107738553, 107738553, 201356152, 107738553, 107738553, 107738553, 146945235, 107738553, 88857854, 124311111, 130260829, 154385223, 185351766],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3570745, 3570745, 2231772, 2231772, 1858326, 3664749, 3664749, 3664749, 1858326, 3664749, 3664749, 3664749, 2623556, 3664749, 4482988, 3150063, 2990181, 2499578, 2051751]⟩]
private theorem success : checkAll pk1_18_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_0_0 lg mn ≤ 112748992967605219 := by decide +kernel
theorem cert : Cert pk1_18_2_0_0 ![5000000000000,1490000000000,0,0] 112748992967605219 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_0_0 112748992967605219 ≤ 115200902339598397 := by decide +kernel
end pk1_18_2_0_0_v

namespace pk1_18_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,76510158203,0,377785064],
![0,0,0,601946353],
![282174394026,0,10186852360,0],
![0,0,0,0],
![1418564980519,0,52190718,0],
![0,94620372947,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10263830407,0,240701418],
![0,0,0,0],
![0,52935190694,83790250080,0],
![7062154853436,364972312945,0,1495456159],
![249619814582,0,0,0],
![40951734631621,927704082156,55257744272,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572881,94188090042,25306014861,487250842]
  | some i => match i.val with
    | 1 => ![379917954009,86753623368,15895723992,451680044]
    | 3 => ![375235374560,86753623368,15895723992,457173444]
    | 4 => ![375235374560,86753623368,15895723992,457173444]
    | 5 => ![730001695201,90549257786,15895723992,660524520]
    | 7 => ![1092359278544,86794069062,15984582254,610240727]
    | 9 => ![739738195821,86753304108,18065366139,652005347]
    | 10 => ![1149331587643,86949664130,16113974160,605739002]
    | 12 => ![759521631578,113039045067,15895723992,634723819]
    | 13 => ![825490854821,88522520826,23258350956,581298395]
    | 15 => ![2566757911111,93113175631,19605392570,501151337]
    | 16 => ![3303928529791,160695039421,42598675318,227010939]
    | 17 => ![2035404723991,86753623368,15895723996,615528791]
    | 18 => ![1964534768101,86753623368,15895723996,615528791]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,86752453711,15894715977,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 166131009, 166131009, 143597522, 80912487, 80912487, 80912487, 151481855, 80912487, 80912487, 80912487, 151481855, 75533911, 66848479, 113911845, 113911845, 151744844, 183535855],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2303850, 2303850, 2697119, 4938881, 4938881, 4938881, 2547959, 4938881, 4938881, 4938881, 2547959, 5306243, 6023660, 3449966, 3449966, 2543577, 2073698]⟩,
⟨50956,86752453711,15894715977,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 166131009, 166131009, 143597522, 80912487, 80912487, 80912487, 151220028, 80912487, 80912487, 80912487, 151220028, 75533911, 66732936, 113911845, 113911845, 151730904, 183535855],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2303850, 2303850, 2697119, 4938881, 4938881, 4938881, 2552322, 4938881, 4938881, 4938881, 2552322, 5306243, 6034154, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,86752453711,15894715977,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 166131009, 166131009, 143597522, 80912487, 80912487, 80912487, 151220028, 80912487, 80912487, 80912487, 151220028, 75533911, 66732936, 113911845, 113911845, 151730904, 183535855],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2303850, 2303850, 2697119, 4938881, 4938881, 4938881, 2552322, 4938881, 4938881, 4938881, 2552322, 5306243, 6034154, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,90548477443,15894708720,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 166131009, 166131009, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 71403797, 113911845, 113911845, 152294422, 183535855],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2303850, 2303850, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 5627170, 3449966, 3449966, 2534419, 2073698]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 86967597, 86967597, 166696985, 166696985, 144085754, 81187590, 81187590, 81187590, 152462833, 81187590, 81187590, 81187590, 152462833, 75790727, 80345158, 114003926, 114003926, 153373156, 183634586],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4578522, 4578522, 2294419, 2294419, 2686391, 4922509, 4922509, 4922509, 2531612, 4922509, 4922509, 4922509, 2531612, 5288466, 4973216, 3446762, 3446762, 2516443, 2072504]⟩,
⟨53259,86752453711,18064341976,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 170456466, 179950386, 155518632, 86867122, 86867122, 86867122, 162348843, 86867122, 86867122, 86867122, 162348843, 81804553, 71644048, 113911845, 113911845, 152323407, 183941207],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2231772, 2117031, 2480692, 4584502, 4584502, 4584502, 2366875, 4584502, 4584502, 4584502, 2366875, 4885791, 5608033, 3449966, 3449966, 2533936, 2068799]⟩,
⟨49792,86948881048,16112960731,0,0,0,0,[102490449, 102490449, 102490449, 102490449, 102490449, 102490449, 90153256, 90153256, 167521137, 167521137, 144796698, 81588184, 81588184, 81588184, 153215110, 81588184, 81588184, 81588184, 153215110, 76164692, 81750979, 114138011, 114138011, 153542762, 183778355],[3858202, 3858202, 3858202, 3858202, 3858202, 3858202, 4417518, 4417518, 2280685, 2280685, 2670768, 4898668, 4898668, 4898668, 2519077, 4898668, 4898668, 4898668, 2519077, 5262581, 4888980, 3442097, 3442097, 2513617, 2070767]⟩,
⟨56174,113038264724,15894672297,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 129133695, 146945235, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 72132217, 113911845, 113911845, 152382302, 183535855],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 3014949, 2623556, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 5569147, 3449966, 3449966, 2532954, 2073698]⟩,
⟨60565,88521738309,23257287638,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 202924353, 202924353, 167143786, 89432726, 89432726, 89432726, 167143786, 89432726, 89432726, 89432726, 167143786, 89432726, 73760041, 116355557, 116355557, 152578692, 184115856],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 1839373, 1839373, 2286974, 4453933, 4453933, 4453933, 2286974, 4453933, 4453933, 4453933, 2286974, 4453933, 5439481, 3372953, 3372953, 2529682, 2066688]⟩,
⟨42118,93112391758,9103276098,0,0,0,0,[122812942, 122812942, 122812942, 122812942, 122812942, 122812942, 113984734, 113984734, 189759470, 189759470, 163980315, 92397528, 92397528, 92397528, 173514055, 92397528, 92397528, 92397528, 170456466, 86255496, 116726705, 117756061, 117756061, 157762423, 187657709],[3192037, 3192037, 3192037, 3192037, 3192037, 3192037, 3447430, 3447430, 1998481, 1998481, 2339689, 4304091, 4304091, 4304091, 2194819, 4304091, 4304091, 4304091, 2231772, 4620902, 3362555, 3333716, 3333716, 2443302, 2023882]⟩,
⟨0,160694258744,0,0,0,0,0,[250671239, 269769292, 269769292, 269769292, 250671239, 250671239, 210629484, 202924353, 202924353, 202924353, 250671239, 163584163, 163584163, 163584163, 202924353, 163584163, 163584163, 163584163, 202924353, 152710071, 134916771, 141583297, 141583297, 159956971, 189163590],[1445925, 1348003, 1348003, 1348003, 1445925, 1445925, 1775880, 1839373, 1839373, 1839373, 1445925, 2346290, 2346290, 2346290, 1839373, 2346290, 2346290, 2346290, 1839373, 2527493, 2887871, 2741380, 2741380, 2406732, 2005682]⟩,
⟨46734,86752453711,13837929466,0,0,0,0,[101246599, 101246599, 101246599, 101246599, 101246599, 101246599, 92416895, 92416895, 166131009, 166131009, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 103615290, 113911845, 113911845, 156180591, 183535855],[3910817, 3910817, 3910817, 3910817, 3910817, 3910817, 4303112, 4303112, 2303850, 2303850, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 3810621, 3449966, 3449966, 2469661, 2073698]⟩,
⟨44896,86752453711,12667330938,0,0,0,0,[101246599, 101246599, 101246599, 101246599, 101246599, 101246599, 92416895, 92416895, 166131009, 166131009, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 129133695, 75533911, 101866537, 113911845, 113911845, 155969612, 183535855],[3910817, 3910817, 3910817, 3910817, 3910817, 3910817, 4303112, 4303112, 2303850, 2303850, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 3014949, 5306243, 3884594, 3449966, 3449966, 2473177, 2073698]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80404005, 80404005, 146945235, 129133695, 170456466, 93906746, 93906746, 93906746, 175505429, 93906746, 93906746, 93906746, 146945235, 93906746, 77450009, 118977511, 121888937, 153023870, 184420417],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4969142, 4969142, 2623556, 3014949, 2231772, 4227815, 4227815, 4227815, 2170751, 4227815, 4227815, 4227815, 2623556, 4227815, 5173613, 3299494, 3217925, 2522264, 2063007]⟩]
private theorem success : checkAll pk1_18_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_2_0 lg mn ≤ 103202923945649660 := by decide +kernel
theorem cert : Cert pk1_18_2_2_0 ![5000000000000,1490000000000,0,0] 103202923945649660 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_2_0 103202923945649660 ≤ 105548778148506214 := by decide +kernel
end pk1_18_2_2_0_v

namespace pk1_22_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,36220614241,0,206957936],
![0,0,0,0],
![734464048165,0,11332629302,0],
![0,0,0,0],
![930782693457,14785240096,0,0],
![0,113487539717,0,698017615],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11288560552,0,224444944],
![0,59090215473,21155159741,64772151],
![6966206255809,349766528919,63738051299,1462951172],
![0,0,0,0],
![39502767798654,704614920422,51010658507,0],
![38408058643611,240357692526,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001845,110919903598,28942583665,396754786]
  | some i => match i.val with
    | 1 => ![379917954010,99919380845,12948702492,451680044]
    | 3 => ![375235368612,99919451474,12948702492,457173542]
    | 4 => ![375235368612,99919451474,12948702492,457173542]
    | 5 => ![1059475219845,96882613814,16262973322,610573908]
    | 7 => ![1229270945606,97554284392,16962410587,573716278]
    | 9 => ![1068396928406,96834046464,16399923667,604909780]
    | 10 => ![1390513506679,97964655862,17282714352,563430343]
    | 12 => ![1083368437106,109493638151,16629737012,595404859]
    | 13 => ![1184513961296,99220529152,20968670282,531951078]
    | 15 => ![4407357108446,98140171901,17419768037,559589643]
    | 16 => ![5463823288845,173152825444,61999335007,350388918]
    | 17 => ![3579021577447,96932581378,16477160696,590598607]
    | 18 => ![2813099360186,96672618949,16246908076,606536405]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 154658095, 154658095, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62115881, 113134153, 113134169, 145831568, 177983010],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2495031, 2495031, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6494500, 3477023, 3477023, 2648028, 2140808]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 154658095, 154658095, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113134153, 113134169, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2495031, 2495031, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 154658095, 154658095, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113134153, 113134169, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2495031, 2495031, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 175768102, 170456466, 151624108, 85435197, 85435197, 85435197, 160439464, 85435197, 85435197, 85435197, 129133695, 79755979, 71901714, 116568631, 116568646, 147012184, 178800247],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2167577, 2231772, 2545589, 4669720, 4669720, 4669720, 2398692, 4669720, 4669720, 4669720, 3014949, 5013998, 5587508, 3366984, 3366983, 2622440, 2130931]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 180223117, 170456466, 155467171, 87600638, 87600638, 87600638, 164505960, 87600638, 87600638, 87600638, 164505960, 81777474, 76091514, 117244906, 117293452, 147517664, 179146063],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2113735, 2231772, 2481549, 4546528, 4546528, 4546528, 2330929, 4546528, 4546528, 4546528, 2330929, 4887403, 5267646, 3348037, 3346676, 2614017, 2126752]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 176640396, 176640396, 152376582, 85859191, 85859191, 85859191, 161235686, 85859191, 85859191, 85859191, 161235686, 80151789, 72121865, 116576794, 116710564, 147038744, 178818417],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2157035, 2157035, 2533050, 4644487, 4644487, 4644487, 2385424, 4644487, 4644487, 4644487, 2385424, 4986600, 5569972, 3366755, 3363007, 2621998, 2130712]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 182263266, 182263266, 157227080, 88592289, 88592289, 88592289, 166368189, 88592289, 88592289, 88592289, 166368189, 82703206, 80070259, 117625357, 117625373, 147997681, 179474459],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2089078, 2089078, 2452223, 4496409, 4496409, 4496409, 2299898, 4496409, 4496409, 4496409, 2299898, 4832310, 4992244, 3337378, 3337377, 2606018, 2122783]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 178104176, 178104176, 153639293, 86570688, 86570688, 86570688, 162571810, 86570688, 86570688, 86570688, 162571810, 80815989, 72491295, 116948697, 116948712, 147083314, 178848909],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2139344, 2139344, 2512008, 4602143, 4602143, 4602143, 2363160, 4602143, 4602143, 4602143, 2363160, 4944624, 5540545, 3356335, 3356335, 2621255, 2130343]⟩,
⟨60565,99219667902,20967606940,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 170456466, 202924353, 177479587, 90920525, 90920525, 90920525, 146945235, 90920525, 90920525, 90920525, 187798168, 90920525, 74987110, 118789686, 121445016, 147384423, 179054908],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2231772, 1839373, 2146892, 4378739, 4378739, 4378739, 2623556, 4378739, 4378739, 4378739, 2022184, 4378739, 5344091, 3304757, 3230362, 2616238, 2127853]⟩,
⟨42118,98139382173,8012800293,0,0,0,0,[110953868, 110953868, 110953868, 110953868, 110953868, 110953868, 101277634, 101277634, 170456466, 183136220, 157980122, 89016604, 89016604, 89016604, 167165013, 89016604, 89016604, 89016604, 167165013, 83099316, 154512433, 117767382, 117767397, 156978788, 182950861],[3552881, 3552881, 3552881, 3552881, 3552881, 3552881, 3909504, 3909504, 2231772, 2078528, 2439674, 4474964, 4474964, 4474964, 2286620, 4474964, 4474964, 4474964, 2286620, 4808736, 2497459, 3333398, 3333398, 2456360, 2080768]⟩,
⟨0,173152041649,0,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 250671239, 170456466, 170456466, 250671239, 218951560, 202924353, 218951560, 202924353, 218951560, 218951560, 218951560, 202924353, 211941995, 180581280, 163963824, 163963840, 160123875, 187770406],[1839373, 1839373, 1839373, 2231772, 1839373, 1839373, 2231772, 1445925, 2231772, 2231772, 1445925, 1707304, 1839373, 1707304, 1839373, 1707304, 1707304, 1707304, 1839373, 1765065, 2109406, 2339963, 2339963, 2403951, 2022520]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 177132353, 177132353, 152800962, 86098316, 86098316, 86098316, 161684739, 86098316, 86098316, 86098316, 161684739, 80375018, 134072827, 116668535, 116790602, 154512843, 181903519],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2151089, 2151089, 2525978, 4630256, 4630256, 4630256, 2377941, 4630256, 4630256, 4630256, 2377941, 4971149, 2906416, 3364185, 3360765, 2497452, 2093426]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 170456466, 170456466, 151535838, 85385460, 85385460, 85385460, 146945235, 85385460, 85385460, 85385460, 146945235, 79709548, 115173298, 116427327, 116551998, 152232702, 178878370],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2231772, 2231772, 2547060, 4672680, 4672680, 4672680, 2623556, 4672680, 4672680, 4672680, 2623556, 5017212, 3406077, 3370943, 3367450, 2535447, 2129987]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 120648180, 120648180, 115173298, 202924353, 221292298, 102219235, 102219235, 102219235, 202924353, 102219235, 102219235, 102219235, 202924353, 102219235, 84305772, 123923206, 129708139, 148508676, 179824049],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3252687, 3252687, 3406077, 1839373, 1688016, 3869675, 3869675, 3869675, 1839373, 3869675, 3869675, 3869675, 1839373, 3869675, 4736936, 3160931, 3002326, 2597503, 2118558]⟩]
private theorem success : checkAll pk1_22_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_18_0_0 lg mn ≤ 110142588731238924 := by decide +kernel
theorem cert : Cert pk1_22_18_0_0 ![5000000000000,1490000000000,0,0] 110142588731238924 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_18_0_0 110142588731238924 ≤ 112594498103232102 := by decide +kernel
end pk1_22_18_0_0_v

namespace pk1_22_22_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,118066090],
![0,0,0,0],
![819561478770,41452523436,9735157711,0],
![713819430399,0,0,0],
![0,0,0,0],
![0,139053954130,0,946455092],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3623267122,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,177689371],
![0,81618870168,86490682630,194479383],
![7287239196721,318890084143,0,1221311968],
![39502767798654,0,0,0],
![0,944972612947,51010658506,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001845,110919900571,28942583665,396754837]
  | some i => match i.val with
    | 1 => ![379918035609,99693326505,12999295073,451680104]
    | 3 => ![375235368612,99919374576,12948702493,457173542]
    | 4 => ![375235368612,99919374576,12948702493,457173542]
    | 5 => ![1059475219845,96882613814,16262973323,603770120]
    | 7 => ![1229270945606,97554284391,16962410588,573715452]
    | 9 => ![1068396928406,96834046464,16399923668,597802372]
    | 10 => ![1390513497587,97964655861,17282714353,562572257]
    | 12 => ![1083368443049,109493638151,16629737013,587787757]
    | 13 => ![1184513961296,99186278739,20975997359,531950877]
    | 15 => ![4407067218116,98128809117,17429602353,558456532]
    | 16 => ![5653446997845,193329145822,59716329323,235023699]
    | 17 => ![3579021568355,96932581377,16477160668,594241561]
    | 18 => ![3479387708413,96672415041,16246908047,604320681]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99692539816,12998286672,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 73917747, 73917747, 144805363, 144805363, 124914523, 65709527, 65709527, 65709527, 129133695, 65709527, 65709527, 65709527, 132176996, 65706412, 54194227, 113186581, 113186596, 145831568, 177992547],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 5426919, 5426919, 2670578, 2670578, 3133157, 6127106, 6127106, 6127106, 3014949, 6127106, 6127106, 6127106, 2948075, 6127389, 7475964, 3475199, 3475199, 2648028, 2140693]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 73395611, 73395611, 144483117, 144483117, 124636542, 65569433, 65569433, 65569433, 115173298, 65569433, 65569433, 65569433, 131882852, 65560191, 54078683, 113134153, 113134169, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 5468510, 5468510, 2677659, 2677659, 3140945, 6139831, 6139831, 6139831, 3406077, 6139831, 6139831, 6139831, 2954538, 6140670, 7492467, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 73395611, 73395611, 144483117, 144483117, 124636542, 65569433, 65569433, 65569433, 131882852, 65569433, 65569433, 65569433, 129133695, 65560191, 54078683, 113134153, 113134169, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 5468510, 5468510, 2677659, 2677659, 3140945, 6139831, 6139831, 6139831, 2954538, 6139831, 6139831, 6139831, 3014949, 6140670, 7492467, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552116, 94552116, 165593124, 129133695, 142846823, 77574675, 77574675, 77574675, 151151870, 77574675, 77574675, 77574675, 151151870, 75139009, 63980060, 116568631, 116568646, 147012184, 178800247],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195197, 4195197, 2312813, 3014949, 2713615, 5164984, 5164984, 5164984, 2553458, 5164984, 5164984, 5164984, 2553458, 5333577, 6302995, 3366984, 3366983, 2622440, 2130931]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618612, 98618612, 170048139, 170048139, 146689885, 82654732, 82654732, 82654732, 155218367, 82654732, 82654732, 82654732, 146945235, 77160504, 68169860, 117244906, 117293452, 147517664, 179146063],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021981, 4021981, 2238576, 2238576, 2629167, 4835194, 4835194, 4835194, 2485695, 4835194, 4835194, 4835194, 2623556, 5193652, 5903644, 3348037, 3346676, 2614017, 2126752]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 95348338, 95348338, 129133695, 146945235, 143599296, 77841604, 77841604, 77841604, 129133695, 77841604, 77841604, 77841604, 151948092, 75534819, 64200211, 116576794, 116710564, 147038744, 178818417],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4160314, 4160314, 3014949, 2623556, 2697080, 5146508, 5146508, 5146508, 3014949, 5146508, 5146508, 5146508, 2540190, 5306180, 6280379, 3366755, 3363007, 2621998, 2130712]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480842, 100480842, 172088288, 172088288, 148449794, 83646557, 83646557, 83646557, 115173298, 83646557, 83646557, 83646557, 146945235, 78086236, 72148605, 117625357, 117625373, 147997681, 179474459],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943209, 3943209, 2212050, 2212050, 2598485, 4776168, 4776168, 4776168, 3406077, 4776168, 4776168, 4776168, 2623556, 5129575, 5567842, 3337378, 3337377, 2606018, 2122783]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684463, 96684463, 167929198, 167929198, 144862007, 78289532, 78289532, 78289532, 129133695, 78289532, 78289532, 78289532, 153284217, 76199019, 64569642, 116948697, 116948712, 147083314, 178848909],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103796, 4103796, 2273886, 2273886, 2669333, 5115503, 5115503, 5115503, 3014949, 5115503, 5115503, 5115503, 2517925, 5260205, 6242428, 3356335, 3356335, 2621255, 2130343]⟩,
⟨60565,99185434314,20974933964,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 109385790, 109385790, 195612386, 195612386, 168742560, 81315662, 81315662, 81315662, 146945235, 81315662, 81315662, 81315662, 129133695, 81315662, 67065456, 118757948, 121452609, 147384423, 179054908],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3607438, 3607438, 1927744, 1927744, 2260332, 4914887, 4914887, 4914887, 2623556, 4914887, 4914887, 4914887, 3014949, 4914887, 6003953, 3305646, 3230149, 2616238, 2127853]⟩,
⟨42118,98127976377,8015274486,0,0,0,0,[110897163, 110897163, 110897163, 110897163, 110897163, 110897163, 101334843, 101334843, 170456466, 173023881, 149256872, 84101319, 84101319, 84101319, 157934597, 84101319, 84101319, 84101319, 157934597, 78510769, 146583627, 117777573, 117777588, 156977925, 182961788],[3554853, 3554853, 3554853, 3554853, 3554853, 3554853, 3907084, 3907084, 2231772, 2200743, 2585036, 4749103, 4749103, 4749103, 2440433, 4749103, 4749103, 4749103, 2440433, 5100189, 2631502, 3333113, 3333112, 2456374, 2080636]⟩,
⟨0,193328358651,0,0,0,0,0,[250671239, 327800809, 327800809, 327800809, 327800809, 327800809, 185261398, 202924353, 169424097, 202924353, 202924353, 215019979, 170456466, 215019979, 115173298, 202924353, 215019979, 202924353, 146945235, 200726743, 177338690, 161598015, 161598031, 160688382, 188156605],[1445925, 1050459, 1050459, 1050459, 1050459, 1050459, 2052843, 1839373, 2248975, 1839373, 1839373, 1739702, 2231772, 1739702, 3406077, 1839373, 1739702, 1839373, 2623556, 1865933, 2148595, 2379387, 2379386, 2394544, 2017852]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797392, 95797392, 166957375, 166957375, 144023676, 81152584, 81152584, 81152584, 152397146, 81152584, 81152584, 81152584, 152397146, 75758048, 126151173, 116668535, 116790602, 154512843, 181903519],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141319, 4141319, 2290080, 2290080, 2687755, 4924592, 4924592, 4924592, 2532707, 4924592, 4924592, 4924592, 2532707, 5290728, 3098510, 3364185, 3360765, 2497452, 2093426]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458714, 94458714, 115173298, 115173298, 142758552, 80439727, 80439727, 80439727, 115173298, 80439727, 80439727, 80439727, 115173298, 75092578, 123692656, 116427327, 116551998, 154216234, 181647683],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199918, 4199918, 3406077, 3406077, 2715555, 4967016, 4967016, 4967016, 3406077, 4967016, 4967016, 4967016, 3406077, 5336791, 3167390, 3370943, 3367450, 2502394, 2096518]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 141167312, 141167312, 202924353, 246354974, 137610340, 92614372, 92614372, 92614372, 146945235, 92614372, 92614372, 92614372, 115173298, 92614372, 76384118, 123923206, 129708139, 148508676, 179824049],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 2750521, 2750521, 1839373, 1481492, 2828682, 4293132, 4293132, 4293132, 2623556, 4293132, 4293132, 4293132, 3406077, 4293132, 5247393, 3160931, 3002326, 2597503, 2118558]⟩]
private theorem success : checkAll pk1_22_22_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_22_4_0 lg mn ≤ 108586657528602194 := by decide +kernel
theorem cert : Cert pk1_22_22_4_0 ![5000000000000,1490000000000,0,0] 108586657528602194 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_22_4_0 108586657528602194 ≤ 111038566900595372 := by decide +kernel
end pk1_22_22_4_0_v

namespace pk1_26_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![425292397464,56323512545,0,229076167],
![0,0,0,0],
![408135850224,0,9948012886,0],
![0,0,0,0],
![96241982665,0,0,0],
![0,52034877074,0,743901084],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7564436997,0,0],
![0,0,0,237882852],
![101667768216,228143487193,15966384632,963124352],
![6641314011986,241197595264,55768416381,983983946],
![42637064435148,0,0,0],
![0,929415206255,70551245449,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001847,110919896237,28942583824,396754786]
  | some i => match i.val with
    | 1 => ![379917954011,99919359408,12948702130,451680044]
    | 3 => ![375235373651,99919362585,12948702130,457173542]
    | 4 => ![375235373651,99919362585,12948702130,457173542]
    | 5 => ![1059475219847,96882782457,16262973135,619824677]
    | 7 => ![1229270945607,97554212014,16962410869,576120860]
    | 9 => ![1068396928407,96833724107,16399923354,610345315]
    | 10 => ![1390513514159,97964581339,17282713982,562572260]
    | 12 => ![1083368437107,109493638151,16629736900,595918876]
    | 13 => ![1184513961297,99161309408,20981328051,531950880]
    | 15 => ![4407039337587,98153980982,17430553552,557427644]
    | 16 => ![5521787311847,182596203366,61301466779,288782275]
    | 17 => ![3579021542061,96932524446,16477160619,604999269]
    | 18 => ![3477537832323,96865403993,16246908025,620936721]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 60846944, 60846944, 145838883, 145838883, 89049686, 70887592, 70887592, 70887592, 89049686, 70887592, 70887592, 70887592, 89049686, 66175411, 41806058, 97221142, 98063657, 151744844, 183535855],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6636388, 6636388, 2647867, 2647867, 4473292, 5668289, 5668289, 5668289, 4473292, 5668289, 5668289, 5668289, 4473292, 6084792, 9747562, 4081095, 4045456, 2543577, 2073698]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 60585117, 60585117, 145838883, 145838883, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 97166528, 98063657, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6666594, 6666594, 2647867, 2647867, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4083405, 4045456, 2543809, 2073698]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 60585117, 60585117, 145838883, 145838883, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 97166528, 98063657, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6666594, 6666594, 2647867, 2647867, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4083405, 4045456, 2543809, 2073698]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 83022111, 83022111, 166948889, 166948889, 111224853, 81148493, 81148493, 81148493, 111224853, 81148493, 81148493, 81148493, 111224853, 75754229, 51591892, 101498135, 101498135, 152925460, 184353092],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4813331, 4813331, 2290221, 2290221, 3543452, 4924836, 4924836, 4924836, 3543452, 4924836, 4924836, 4924836, 3543452, 5290992, 7862761, 3900177, 3900177, 2523903, 2063821]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 92516397, 92516397, 171403904, 171403904, 120719139, 83313934, 83313934, 83313934, 120719139, 83313934, 83313934, 83313934, 120719139, 77775724, 55781691, 102222941, 102222941, 153430940, 184698908],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4298083, 4298083, 2220322, 2220322, 3250699, 4795963, 4795963, 4795963, 3250699, 4795963, 4795963, 4795963, 3250699, 5151068, 7255409, 3869518, 3869518, 2515480, 2059641]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 83520983, 83520983, 167821183, 167821183, 111723725, 81572487, 81572487, 81572487, 111723725, 81572487, 81572487, 81572487, 111723725, 76150039, 51812043, 101640052, 101640052, 152952020, 184371262],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4783641, 4783641, 2275686, 2275686, 3526095, 4899602, 4899602, 4899602, 3526095, 4899602, 4899602, 4899602, 3526095, 5263595, 7828051, 3894174, 3894174, 2523461, 2063601]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 173444053, 173444053, 129735167, 84305585, 84305585, 84305585, 129735167, 84305585, 84305585, 84305585, 129735167, 78701457, 59760437, 102554861, 102554861, 153910957, 185027304],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2195665, 2195665, 3001732, 4736947, 4736947, 4736947, 3001732, 4736947, 4736947, 4736947, 3001732, 5086990, 6761732, 3855478, 3855478, 2507481, 2055672]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 84358130, 84358130, 169284963, 169284963, 112560872, 82283984, 82283984, 82283984, 112560872, 82283984, 82283984, 82283984, 112560872, 76814240, 52181473, 101878201, 101878201, 152996590, 184401754],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4733820, 4733820, 2251294, 2251294, 3496969, 4857259, 4857259, 4857259, 3496969, 4857259, 4857259, 4857259, 3496969, 5217620, 7769806, 3884100, 3884100, 2522718, 2063233]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 90013766, 90013766, 197002105, 197002105, 118216507, 94383215, 94383215, 94383215, 118216507, 94383215, 94383215, 94383215, 118216507, 89391093, 54677288, 103305019, 106387622, 153297699, 184607753],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4424567, 4424567, 1910948, 1910948, 3320815, 4203734, 4203734, 4203734, 3320815, 4203734, 4203734, 4203734, 3320815, 4456038, 7406968, 3823746, 3711751, 2517701, 2060743]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340320, 101340320, 174385705, 174385705, 150431582, 84763292, 84763292, 84763292, 159177604, 84763292, 84763292, 84763292, 159177604, 79128738, 134194767, 102708062, 102708062, 162891118, 188515690],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906853, 3906853, 2184284, 2184284, 2565461, 4709707, 4709707, 4709707, 2419720, 4709707, 4709707, 4709707, 2419720, 5057414, 2903736, 3848997, 3848997, 2357839, 2013513]⟩,
⟨0,182595418821,0,0,0,0,0,[250671239, 202924353, 202924353, 202924353, 250671239, 250671239, 146945235, 202924353, 170456466, 170456466, 250671239, 220586554, 220586554, 220586554, 202924353, 220586554, 220586554, 202924353, 250671239, 146945235, 161701752, 148170149, 148170149, 166209709, 193441304],[1445925, 1839373, 1839373, 1839373, 1445925, 1445925, 2623556, 1839373, 2231772, 2231772, 1445925, 1693831, 1693831, 1693831, 1839373, 1693831, 1693831, 1839373, 1445925, 2623556, 2377658, 2603144, 2603144, 2302539, 1953983]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 168313140, 168313140, 145193161, 81811612, 81811612, 81811612, 153634624, 81811612, 81811612, 81811612, 153634624, 76373268, 113763004, 101720091, 101720091, 160426119, 187456364],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2267488, 2267488, 2662056, 4885371, 4885371, 4885371, 2512086, 4885371, 4885371, 4885371, 2512086, 5248144, 3455144, 3890788, 3890788, 2398915, 2026315]⟩,
⟨44896,96864614221,10498175492,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 166846563, 166846563, 143928037, 81098756, 81098756, 81098756, 129133695, 81098756, 81098756, 81098756, 115173298, 75707798, 111258841, 101481487, 101481487, 160124003, 187200528],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2291926, 2291926, 2689856, 4927796, 4927796, 4927796, 3014949, 4927796, 4927796, 4927796, 3406077, 5294206, 3542270, 3900881, 3900881, 2403949, 2029407]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 111130299, 111130299, 146945235, 129133695, 139333041, 111242504, 111242504, 111242504, 139333041, 111242504, 111242504, 111242504, 115173298, 111242504, 63995949, 107709695, 114637628, 154421952, 185376894],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3546742, 3546742, 2623556, 3014949, 2790827, 3542838, 3542838, 3542838, 2790827, 3542838, 3542838, 3542838, 3406077, 3542838, 6301363, 3665753, 3424714, 2498966, 2051447]⟩]
private theorem success : checkAll pk1_26_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_0_0 lg mn ≤ 109448314941252785 := by decide +kernel
theorem cert : Cert pk1_26_10_0_0 ![5000000000000,1490000000000,0,0] 109448314941252785 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_0_0 109448314941252785 ≤ 111900224313245963 := by decide +kernel
end pk1_26_10_0_0_v

namespace pk1_26_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,76123113232,0,1210505464],
![0,0,0,0],
![122720810124,0,7039091724,0],
![78508846979,0,0,0],
![379607044931,0,0,0],
![0,45110103344,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7585453675,0,273062509],
![105033525016,467660565518,2738880732,771174782],
![6641314011986,0,69984056510,991717363],
![798562578628,0,0,0],
![41838501856521,690701315212,54966901052,0],
![39148176997450,239438351399,14644741180,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572880,94188042413,25306014861,487250863]
  | some i => match i.val with
    | 1 => ![379917954008,87140668340,15809090220,451680044]
    | 3 => ![375235369399,87140668340,15809090220,457173506]
    | 4 => ![375235369399,87140668340,15809090220,457173506]
    | 5 => ![730001695200,90945659706,15809090220,660524520]
    | 7 => ![1114198541179,86794025072,15984582241,610241078]
    | 9 => ![739738195820,86050626580,18218968979,651675372]
    | 10 => ![1143008100029,86975248736,16108504282,604999198]
    | 12 => ![759521633381,113457500933,15809090220,634700689]
    | 13 => ![825490861577,88897295782,23178137707,581298395]
    | 15 => ![2583662917770,90514563523,19970828352,534754803]
    | 16 => ![2810527977319,181544587508,48539049422,288782275]
    | 17 => ![2035023576047,86794025072,15984582270,610241078]
    | 18 => ![1964143804677,86794025072,15984582270,610241078]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,87139498682,15808082210,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 145529771, 145529771, 88861486, 70737335, 70737335, 70737335, 88861486, 70737335, 70737335, 70737335, 88861486, 66035142, 41806058, 97221142, 99037339, 151744844, 183535855],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2654660, 2654660, 4482804, 5680258, 5680258, 5680258, 4482804, 5680258, 5680258, 5680258, 4482804, 6097532, 9747562, 4081095, 4004269, 2543577, 2073698]⟩,
⟨50956,87139498682,15808082210,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 145529771, 145529771, 88599659, 70737335, 70737335, 70737335, 88599659, 70737335, 70737335, 70737335, 88599659, 66035142, 41690515, 97166528, 99037339, 151730904, 183535855],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2654660, 2654660, 4496037, 5680258, 5680258, 5680258, 4496037, 5680258, 5680258, 5680258, 4496037, 6097532, 9775617, 4083405, 4004269, 2543809, 2073698]⟩,
⟨50956,87139498682,15808082210,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 145529771, 145529771, 88599659, 70737335, 70737335, 70737335, 88599659, 70737335, 70737335, 70737335, 88599659, 66035142, 41690515, 97166528, 99037339, 151730904, 183535855],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2654660, 2654660, 4496037, 5680258, 5680258, 5680258, 4496037, 5680258, 5680258, 5680258, 4496037, 6097532, 9775617, 4083405, 4004269, 2543809, 2073698]⟩,
⟨51339,90944879363,15808074954,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 145529771, 145529771, 99184054, 70737335, 70737335, 70737335, 99184054, 70737335, 70737335, 70737335, 99184054, 66035142, 46361376, 99037339, 99037339, 152294422, 183535855],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2654660, 2654660, 3998063, 5680258, 5680258, 5680258, 3998063, 5680258, 5680258, 5680258, 3998063, 6097532, 8770918, 4004269, 4004269, 2534419, 2073698]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 88188760, 88188760, 146647554, 146647554, 120666768, 71280654, 71280654, 71280654, 120666768, 71280654, 71280654, 71280654, 120666768, 66542344, 55841632, 99219196, 99219196, 153438171, 183730846],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4516804, 4516804, 2630097, 2630097, 3252166, 5636979, 5636979, 5636979, 3252166, 5636979, 5636979, 5636979, 3252166, 6051465, 7247693, 3996577, 3996577, 2515360, 2071341]⟩,
⟨53259,86049464181,18217944737,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 160879316, 160879316, 99728474, 78198260, 78198260, 78198260, 99728474, 78198260, 78198260, 78198260, 99728474, 73000109, 46601627, 99487876, 101534623, 152323407, 183941207],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2391363, 2391363, 3975034, 5121821, 5121821, 5121821, 3975034, 5121821, 5121821, 5121821, 3975034, 5500014, 8725384, 3985211, 3898634, 2533936, 2068799]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 89799672, 89799672, 147436866, 147436866, 122277680, 71664313, 71664313, 71664313, 122277680, 71664313, 71664313, 71664313, 122277680, 66900500, 56552523, 99347613, 99347613, 153523937, 183868537],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4435388, 4435388, 2615364, 2615364, 3207033, 5606419, 5606419, 5606419, 3207033, 5606419, 5606419, 5606419, 3207033, 6018935, 7156179, 3991145, 3991145, 2513931, 2069677]⟩,
⟨56174,113456720590,15808038531,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 145529771, 145529771, 100834689, 70737335, 70737335, 70737335, 100834689, 70737335, 70737335, 70737335, 100834689, 66035142, 47089796, 99037339, 99037339, 152382302, 183535855],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 2654660, 2654660, 3928241, 5680258, 5680258, 5680258, 3928241, 5680258, 5680258, 5680258, 3928241, 6097532, 8632863, 4004269, 4004269, 2532954, 2073698]⟩,
⟨60565,88896515439,23177073990,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 170456466, 192466377, 104523417, 83450749, 83450749, 83450749, 104523417, 83450749, 83450749, 83450749, 104523417, 83450749, 48717621, 100488048, 106673658, 152578692, 184115856],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 2231772, 1965766, 3776611, 4787821, 4787821, 4787821, 3776611, 4787821, 4787821, 4787821, 3776611, 4787821, 8337981, 3942904, 3701799, 2529682, 2066688]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116109362, 116109362, 146945235, 172037657, 148406055, 83621973, 83621973, 83621973, 157034314, 83621973, 83621973, 83621973, 146945235, 78063287, 92101424, 103350021, 103350021, 157812749, 187696654],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3379851, 3379851, 2623556, 2212662, 2599213, 4777631, 4777631, 4777631, 2455435, 4777631, 4777631, 4777631, 2623556, 5131163, 4319056, 3821842, 3821842, 2442463, 2023411]⟩,
⟨0,181543807165,0,0,0,0,0,[309165869, 309165869, 309165869, 202924353, 309165869, 250671239, 183040550, 183040550, 250671239, 250671239, 215518559, 172068478, 172068478, 172068478, 202924353, 172068478, 172068478, 172068478, 202924353, 160630400, 97699438, 123640409, 132954395, 158488123, 188158701],[1146006, 1146006, 1146006, 1839373, 1146006, 1445925, 2079684, 2079684, 1445925, 1445925, 1735593, 2212290, 2212290, 2212290, 1839373, 2212290, 2212290, 2212290, 1839373, 2395511, 4060863, 3168854, 2930992, 2431209, 2017827]⟩,
⟨46734,86793243373,13829137019,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933512, 92933512, 146647554, 146647554, 126503604, 71280654, 71280654, 71280654, 133858464, 71280654, 71280654, 71280654, 133858464, 66542344, 78563466, 99219196, 99219196, 156179456, 183730846],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277002, 4277002, 2630097, 2630097, 3088636, 5636979, 5636979, 5636979, 2911126, 5636979, 5636979, 5636979, 2911126, 6051465, 5096542, 3996577, 3996577, 2469680, 2071341]⟩,
⟨44896,86793243373,12658581164,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933512, 92933512, 146647554, 146647554, 126503604, 71280654, 71280654, 71280654, 133858464, 71280654, 71280654, 71280654, 133858464, 66542344, 76814471, 99219196, 99219196, 155968448, 183730846],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277002, 4277002, 2630097, 2630097, 3088636, 5636979, 5636979, 5636979, 2911126, 5636979, 5636979, 5636979, 2911126, 6051465, 5217604, 3996577, 3996577, 2473196, 2071341]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80407052, 80407052, 146945235, 146945235, 112885060, 90126625, 90126625, 90126625, 112885060, 90126625, 90126625, 90126625, 112885060, 90126625, 52407588, 102232194, 108878712, 153023870, 184420417],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4968961, 4968961, 2623556, 2623556, 3485690, 4418863, 4418863, 4418863, 3485690, 4418863, 4418863, 4418863, 3485690, 4418863, 7734155, 3869126, 3625080, 2522264, 2063007]⟩]
private theorem success : checkAll pk1_26_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_2_0 lg mn ≤ 99944206891742848 := by decide +kernel
theorem cert : Cert pk1_26_10_2_0 ![5000000000000,1490000000000,0,0] 99944206891742848 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_2_0 99944206891742848 ≤ 102290061094599402 := by decide +kernel
end pk1_26_10_2_0_v

namespace pk1_26_10_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![294419494587,0,0,508323426],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![413849387114,56875872979,0,234638321],
![0,0,0,0],
![21708805699,0,8159021742,0],
![0,0,0,33403484],
![0,22138693885,0,0],
![0,0,0,811022159],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5960530594,0,0],
![0,0,0,255147911],
![469263664192,285876829408,65327480190,2175525237],
![6029120474122,218728094318,0,0],
![604473592712,0,0,0],
![42741444268955,925301383647,78577192452,0],
![39141097520010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162022726,110919896237,28942583722,396754854]
  | some i => match i.val with
    | 1 => ![379917954009,99366998620,13072339108,451680044]
    | 3 => ![375235373065,99367017955,13072339108,457173444]
    | 4 => ![375235373065,99367017955,13072339108,457173444]
    | 5 => ![1059475067643,96882703584,16262973591,635391905]
    | 7 => ![1229270878467,97554212014,16962410534,584742483]
    | 9 => ![1068396945196,96833648479,16399923496,624482871]
    | 10 => ![1390513567196,97964581339,17282714181,562572104]
    | 12 => ![1083368517196,109493638151,16629736753,607769476]
    | 13 => ![1184514026196,99161309408,20981328208,531950724]
    | 15 => ![4407039237876,98153980982,17430553146,557427644]
    | 16 => ![5566822660519,186133082986,60759255796,288782275]
    | 17 => ![3579021549999,96932524446,16477160604,618330645]
    | 18 => ![3477766406901,96841556150,16246908271,636671759]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99366206914,13071331022,127574842,3058623,88188923,4516796,[65930521, 65930521, 65930521, 65930521, 65930521, 65930521, 60846944, 60846944, 108515405, 108515405, 62060811, 65731714, 65731714, 65731714, 62060811, 65731714, 65731714, 65731714, 62060811, 61362265, 38966569, 88738711, 89698191, 151690028, 183483935],[6107034, 6107034, 6107034, 6107034, 6107034, 6107034, 6636388, 6636388, 3637720, 3637720, 6500158, 6125091, 6125091, 6125091, 6500158, 6125091, 6125091, 6125091, 6500158, 6576939, 10470719, 4489009, 4440517, 2544490, 2074325]⟩,
⟨50956,99366206914,13071331022,126002473,3102676,87101988,4571730,[65472708, 65472708, 65472708, 65472708, 65472708, 65472708, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 88684097, 89698191, 151676088, 183483935],[6149657, 6149657, 6149657, 6149657, 6149657, 6149657, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 4491769, 4440517, 2544723, 2074325]⟩,
⟨50956,99366206914,13071331022,126002473,3102676,87101988,4571730,[65472708, 65472708, 65472708, 65472708, 65472708, 65472708, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 88684097, 89698191, 151676088, 183483935],[6149657, 6149657, 6149657, 6149657, 6149657, 6149657, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 4491769, 4440517, 2544723, 2074325]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82382265, 82382265, 146170634, 146170634, 83596133, 75609838, 75609838, 75609838, 83596133, 75609838, 75609838, 75609838, 83596133, 70583751, 48470041, 93004548, 93004548, 152836578, 184277866],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4851410, 4851410, 2640577, 2640577, 4779169, 5300987, 5300987, 5300987, 4779169, 5300987, 5300987, 5300987, 4779169, 5692492, 8380869, 4273412, 4273412, 2525384, 2064730]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91876551, 91876551, 160009056, 146945235, 93090419, 77775279, 77775279, 77775279, 93090419, 77775279, 77775279, 77775279, 93090419, 72605246, 52659840, 93729353, 93729353, 153342058, 184623682],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4330421, 4330421, 2405865, 2623556, 4269072, 5151099, 5151099, 5151099, 4269072, 5151099, 5151099, 5151099, 4269072, 5531468, 7695123, 4236780, 4236780, 2516961, 2060550]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82881137, 82881137, 147042928, 147042928, 84095004, 76033833, 76033833, 76033833, 84095004, 76033833, 76033833, 76033833, 84095004, 70979560, 48690192, 93146465, 93146465, 152863138, 184296037],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4821720, 4821720, 2621928, 2621928, 4749479, 5271639, 5271639, 5271639, 4749479, 5271639, 5271639, 5271639, 4749479, 5660963, 8342732, 4266239, 4266239, 2524942, 2064510]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 162049205, 162049205, 102106446, 78766930, 78766930, 78766930, 102106446, 78766930, 78766930, 78766930, 102106446, 73530978, 56638586, 94061274, 94061274, 153822075, 184952079],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2371868, 2371868, 3874446, 5082458, 5082458, 5082458, 3874446, 5082458, 5082458, 5082458, 3874446, 5457727, 7145100, 4220005, 4220005, 2508962, 2056582]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83718284, 83718284, 148506708, 148506708, 84932152, 76745329, 76745329, 76745329, 84932152, 76745329, 76745329, 76745329, 84932152, 71643761, 49059622, 93384613, 93384613, 152907708, 184326529],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4771899, 4771899, 2597536, 2597536, 4699658, 5222390, 5222390, 5222390, 4699658, 5222390, 5222390, 5222390, 4699658, 5608056, 8278736, 4254203, 4254203, 2524199, 2064142]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89373919, 89373919, 158395775, 158395775, 90587787, 90217748, 90217748, 90217748, 90587787, 90217748, 90217748, 90217748, 90587787, 84220615, 51555437, 94689123, 97894034, 153208817, 184532528],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4456906, 4456906, 2432748, 2432748, 4395556, 4414258, 4414258, 4414258, 4395556, 4414258, 4414258, 4414258, 4395556, 4742004, 7868509, 4188273, 4052631, 2519182, 2061652]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340320, 101340320, 162990856, 162990856, 140601960, 79224637, 79224637, 79224637, 148776493, 79224637, 79224637, 79224637, 148776493, 73958259, 131072916, 94214475, 94214475, 162802236, 188326395],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906853, 3906853, 2356177, 2356177, 2762944, 5050776, 5050776, 5050776, 2593041, 5050776, 5050776, 5050776, 2593041, 5423692, 2972336, 4212262, 4212262, 2359320, 2015800]⟩,
⟨0,186132297869,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 250671239, 202924353, 202924353, 202924353, 146945235, 170456466, 250671239, 202924353, 202924353, 204378272, 202924353, 204378272, 204378272, 202924353, 250671239, 199185722, 159691173, 139114685, 139114685, 166254897, 193457800],[1839373, 1839373, 1839373, 1839373, 1445925, 1839373, 1839373, 1839373, 2623556, 2231772, 1445925, 1839373, 1839373, 1827392, 1839373, 1827392, 1827392, 1839373, 1445925, 1884557, 2411162, 2795625, 2795625, 2301786, 1953783]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 156918292, 156918292, 135363540, 76272957, 76272957, 76272957, 143233513, 76272957, 76272957, 76272957, 143233513, 71202789, 110641153, 93226503, 93226503, 160337237, 187267070],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2457368, 2457368, 2878053, 5255087, 5255087, 5255087, 2705118, 5255087, 5255087, 5255087, 2705118, 5643182, 3563761, 4262194, 4262194, 2400396, 2028603]⟩,
⟨44896,96840762362,10503291944,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 155451715, 155451715, 134098416, 75560101, 75560101, 75560101, 141894835, 75560101, 75560101, 75560101, 141894835, 70537319, 108142630, 92987900, 92987900, 160035802, 187011234],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2481807, 2481807, 2905853, 5304430, 5304430, 5304430, 2734534, 5304430, 5304430, 5304430, 2734534, 5696191, 3650690, 4274253, 4274253, 2405419, 2031695]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 107562164, 110490453, 170456466, 170456466, 108084161, 114865598, 114865598, 114865598, 111704320, 114865598, 114865598, 114865598, 111704320, 107230024, 60874098, 99093799, 106144040, 154333071, 185301668],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3670886, 3569004, 2231772, 2231772, 3652724, 3416782, 3416782, 3416782, 3526771, 3416782, 3416782, 3416782, 3526771, 3682442, 6633256, 4001881, 3720226, 2500447, 2052357]⟩]
private theorem success : checkAll pk1_26_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_8_0 lg mn ≤ 107794190886252026 := by decide +kernel
theorem cert : Cert pk1_26_10_8_0 ![5000000000000,1490000000000,0,0] 107794190886252026 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_8_0 107794190886252026 ≤ 110246100258245204 := by decide +kernel
end pk1_26_10_8_0_v

namespace pk1_26_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![295314272473,0,0,506912459],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![412954609228,56919064402,0,235073249],
![0,0,0,0],
![501311803792,0,11234999540,0],
![0,0,0,0],
![460219302357,0,0,0],
![0,74715982086,0,664675120],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8805534598,0,0],
![0,0,0,225392403],
![0,143979634342,75684301141,507971482],
![6637350673965,294336345283,0,1332653735],
![40299213726966,0,0,0],
![0,711092610566,60183893501,0],
![38408058643611,239829712233,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562161942081,112342668845,28652148988,396754786]
  | some i => match i.val with
    | 1 => ![379917954009,99323810746,13082007158,451680044]
    | 3 => ![375235384580,99323899617,13082007158,457173568]
    | 4 => ![375235384580,99323899617,13082007158,457173568]
    | 5 => ![1059475160081,96882765890,16262973328,616461464]
    | 7 => ![1229270879663,97554212014,16962410678,573715582]
    | 9 => ![1068397121081,96833710785,16399923443,608138097]
    | 10 => ![1390513743081,97964581339,17282714038,562571762]
    | 12 => ![1083368586952,109493638151,16629737018,592555414]
    | 13 => ![1184513811535,99161309408,20981328283,531950182]
    | 15 => ![4380034008597,98153980982,17430553408,557428312]
    | 16 => ![5346884214081,175081474027,62705975123,299681554]
    | 17 => ![3611576726902,96932560601,16477160868,601635927]
    | 18 => ![3293027563432,96690032075,16246908024,617573867]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99323015490,13080998725,127574842,3058623,88188923,4516796,[66018004, 66018004, 66018004, 66018004, 66018004, 66018004, 60846944, 60846944, 154885324, 154885324, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 103628210, 103628226, 145831568, 177983010],[6099089, 6099089, 6099089, 6099089, 6099089, 6099089, 6636388, 6636388, 2491245, 2491245, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3810075, 3810074, 2648028, 2140808]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82332233, 82332233, 175146257, 175146257, 136097112, 85132957, 85132957, 85132957, 136097112, 85132957, 85132957, 85132957, 136097112, 79473830, 60059239, 106719738, 106924564, 146975454, 178775119],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4854387, 4854387, 2175092, 2175092, 2861934, 4687707, 4687707, 4687707, 2861934, 4687707, 4687707, 4687707, 2861934, 5033528, 6727261, 3700196, 3693069, 2623052, 2131235]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91826519, 91826519, 179601272, 179601272, 145591398, 87298398, 87298398, 87298398, 145591398, 87298398, 87298398, 87298398, 145591398, 81495325, 64249039, 107649354, 107649369, 147480934, 179120935],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4332950, 4332950, 2121250, 2121250, 2653305, 4561803, 4561803, 4561803, 2653305, 4561803, 4561803, 4561803, 2653305, 4904194, 6275363, 3667852, 3667852, 2614629, 2127055]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82831105, 82831105, 176018551, 176018551, 136595984, 85556952, 85556952, 85556952, 136595984, 85556952, 85556952, 85556952, 136595984, 79869640, 60279390, 106624108, 107066481, 147002014, 178793290],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4824698, 4824698, 2164550, 2164550, 2850972, 4662474, 4662474, 4662474, 2850972, 4662474, 4662474, 4662474, 2850972, 5006130, 6701864, 3703523, 3688132, 2622610, 2131015]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 181641421, 181641421, 154607426, 88290049, 88290049, 88290049, 154607426, 88290049, 88290049, 88290049, 154607426, 82421058, 68227784, 107981274, 107981290, 147960952, 179449332],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2096593, 2096593, 2495876, 4511685, 4511685, 4511685, 2495876, 4511685, 4511685, 4511685, 2495876, 4849101, 5898383, 3656304, 3656303, 2606630, 2123086]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83668252, 83668252, 177482331, 177482331, 137433131, 86268448, 86268448, 86268448, 137433131, 86268448, 86268448, 86268448, 137433131, 80533840, 60648821, 107304614, 107304630, 147046585, 178823781],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4774877, 4774877, 2146859, 2146859, 2832576, 4620131, 4620131, 4620131, 2832576, 4620131, 4620131, 4620131, 2832576, 4961415, 6659245, 3679847, 3679846, 2621867, 2130647]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89323887, 89323887, 205199473, 205199473, 143088767, 94205547, 94205547, 94205547, 143088767, 94205547, 94205547, 94205547, 143088767, 93110694, 63144635, 109762605, 111814051, 147347693, 179029780],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4459434, 4459434, 1820625, 1820625, 2708298, 4212713, 4212713, 4212713, 2708298, 4212713, 4212713, 4212713, 2708298, 4268047, 6388818, 3594327, 3522953, 2616850, 2128157]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340320, 101340320, 170456466, 182583072, 157502937, 88747756, 88747756, 88747756, 166660085, 88747756, 88747756, 88747756, 166660085, 82848339, 141995748, 108134476, 108134491, 156860718, 182814728],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906853, 3906853, 2231772, 2085213, 2447626, 4488552, 4488552, 4488552, 2295034, 4488552, 4488552, 4488552, 2295034, 4823672, 2732317, 3650974, 3650973, 2458327, 2082413]⟩,
⟨0,175080672865,0,0,0,0,0,[197180242, 197180242, 202924353, 202924353, 197180242, 250671239, 170456466, 202924353, 115173298, 129133695, 327800809, 202924353, 228919340, 228919340, 202924353, 228919340, 228919340, 170456466, 170456466, 170456466, 165853272, 155052011, 155052027, 159739019, 187507113],[1908795, 1908795, 1839373, 1839373, 1908795, 1445925, 2231772, 1839373, 3406077, 3014949, 1050459, 1839373, 1625167, 1625167, 1839373, 1625167, 1625167, 2231772, 2231772, 2231772, 2308478, 2488467, 2488467, 2410364, 2025702]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 176510508, 176510508, 152264517, 85796076, 85796076, 85796076, 161117105, 85796076, 85796076, 85796076, 161117105, 80092869, 123033667, 106817771, 107146520, 154573030, 181755403],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2158604, 2158604, 2534917, 4648243, 4648243, 4648243, 2387400, 4648243, 4648243, 4648243, 2387400, 4990679, 3185853, 3696785, 3685347, 2496449, 2095216]⟩,
⟨44896,96689189307,10535805819,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 170456466, 175043931, 150999392, 85083220, 85083220, 85083220, 159778427, 85083220, 85083220, 85083220, 159778427, 79427399, 115173298, 106343076, 106907916, 153624713, 181499567],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2231772, 2176329, 2555999, 4690667, 4690667, 4690667, 2409708, 4690667, 4690667, 4690667, 2409708, 5036741, 3406077, 3713301, 3693649, 2512251, 2098308]⟩,
⟨73618,112341888502,28651007721,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 110440421, 110440421, 115173298, 115173298, 164205300, 108108069, 108108069, 108108069, 164205300, 108108069, 108108069, 108108069, 164205300, 108108069, 72463297, 114270006, 119763088, 148471947, 179798921],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3570745, 3570745, 3406077, 3406077, 2335940, 3651893, 3651893, 3651893, 2335940, 3651893, 3651893, 3651893, 2335940, 3651893, 5542775, 3437504, 3277485, 2598115, 2118861]⟩]
private theorem success : checkAll pk1_26_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_0_0 lg mn ≤ 109031287996705778 := by decide +kernel
theorem cert : Cert pk1_26_18_0_0 ![5000000000000,1490000000000,0,0] 109031287996705778 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_0_0 109031287996705778 ≤ 111483197368698956 := by decide +kernel
end pk1_26_18_0_0_v

namespace pk1_26_18_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![295314272473,0,0,506912459],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![412954609228,56919064402,0,235073249],
![0,0,0,0],
![501311803792,74715982086,11234999540,0],
![0,0,0,0],
![460219302357,0,0,0],
![0,0,0,664675120],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8805534598,0,225392403],
![0,0,0,0],
![0,438119195871,17191973026,507971482],
![6637350673965,0,58492328115,1332653735],
![0,0,0,0],
![38171647123566,736341367659,54830986001,0],
![37615316822010,230771675788,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562161942082,112389877799,28642511812,396754786]
  | some i => match i.val with
    | 1 => ![379917954009,99323810746,13082006720,451680044]
    | 3 => ![375235384580,99323815018,13082006720,457173568]
    | 4 => ![375235384580,99323815018,13082006720,457173568]
    | 5 => ![1059475160082,96882685621,16262973497,617857577]
    | 7 => ![1229270879663,97554225241,16962410678,573715582]
    | 9 => ![1068397121082,96833630516,16399923443,621068132]
    | 10 => ![1390513743082,97964581339,17282714087,562571762]
    | 12 => ![1083368586952,109493638151,16629737187,592555414]
    | 13 => ![1184513811535,99161309408,20981328452,531950182]
    | 15 => ![4379137938211,98153980982,17430553408,557428312]
    | 16 => ![5329091410129,175627203009,62896923093,288782275]
    | 17 => ![3610818578032,97129344355,16477160644,601635927]
    | 18 => ![3510377132039,96886815829,16246908177,617573867]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99323015490,13080998725,127574842,3058623,88188923,4516796,[66018004, 66018004, 66018004, 66018004, 66018004, 66018004, 60846944, 60846944, 154885324, 154885324, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 103628210, 103628244, 139497828, 172035335],[6099089, 6099089, 6099089, 6099089, 6099089, 6099089, 6636388, 6636388, 2491245, 2491245, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3810075, 3810073, 2787206, 2212690]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628244, 139483888, 172035335],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628244, 139483888, 172035335],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82332233, 82332233, 175146257, 175146257, 136097112, 85132957, 85132957, 85132957, 136097112, 85132957, 85132957, 85132957, 136097112, 79473830, 60059239, 106334612, 106924583, 140641714, 172827444],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4854387, 4854387, 2175092, 2175092, 2861934, 4687707, 4687707, 4687707, 2861934, 4687707, 4687707, 4687707, 2861934, 5033528, 6727261, 3713595, 3693069, 2762070, 2203117]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91826519, 91826519, 179601272, 179601272, 145591398, 87298398, 87298398, 87298398, 145591398, 87298398, 87298398, 87298398, 145591398, 81495325, 64249039, 107649354, 107649388, 141147194, 173173260],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4332950, 4332950, 2121250, 2121250, 2653305, 4561803, 4561803, 4561803, 2653305, 4561803, 4561803, 4561803, 2653305, 4904194, 6275363, 3667852, 3667851, 2750963, 2198938]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82831105, 82831105, 176018551, 176018551, 136595984, 85556952, 85556952, 85556952, 136595984, 85556952, 85556952, 85556952, 136595984, 79869640, 60279390, 106238982, 107066500, 140668274, 172845615],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4824698, 4824698, 2164550, 2164550, 2850972, 4662474, 4662474, 4662474, 2850972, 4662474, 4662474, 4662474, 2850972, 5006130, 6701864, 3716922, 3688131, 2761487, 2202897]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 181641421, 181641421, 154607426, 88290049, 88290049, 88290049, 154607426, 88290049, 88290049, 88290049, 154607426, 82421058, 68227784, 107981274, 107981309, 141627212, 173501657],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2096593, 2096593, 2495876, 4511685, 4511685, 4511685, 2495876, 4511685, 4511685, 4511685, 2495876, 4849101, 5898383, 3656304, 3656303, 2740415, 2194969]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83668252, 83668252, 177482331, 177482331, 137433131, 86268448, 86268448, 86268448, 137433131, 86268448, 86268448, 86268448, 137433131, 80533840, 60648821, 107304614, 107304649, 140712845, 172876106],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4774877, 4774877, 2146859, 2146859, 2832576, 4620131, 4620131, 4620131, 2832576, 4620131, 4620131, 4620131, 2832576, 4961415, 6659245, 3679847, 3679845, 2760507, 2202529]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89323887, 89323887, 205199473, 205199473, 143088767, 94205547, 94205547, 94205547, 143088767, 94205547, 94205547, 94205547, 143088767, 93110694, 63144635, 109762605, 111814070, 141013953, 173082105],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4459434, 4459434, 1820625, 1820625, 2708298, 4212713, 4212713, 4212713, 2708298, 4212713, 4212713, 4212713, 2708298, 4268047, 6388818, 3594327, 3522952, 2753891, 2200039]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340320, 101340320, 182583072, 182583072, 157502937, 88747756, 88747756, 88747756, 166660085, 88747756, 88747756, 88747756, 166660085, 82848339, 141973637, 108134476, 108134510, 150524310, 176867053],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906853, 3906853, 2085213, 2085213, 2447626, 4488552, 4488552, 4488552, 2295034, 4488552, 4488552, 4488552, 2295034, 4823672, 2732802, 3650974, 3650973, 2563915, 2154295]⟩,
⟨0,175626418396,0,0,0,0,0,[250671239, 250671239, 202924353, 250671239, 202924353, 202924353, 170456466, 202924353, 170456466, 129133695, 327800809, 229510510, 229510510, 229510510, 170456466, 229510510, 229510510, 202924353, 170456466, 202924353, 165414230, 155249885, 155249919, 153352310, 181523200],[1445925, 1445925, 1839373, 1445925, 1839373, 1839373, 2231772, 1839373, 2231772, 3014949, 1050459, 1620295, 1620295, 1620295, 2231772, 1620295, 1620295, 1839373, 2231772, 1839373, 2315794, 2485170, 2485169, 2516790, 2098022]⟩,
⟨46734,97128523519,11601307740,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 176510508, 176510508, 152264517, 85796076, 85796076, 85796076, 161117105, 85796076, 85796076, 85796076, 161117105, 80092869, 123014958, 106817771, 107146538, 148237033, 175807728],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2158604, 2158604, 2534917, 4648243, 4648243, 4648243, 2387400, 4648243, 4648243, 4648243, 2387400, 4990679, 3186377, 3696785, 3685346, 2602030, 2167098]⟩,
⟨44896,96885973062,10493593815,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 175043931, 170456466, 150999392, 85083220, 85083220, 85083220, 146945235, 85083220, 85083220, 85083220, 159778427, 79427399, 120536515, 106343076, 106907935, 147938020, 175551892],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2176329, 2231772, 2555999, 4690667, 4690667, 4690667, 2623556, 4690667, 4690667, 4690667, 2409708, 5036741, 3255816, 3713301, 3693648, 2607013, 2170190]⟩,
⟨73618,112389097456,28641370830,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 110440421, 110440421, 170456466, 170456466, 164205300, 108108069, 108108069, 108108069, 164205300, 108108069, 108108069, 108108069, 115173298, 108108069, 72463297, 114270006, 119753120, 142138207, 173851246],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3570745, 3570745, 2231772, 2231772, 2335940, 3651893, 3651893, 3651893, 2335940, 3651893, 3651893, 3651893, 3406077, 3651893, 5542775, 3437504, 3277764, 2729186, 2190744]⟩]
private theorem success : checkAll pk1_26_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_16_0 lg mn ≤ 107132011392678009 := by decide +kernel
theorem cert : Cert pk1_26_18_16_0 ![5000000000000,1490000000000,0,0] 107132011392678009 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_16_0 107132011392678009 ≤ 109583920764671187 := by decide +kernel
end pk1_26_18_16_0_v

namespace pk1_26_18_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,76457041313,0,378114912],
![0,0,0,0],
![270976043373,0,8384638636,0],
![0,0,0,727518624],
![749990873802,0,0,0],
![16307233770,67805625834,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8830266344,0,0],
![0,0,0,258986054],
![0,434354223544,75732834151,348687782],
![6641432255112,0,0,1348916774],
![38171647123566,0,0,0],
![0,970431806937,54830986001,0],
![37615316822011,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572882,94234204753,25296560056,487250842]
  | some i => match i.val with
    | 1 => ![379917954010,86806491348,15883834756,451680044]
    | 3 => ![375235376144,86806491348,15883834756,457173444]
    | 4 => ![375235376144,86806491348,15883834756,457173679]
    | 5 => ![730001697736,90603658795,15883834756,662759295]
    | 7 => ![1092359262087,86794025072,15984582542,610240511]
    | 9 => ![739738195821,86769956809,18061723630,651675550]
    | 10 => ![1148634305112,86975248736,16108504312,604998335]
    | 12 => ![759521629992,113096472694,15883834756,634700689]
    | 13 => ![825490854821,88573951940,23247342991,581298395]
    | 15 => ![2563077741810,93652476135,19530562501,494176426]
    | 16 => ![3046551449821,171655346579,45680132501,227010939]
    | 17 => ![2035707838060,86806491348,15883834756,617214081]
    | 18 => ![1964811045770,86806491348,15883834756,617214081]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,86805570601,15882826618,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 154576212, 154576212, 113471765, 75134507, 75134507, 75134507, 114383598, 75134507, 75134507, 75134507, 114383598, 70140017, 50477132, 103628210, 103628244, 139497828, 172035335],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2496396, 2496396, 3465277, 5333889, 5333889, 5333889, 3433552, 5333889, 5333889, 5333889, 3433552, 5727838, 8038519, 3810075, 3810073, 2787206, 2212690]⟩,
⟨50956,86805570601,15882826618,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 154576212, 154576212, 113209938, 75134507, 75134507, 75134507, 114121771, 75134507, 75134507, 75134507, 114121771, 70140017, 50361588, 103628210, 103628244, 139483888, 172035335],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2496396, 2496396, 3474387, 5333889, 5333889, 5333889, 3442662, 5333889, 5333889, 5333889, 3442662, 5727838, 8056736, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,86805570601,15882826618,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 154576212, 154576212, 113209938, 75134507, 75134507, 75134507, 114121771, 75134507, 75134507, 75134507, 114121771, 70140017, 50095185, 103628210, 103628244, 139483888, 172035335],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2496396, 2496396, 3474387, 5333889, 5333889, 5333889, 3442662, 5333889, 5333889, 5333889, 3442662, 5727838, 8099347, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,90602878452,15882819362,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 154576212, 154576212, 123794333, 75134507, 75134507, 75134507, 124706166, 75134507, 75134507, 75134507, 124706166, 70140017, 55032450, 103628210, 103628244, 140047406, 172035335],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2496396, 2496396, 3164541, 5333889, 5333889, 5333889, 3138995, 5333889, 5333889, 5333889, 3138995, 5727838, 7356239, 3810075, 3810073, 2775130, 2212690]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 86967597, 86967597, 155217917, 155217917, 133896718, 75446419, 75446419, 75446419, 141681411, 75446419, 75446419, 75446419, 141681411, 70431195, 63973810, 103732612, 103732646, 141126140, 172147277],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4578522, 4578522, 2485703, 2485703, 2910285, 5312299, 5312299, 5312299, 2739224, 5312299, 5312299, 5312299, 2739224, 5704644, 6303637, 3805658, 3805657, 2751425, 2211337]⟩,
⟨53259,86769124251,18060699473,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 168448117, 168448117, 124338753, 81877197, 81877197, 81877197, 125250586, 81877197, 81877197, 81877197, 125250586, 76434493, 55272701, 103936881, 105885124, 140076391, 172440687],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2265239, 2265239, 3149288, 4881468, 4881468, 4881468, 3123742, 4881468, 4881468, 4881468, 3123742, 5243906, 7321924, 3797018, 3729234, 2774493, 2207791]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 90114266, 90114266, 156007228, 156007228, 134577608, 75830078, 75830078, 75830078, 142401888, 75830078, 75830078, 75830078, 142401888, 70789350, 65362426, 103861028, 103861062, 141293670, 172284968],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4419488, 4419488, 2472550, 2472550, 2895324, 5285742, 5285742, 5285742, 2723392, 5285742, 5285742, 5285742, 2723392, 5676115, 6160986, 3800226, 3800225, 2747744, 2209673]⟩,
⟨56174,113095692351,15882782939,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 154576212, 154576212, 125444967, 75134507, 75134507, 75134507, 126356800, 75134507, 75134507, 75134507, 126356800, 70140017, 55673240, 103628210, 103628244, 140135286, 172035335],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 2496396, 2496396, 3118296, 5333889, 5333889, 5333889, 3092749, 5333889, 5333889, 5333889, 3092749, 5727838, 7269370, 3810075, 3810073, 2773199, 2212690]⟩,
⟨60565,88573171597,23246279358,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 201477538, 201477538, 129133695, 85618253, 85618253, 85618253, 129133695, 85618253, 85618253, 85618253, 129133695, 85618253, 57388694, 107027194, 111258823, 140331676, 172615336],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 1856859, 1856859, 3014949, 4658826, 4658826, 4658826, 3014949, 4658826, 4658826, 4658826, 3014949, 4658826, 7048537, 3689499, 3542270, 2768883, 2205680]⟩,
⟨42118,93651694718,8986288242,0,0,0,0,[124398434, 124398434, 124398434, 124398434, 124398434, 124398434, 113549674, 113549674, 177803776, 170456466, 153380124, 86424685, 86424685, 86424685, 146945235, 86424685, 86424685, 86424685, 162297573, 80679691, 100264549, 107407202, 107407237, 145504451, 176087254],[3147616, 3147616, 3147616, 3147616, 3147616, 3147616, 3462566, 3462566, 2142974, 2231772, 2516327, 4610833, 4610833, 4610833, 2623556, 4610833, 4610833, 4610833, 2367729, 4952735, 3952358, 3676277, 3676276, 2655216, 2163720]⟩,
⟨0,171654561920,0,0,0,0,0,[250671239, 250671239, 290956206, 290956206, 290956206, 250671239, 170456466, 146945235, 202924353, 202924353, 253326296, 167383107, 167383107, 167383107, 202924353, 167383107, 167383107, 167383107, 202924353, 156256484, 112194510, 133536557, 134505237, 146943746, 177138881],[1445925, 1445925, 1239372, 1239372, 1239372, 1445925, 2231772, 2623556, 1839373, 1839373, 1432312, 2282986, 2282986, 2282986, 1839373, 2282986, 2282986, 2282986, 1839373, 2468396, 3509716, 2918200, 2896914, 2623589, 2151010]⟩,
⟨46734,86805570601,13826479814,0,0,0,0,[101170871, 101170871, 101170871, 101170871, 101170871, 101170871, 92347771, 92347771, 154576212, 154576212, 133343160, 75134507, 75134507, 75134507, 141095670, 75134507, 75134507, 75134507, 141095670, 70140017, 87251424, 103628210, 103628244, 143934477, 172035335],[3914020, 3914020, 3914020, 3914020, 3914020, 3914020, 4306606, 4306606, 2496396, 2496396, 2922449, 5333889, 5333889, 5333889, 2752095, 5333889, 5333889, 5333889, 2752095, 5727838, 4564177, 3810075, 3810073, 2689715, 2212690]⟩,
⟨44896,86805570601,12655936855,0,0,0,0,[101170871, 101170871, 101170871, 101170871, 101170871, 101170871, 92347771, 92347771, 154576212, 154576212, 133343160, 75134507, 75134507, 75134507, 141095670, 75134507, 75134507, 75134507, 141095670, 70140017, 85502009, 103628210, 103628244, 143723418, 172035335],[3914020, 3914020, 3914020, 3914020, 3914020, 3914020, 4306606, 4306606, 2496396, 2496396, 2922449, 5333889, 5333889, 5333889, 2752095, 5333889, 5333889, 5333889, 2752095, 5727838, 4665744, 3810075, 3810073, 2694353, 2212690]⟩,
⟨63666,94233424410,25295468734,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80404005, 80404005, 115173298, 146945235, 137495338, 91123320, 91123320, 91123320, 138407172, 91123320, 91123320, 91123320, 129133695, 91123320, 61078662, 108812017, 113382364, 140776854, 172919897],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4969142, 4969142, 3406077, 2623556, 2831209, 4368490, 4368490, 4368490, 2811172, 4368490, 4368490, 4368490, 3014949, 4368490, 6609656, 3627401, 3468388, 2759101, 2202000]⟩]
private theorem success : checkAll pk1_26_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_18_0 lg mn ≤ 97605260548791153 := by decide +kernel
theorem cert : Cert pk1_26_18_18_0 ![5000000000000,1490000000000,0,0] 97605260548791153 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_18_0 97605260548791153 ≤ 99951114751647707 := by decide +kernel
end pk1_26_18_18_0_v

namespace pk1_26_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,76017124713,0,377785064],
![0,0,0,0],
![271335787113,0,8483106862,0],
![0,0,0,0],
![749631130062,0,0,721032658],
![16307233770,67805625834,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8830266344,0,256906700],
![0,0,0,0],
![0,434782091811,75732834152,343819760],
![6641432255112,0,0,1358514744],
![0,0,0,0],
![40299213726966,714491590862,60183893502,0],
![38408058643611,239518410913,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572882,94237636832,25295857086,487250842]
  | some i => match i.val with
    | 1 => ![379917954010,87246488218,15785366825,451680044]
    | 3 => ![375235376144,87246488218,15785366825,457173516]
    | 4 => ![375235376144,87246488218,15785366825,457173516]
    | 5 => ![730001697736,91054210535,15785366825,676522485]
    | 7 => ![1092359262087,86794047178,15984582390,610240495]
    | 9 => ![739738195821,86782005142,18059091140,665438740]
    | 10 => ![1141182072092,86970036791,16109619895,605150120]
    | 12 => ![759521629992,113572091023,15785366825,662194528]
    | 13 => ![825490854821,88999924873,23156171925,581298395]
    | 15 => ![2567670802821,93125152120,19607454870,500995564]
    | 16 => ![3050612510821,171490010226,45629953670,194839441]
    | 17 => ![2035882424068,86794047178,15984582390,610240495]
    | 18 => ![1964987574782,86794047178,15984582390,610240495]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,87245487202,15784358392,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 154576212, 154576212, 113471765, 75134507, 75134507, 75134507, 114383598, 75134507, 75134507, 75134507, 114383598, 70140017, 50477132, 103628210, 103628226, 145831568, 177983010],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2496396, 2496396, 3465277, 5333889, 5333889, 5333889, 3433552, 5333889, 5333889, 5333889, 3433552, 5727838, 8038519, 3810075, 3810074, 2648028, 2140808]⟩,
⟨50956,87245487202,15784358392,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 154576212, 154576212, 113209938, 75134507, 75134507, 75134507, 114121771, 75134507, 75134507, 75134507, 114121771, 70140017, 50361588, 103628210, 103628226, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2496396, 2496396, 3474387, 5333889, 5333889, 5333889, 3442662, 5333889, 5333889, 5333889, 3442662, 5727838, 8056736, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,87245487202,15784358392,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 154576212, 154576212, 113209938, 75134507, 75134507, 75134507, 114121771, 75134507, 75134507, 75134507, 114121771, 70140017, 50361588, 103628210, 103628226, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2496396, 2496396, 3474387, 5333889, 5333889, 5333889, 3442662, 5333889, 5333889, 5333889, 3442662, 5727838, 8056736, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,91053430192,15784351136,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 154576212, 154576212, 123794333, 75134507, 75134507, 75134507, 124706166, 75134507, 75134507, 75134507, 115173298, 70140017, 55032450, 103628210, 103628226, 146381146, 177983010],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2496396, 2496396, 3164541, 5333889, 5333889, 5333889, 3138995, 5333889, 5333889, 5333889, 3406077, 5727838, 7356239, 3810075, 3810074, 2635951, 2140808]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 86967597, 86967597, 155845103, 155845103, 134437753, 75751274, 75751274, 75751274, 142253901, 75751274, 75751274, 75751274, 142253901, 70715785, 63973810, 103834651, 103834667, 147459880, 178204361],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4578522, 4578522, 2475251, 2475251, 2898397, 5291197, 5291197, 5291197, 2726644, 5291197, 5291197, 5291197, 2726644, 5681975, 6303637, 3801342, 3801342, 2614980, 2138133]⟩,
⟨53259,86781172584,18058066920,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 169058535, 169058535, 124338753, 82173902, 82173902, 82173902, 125250586, 82173902, 82173902, 82173902, 125250586, 76711475, 55272701, 103936881, 105984417, 146410131, 178388362],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2255067, 2255067, 3149288, 4863810, 4863810, 4863810, 3123742, 4863810, 4863810, 4863810, 3123742, 5224733, 7321924, 3797018, 3725779, 2635314, 2135909]⟩,
⟨49792,86969249396,16108606267,0,0,0,0,[102579162, 102579162, 102579162, 102579162, 102579162, 102579162, 89697566, 89697566, 146945235, 156641519, 135124771, 76138387, 76138387, 76138387, 142980862, 76138387, 76138387, 76138387, 142980862, 71077164, 65178537, 103964224, 103964239, 147605225, 178343291],[3854450, 3854450, 3854450, 3854450, 3854450, 3854450, 4440548, 4440548, 2623556, 2461980, 2883300, 5264402, 5264402, 5264402, 2710670, 5264402, 5264402, 5264402, 2710670, 5653189, 6179877, 3796067, 3796066, 2612558, 2136454]⟩,
⟨56174,113571310680,15784314712,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 154576212, 154576212, 125444967, 75134507, 75134507, 75134507, 126356800, 75134507, 75134507, 75134507, 126356800, 70140017, 55343019, 103628210, 103628226, 146469026, 177983010],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 2496396, 2496396, 3118296, 5333889, 5333889, 5333889, 3092749, 5333889, 5333889, 5333889, 3092749, 5727838, 7311880, 3810075, 3810074, 2634020, 2140808]⟩,
⟨60565,88999144530,23155108259,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 201524016, 201524016, 129133695, 85618253, 85618253, 85618253, 129133695, 85618253, 85618253, 85618253, 129133695, 85618253, 57388694, 107027194, 111266366, 146665416, 178563011],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 1856297, 1856297, 3014949, 4658826, 4658826, 4658826, 3014949, 4658826, 4658826, 4658826, 3014949, 4658826, 7048537, 3689499, 3542008, 2629705, 2133798]⟩,
⟨42118,93124370841,9100677545,0,0,0,0,[122848159, 122848159, 122848159, 122848159, 122848159, 122848159, 113996723, 113996723, 170456466, 178920722, 154343644, 86967597, 86967597, 86967597, 163317112, 86967597, 86967597, 86967597, 163317112, 81186514, 100377884, 107588923, 107588939, 151851864, 182111239],[3191050, 3191050, 3191050, 3191050, 3191050, 3191050, 3447013, 3447013, 2231772, 2129475, 2500271, 4578522, 4578522, 4578522, 2350740, 4578522, 4578522, 4578522, 2350740, 4922573, 3947564, 3669955, 3669954, 2541793, 2090915]⟩,
⟨0,171489223354,0,0,0,0,0,[290636597, 290636597, 290636597, 290636597, 290636597, 290636597, 170456466, 196465090, 170456466, 202924353, 250671239, 167532610, 167532610, 167532610, 250671239, 167532610, 167532610, 167532610, 202924353, 156396049, 112294720, 133585028, 134555259, 153289576, 183094827],[1241011, 1241011, 1241011, 1241011, 1241011, 1241011, 2231772, 1917438, 2231772, 1839373, 1445925, 2280494, 2280494, 2280494, 1445925, 2280494, 2280494, 2280494, 1839373, 2466071, 3506229, 2917135, 2895815, 2517836, 2079028]⟩,
⟨46734,86793243373,13829137019,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933512, 92933512, 155845103, 155845103, 134437753, 75751274, 75751274, 75751274, 142253901, 75751274, 75751274, 75751274, 142253901, 70715785, 87255732, 103834651, 103834667, 150268737, 178204361],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277002, 4277002, 2475251, 2475251, 2898397, 5291197, 5291197, 5291197, 2726644, 5291197, 5291197, 5291197, 2726644, 5681975, 4563960, 3801342, 3801342, 2568174, 2138133]⟩,
⟨44896,86793243373,12658581164,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933512, 92933512, 155845103, 155845103, 134437753, 75751274, 75751274, 75751274, 142253901, 75751274, 75751274, 75751274, 129133695, 70715785, 85506364, 103834651, 103834667, 150057684, 178204361],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277002, 4277002, 2475251, 2475251, 2898397, 5291197, 5291197, 5291197, 2726644, 5291197, 5291197, 5291197, 3014949, 5681975, 4665485, 3801342, 3801342, 2571691, 2138133]⟩,
⟨63666,94236856489,25294765864,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80404005, 80404005, 170456466, 170456466, 137495338, 91123320, 91123320, 91123320, 138407172, 91123320, 91123320, 91123320, 138407172, 91123320, 61078662, 108812017, 113483656, 147110594, 178867572],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4969142, 4969142, 2231772, 2231772, 2831209, 4368490, 4368490, 4368490, 2811172, 4368490, 4368490, 4368490, 2811172, 4368490, 6609656, 3627401, 3464863, 2620801, 2130117]⟩]
private theorem success : checkAll pk1_26_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_2_0 lg mn ≤ 99507125621826328 := by decide +kernel
theorem cert : Cert pk1_26_18_2_0 ![5000000000000,1490000000000,0,0] 99507125621826328 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_2_0 99507125621826328 ≤ 101852979824682882 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,76436710541,0,377785064],
![0,0,0,0],
![99007010445,0,5303543851,979211295],
![0,0,0,0],
![0,0,0,0],
![0,15175282492,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6006890537,0,0],
![0,0,0,298407301],
![471790085390,496353274346,3560205904,834381225],
![5790673600103,0,62530115694,1142632938],
![0,0,0,0],
![41616449437086,947892538390,57733175032,0],
![38408058643611,0,15178876524,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572881,94188042413,25306015270,487251663]
  | some i => match i.val with
    | 1 => ![379917954009,86826902389,15879283925,451680044]
    | 3 => ![375235368612,86826902389,15879283925,457173631]
    | 4 => ![375235368612,86826902389,15879283925,457173631]
    | 5 => ![730001711773,90624481071,15879283925,660524520]
    | 7 => ![1117473888475,86670972235,16011597617,613800270]
    | 9 => ![739738195820,85736860629,18287489716,652005347]
    | 10 => ![1148291758332,86975248736,16108504295,604999033]
    | 12 => ![759521634242,113118453424,15879283985,634723819]
    | 13 => ![825490861578,88593638305,23243129265,581298395]
    | 15 => ![2583732885820,90514563523,19968454115,534754803]
    | 16 => ![3067122885232,170701700624,45449734070,227010939]
    | 17 => ![2034718459861,86826902389,15879283985,625817808]
    | 18 => ![1963831036651,86826902389,15879283985,625817808]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,86825901374,15878275903,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 134922419, 134922419, 61919544, 65581457, 65581457, 65581457, 61919544, 65581457, 65581457, 65581457, 61919544, 61221996, 38966569, 87962293, 90438424, 145831568, 177983010],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2887747, 2887747, 6514670, 6138739, 6138739, 6138739, 6514670, 6138739, 6138739, 6138739, 6514670, 6593121, 10470719, 4528250, 4403105, 2648028, 2140808]⟩,
⟨50956,86825901374,15878275903,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 134922419, 134922419, 61657717, 65581457, 65581457, 65581457, 61657717, 65581457, 65581457, 65581457, 61657717, 61221996, 38851026, 87906405, 90438424, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2887747, 2887747, 6542854, 6138739, 6138739, 6138739, 6542854, 6138739, 6138739, 6138739, 6542854, 6593121, 10503302, 4531074, 4403105, 2648334, 2140808]⟩,
⟨50956,86825901374,15878275903,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 134922419, 134922419, 61657717, 65581457, 65581457, 65581457, 61657717, 65581457, 65581457, 65581457, 61657717, 61221996, 38851026, 87906405, 90438424, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2887747, 2887747, 6542854, 6138739, 6138739, 6138739, 6542854, 6138739, 6138739, 6138739, 6542854, 6593121, 10503302, 4531074, 4403105, 2648334, 2140808]⟩,
⟨51339,90623700728,15878268647,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 134922419, 134922419, 72242112, 65581457, 65581457, 65581457, 72242112, 65581457, 65581457, 65581457, 72242112, 61221996, 43521887, 90165683, 90438424, 146381146, 177983010],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2887747, 2887747, 5560393, 6138739, 6138739, 6138739, 5560393, 6138739, 6138739, 6138739, 5560393, 6593121, 9355527, 4416889, 4403105, 2635951, 2140808]⟩,
⟨50434,86670175685,16010587411,0,0,0,0,[101276559, 101276559, 101276559, 101276559, 101276559, 101276559, 88371904, 88371904, 135765181, 135765181, 93907970, 65991097, 65991097, 65991097, 93907970, 65991097, 65991097, 65991097, 93907970, 61604405, 53082964, 90575521, 90575537, 147534646, 178130025],[3909550, 3909550, 3909550, 3909550, 3909550, 3909550, 4507548, 4507548, 2869228, 2869228, 4227753, 6101533, 6101533, 6101533, 4227753, 6101533, 6101533, 6101533, 4227753, 6549005, 7634688, 4396176, 4396175, 2613734, 2139031]⟩,
⟨53259,85735866873,18286465547,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 150261310, 150261310, 72786532, 73037202, 73037202, 73037202, 72786532, 73037202, 73037202, 73037202, 72786532, 68182128, 43762138, 90281891, 92933974, 146410131, 178388362],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2568298, 2568298, 5517027, 5497060, 5497060, 5497060, 5517027, 5497060, 5497060, 5497060, 5517027, 5902529, 9301634, 4411016, 4276979, 2635314, 2135909]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 90095113, 90095113, 136382421, 136382421, 95631179, 66291117, 66291117, 66291117, 95631179, 66291117, 66291117, 66291117, 95631179, 61884482, 53843411, 90675943, 90675958, 147626390, 178237699],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4420456, 4420456, 2855664, 2855664, 4148350, 6074283, 6074283, 6074283, 4148350, 6074283, 6074283, 6074283, 4148350, 6518272, 7526072, 4391101, 4391100, 2612205, 2137730]⟩,
⟨56174,113117673081,15878232224,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 134922419, 134922419, 73892747, 65581457, 65581457, 65581457, 73892747, 65581457, 65581457, 65581457, 73892747, 61221996, 44250307, 90438409, 90438424, 146469026, 177983010],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 2887747, 2887747, 5428910, 6138739, 6138739, 6138739, 5428910, 6138739, 6138739, 6138739, 5428910, 6593121, 9197781, 4403106, 4403105, 2634020, 2140808]⟩,
⟨60565,88592857962,23242065880,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 179259316, 170456466, 77581475, 82518562, 82518562, 82518562, 77581475, 82518562, 82518562, 82518562, 77581475, 82504786, 45878132, 91305389, 98069352, 146665416, 178563011],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 2125383, 2231772, 5164513, 4843298, 4843298, 4843298, 5164513, 4843298, 4843298, 4843298, 5164513, 4844118, 8862505, 4359288, 4045215, 2629705, 2133798]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116095557, 116095557, 160968088, 160968088, 138857031, 78241426, 78241426, 78241426, 146930114, 78241426, 78241426, 78241426, 129133695, 73040406, 89263662, 94675891, 94675906, 151899681, 182143952],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3380238, 3380238, 2389883, 2389883, 2801287, 5118833, 5118833, 5118833, 2623888, 5118833, 5118833, 5118833, 3014949, 5496804, 4462478, 4188942, 4188941, 2540997, 2090520]⟩,
⟨0,170700915345,0,0,0,0,0,[250671239, 289112751, 289112751, 289112751, 289112751, 250671239, 197388287, 197388287, 170456466, 202924353, 202924353, 157130837, 157130837, 157130837, 170456466, 157130837, 157130837, 157130837, 202924353, 146685724, 101191561, 118060283, 121081378, 153338727, 183128453],[1445925, 1248824, 1248824, 1248824, 1248824, 1445925, 1906281, 1906281, 2231772, 1839373, 1839373, 2453826, 2453826, 2453826, 2231772, 2453826, 2453826, 2453826, 1839373, 2629259, 3913145, 3325192, 3240550, 2517017, 2078621]⟩,
⟨46734,86825901374,13822097398,0,0,0,0,[99466992, 101141885, 101141885, 101141885, 101141885, 101141885, 92321313, 92321313, 134922419, 134922419, 116389064, 65581457, 65581457, 65581457, 123155870, 65581457, 65581457, 65581457, 115173298, 61221996, 75716448, 90438409, 90438424, 150265272, 177983010],[3986095, 3915247, 3915247, 3915247, 3915247, 3915247, 4307943, 4307943, 2887747, 2887747, 3372015, 6138739, 6138739, 6138739, 3182429, 6138739, 6138739, 6138739, 3406077, 6593121, 5293608, 4403106, 4403105, 2568232, 2140808]⟩,
⟨44896,86825901374,12651575710,0,0,0,0,[101141885, 99466992, 101141885, 101141885, 101141885, 101141885, 92321313, 92321313, 134922419, 134922419, 116389064, 65581457, 65581457, 65581457, 123155870, 65581457, 65581457, 65581457, 123155870, 61221996, 73967260, 90438409, 90438424, 150054241, 177983010],[3915247, 3986095, 3915247, 3915247, 3915247, 3915247, 4307943, 4307943, 2887747, 2887747, 3372015, 6138739, 6138739, 6138739, 3182429, 6138739, 6138739, 6138739, 3182429, 6593121, 5422975, 4403106, 4403105, 2571749, 2140808]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80407052, 80407052, 129133695, 146945235, 85943118, 91412319, 91412319, 91412319, 85943118, 91412319, 91412319, 91412319, 85943118, 88466883, 49568099, 93090212, 100207058, 147110594, 178867572],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4968961, 4968961, 3014949, 2623556, 4639492, 4353884, 4353884, 4353884, 4639492, 4353884, 4353884, 4353884, 4639492, 4502748, 8190653, 4269083, 3954790, 2620801, 2130117]⟩]
private theorem success : checkAll pk1_26_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_10_0 lg mn ≤ 96476682464754934 := by decide +kernel
theorem cert : Cert pk1_26_26_10_0 ![5000000000000,1490000000000,0,0] 96476682464754934 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_10_0 96476682464754934 ≤ 98822536667611488 := by decide +kernel
end pk1_26_26_10_0_v

namespace pk1_26_26_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,76123113232,0,378114912],
![0,0,0,832390553],
![201229657102,0,7039091724,0],
![0,0,0,0],
![379607044931,0,0,0],
![0,45110103344,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7585453675,0,273062509],
![105033525016,228026712224,3005316086,771174782],
![6386292467793,231447418502,67161813476,1099828307],
![0,0,0,0],
![38778190834782,738791860446,61816981911,0],
![37615316822010,230460374469,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572881,94188042413,25306014861,487250842]
  | some i => match i.val with
    | 1 => ![379917954009,87140419428,15809090220,451680044]
    | 3 => ![375235368612,87140419428,15809090220,457173505]
    | 4 => ![375235368612,87140419428,15809090220,457173505]
    | 5 => ![730001695201,90945659706,15809090220,660524520]
    | 7 => ![1107365037244,86794093123,15984582241,610241013]
    | 9 => ![739738195821,86535064933,18113047756,651675499]
    | 10 => ![1143008100030,86975248736,16108504257,604999133]
    | 12 => ![759521633382,113457500933,15809090220,634700689]
    | 13 => ![825490861578,88897295782,23178137682,581298395]
    | 15 => ![2562096488041,93656686514,19532504103,494122104]
    | 16 => ![2810527977320,181544587508,48539049422,227010939]
    | 17 => ![2035023576048,86794093123,15984582270,610241013]
    | 18 => ![1964143804678,86794093123,15984582270,610241013]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,87139498682,15808082210,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 145529771, 145529771, 88861486, 70737335, 70737335, 70737335, 88861486, 70737335, 70737335, 70737335, 88861486, 66035142, 41806058, 96388836, 96388870, 139497828, 172035335],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2654660, 2654660, 4482804, 5680258, 5680258, 5680258, 4482804, 5680258, 5680258, 5680258, 4482804, 6097532, 9747562, 4116301, 4116300, 2787206, 2212690]⟩,
⟨50956,87139498682,15808082210,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 145529771, 145529771, 88599659, 70737335, 70737335, 70737335, 88599659, 70737335, 70737335, 70737335, 88599659, 66035142, 41690515, 96388836, 96388870, 139483888, 172035335],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2654660, 2654660, 4496037, 5680258, 5680258, 5680258, 4496037, 5680258, 5680258, 5680258, 4496037, 6097532, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,87139498682,15808082210,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 145529771, 145529771, 88599659, 70737335, 70737335, 70737335, 88599659, 70737335, 70737335, 70737335, 88599659, 66035142, 41690515, 96388836, 96388870, 139483888, 172035335],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2654660, 2654660, 4496037, 5680258, 5680258, 5680258, 4496037, 5680258, 5680258, 5680258, 4496037, 6097532, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,90944879363,15808074954,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 145529771, 145529771, 99184054, 70737335, 70737335, 70737335, 99184054, 70737335, 70737335, 70737335, 99184054, 66035142, 46361376, 96388836, 96388870, 140047406, 172035335],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2654660, 2654660, 3998063, 5680258, 5680258, 5680258, 3998063, 5680258, 5680258, 5680258, 3998063, 6097532, 8770918, 4116301, 4116300, 2775130, 2212690]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 87806657, 87806657, 146647554, 146647554, 120284666, 71280654, 71280654, 71280654, 120284666, 71280654, 71280654, 71280654, 120284666, 66542344, 55673012, 96570693, 96570727, 141170812, 172230326],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4536116, 4536116, 2630097, 2630097, 3262872, 5636979, 5636979, 5636979, 3262872, 5636979, 5636979, 5636979, 3262872, 6051465, 7269400, 4108609, 4108607, 2750444, 2210334]⟩,
⟨53259,86534230491,18112023609,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 160204659, 160204659, 99728474, 77870330, 77870330, 77870330, 99728474, 77870330, 77870330, 77870330, 99728474, 72693979, 46601627, 98764322, 98776391, 140076391, 172440687],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2402605, 2402605, 3975034, 5144519, 5144519, 5144519, 3975034, 5144519, 5144519, 5144519, 3975034, 5524400, 8725384, 4015818, 4015307, 2774493, 2207791]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 89799672, 89799672, 147436866, 147436866, 122277680, 71664313, 71664313, 71664313, 122277680, 71664313, 71664313, 71664313, 122277680, 66900500, 56552523, 96699109, 96699144, 141276921, 172368017],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4435388, 4435388, 2615364, 2615364, 3207033, 5606419, 5606419, 5606419, 3207033, 5606419, 5606419, 5606419, 3207033, 6018935, 7156179, 4103177, 4103175, 2748112, 2208669]⟩,
⟨56174,113456720590,15808038531,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 145529771, 145529771, 100834689, 70737335, 70737335, 70737335, 100834689, 70737335, 70737335, 70737335, 100834689, 66035142, 47089796, 96388836, 96388870, 140135286, 172035335],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 2654660, 2654660, 3928241, 5680258, 5680258, 5680258, 3928241, 5680258, 5680258, 5680258, 3928241, 6097532, 8632863, 4116301, 4116300, 2773199, 2212690]⟩,
⟨60565,88896515439,23177073990,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 192466377, 170456466, 104523417, 83450749, 83450749, 83450749, 104523417, 83450749, 83450749, 83450749, 104523417, 83450749, 48717621, 99787820, 104025189, 140331676, 172615336],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 1965766, 2231772, 3776611, 4787821, 4787821, 4787821, 3776611, 4787821, 4787821, 4787821, 3776611, 4787821, 8337981, 3972524, 3793945, 2768883, 2205680]⟩,
⟨42118,93655901291,8985375735,0,0,0,0,[124410801, 124410801, 124410801, 124410801, 124410801, 124410801, 113560963, 113560963, 169245780, 169245780, 145997678, 82264931, 82264931, 82264931, 154485915, 82264931, 82264931, 82264931, 129133695, 76796453, 91569259, 100247296, 100247330, 145501530, 176152211],[3147270, 3147270, 3147270, 3147270, 3147270, 3147270, 3462174, 3462174, 2251947, 2251947, 2644378, 4858393, 4858393, 4858393, 2497900, 4858393, 4858393, 4858393, 3014949, 5218851, 4345952, 3953088, 3953086, 2655280, 2162935]⟩,
⟨0,181543807165,0,0,0,0,0,[309165869, 309165869, 250671239, 309165869, 250671239, 250671239, 170456466, 183040550, 202924353, 202924353, 215518559, 172068478, 172068478, 172068478, 215518559, 172068478, 172068478, 172068478, 146945235, 160630400, 97699438, 123480137, 130305926, 146241107, 176658181],[1146006, 1146006, 1445925, 1146006, 1445925, 1445925, 2231772, 2079684, 1839373, 1839373, 1735593, 2212290, 2212290, 2212290, 1735593, 2212290, 2212290, 2212290, 2623556, 2395511, 4060863, 3173344, 2989190, 2639029, 2156820]⟩,
⟨46734,86793243373,13829137019,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933512, 92933512, 146647554, 146647554, 126503604, 71280654, 71280654, 71280654, 133858464, 71280654, 71280654, 71280654, 133858464, 66542344, 78563466, 96570693, 96570727, 143932440, 172230326],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277002, 4277002, 2630097, 2630097, 3088636, 5636979, 5636979, 5636979, 2911126, 5636979, 5636979, 5636979, 2911126, 6051465, 5096542, 4108609, 4108607, 2689760, 2210334]⟩,
⟨44896,86793243373,12658581164,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933512, 92933512, 146647554, 146647554, 126503604, 71280654, 71280654, 71280654, 133858464, 71280654, 71280654, 71280654, 133858464, 66542344, 76814471, 96570693, 96570727, 143721432, 172230326],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277002, 4277002, 2630097, 2630097, 3088636, 5636979, 5636979, 5636979, 2911126, 5636979, 5636979, 5636979, 2911126, 6051465, 5217604, 4108609, 4108607, 2694396, 2210334]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80407052, 80407052, 129133695, 129133695, 112885060, 90126625, 90126625, 90126625, 112885060, 90126625, 90126625, 90126625, 112885060, 90126625, 52407588, 101572643, 106230243, 140776854, 172919897],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4968961, 4968961, 3014949, 3014949, 3485690, 4418863, 4418863, 4418863, 3485690, 4418863, 4418863, 4418863, 3485690, 4418863, 7734155, 3897025, 3717226, 2759101, 2202000]⟩]
private theorem success : checkAll pk1_26_26_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_18_0 lg mn ≤ 96183140742678445 := by decide +kernel
theorem cert : Cert pk1_26_26_18_0 ![5000000000000,1490000000000,0,0] 96183140742678445 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_18_0 96183140742678445 ≤ 98528994945534999 := by decide +kernel
end pk1_26_26_18_0_v

namespace pk1_26_26_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![294419494587,0,0,508323426],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![413849387114,56875872979,0,234638321],
![0,0,0,0],
![21708805699,0,8159021742,0],
![0,0,0,0],
![0,0,0,33403484],
![0,22138693885,0,811022159],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,255147911],
![0,5960530594,0,0],
![469263664192,285876829408,64712152232,1092859085],
![5790673600103,210579925510,0,1113764992],
![39488882833686,0,0,0],
![0,964236067510,68888780410,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162022726,110919896237,28942583722,396754786]
  | some i => match i.val with
    | 1 => ![379917954009,99366998620,13072339239,451680044]
    | 3 => ![375235373065,99367017955,13072339239,457173630]
    | 4 => ![375235373065,99367017955,13072339239,457173630]
    | 5 => ![1059475067643,96882696529,16262973264,635391905]
    | 7 => ![1229270878467,97554212014,16962410925,584742483]
    | 9 => ![1068396945196,96833641424,16399923649,624482871]
    | 10 => ![1390513567196,97964581339,17282714334,562571440]
    | 12 => ![1083368517196,109493638151,16629736825,607769476]
    | 13 => ![1184514026196,99161309408,20981328208,531950939]
    | 15 => ![4407039237876,98153980982,17430553299,557427644]
    | 16 => ![5050280779295,193589719619,60243495294,227010939]
    | 17 => ![3579021549999,96932524446,16477160675,618330645]
    | 18 => ![3477766406901,96841556150,16246908424,636671759]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99366206914,13071331022,127574842,3058623,88188923,4516796,[65930521, 65930521, 65930521, 65930521, 65930521, 65930521, 60846944, 60846944, 108515405, 108515405, 62060811, 65731714, 65731714, 65731714, 62060811, 65731714, 65731714, 65731714, 62060811, 61362265, 38966569, 87962293, 89060582, 139497828, 172035335],[6107034, 6107034, 6107034, 6107034, 6107034, 6107034, 6636388, 6636388, 3637720, 3637720, 6500158, 6125091, 6125091, 6125091, 6500158, 6125091, 6125091, 6125091, 6500158, 6576939, 10470719, 4528250, 4472742, 2787206, 2212690]⟩,
⟨50956,99366206914,13071331022,126002473,3102676,87101988,4571730,[65472708, 65472708, 65472708, 65472708, 65472708, 65472708, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 87906405, 89060582, 139483888, 172035335],[6149657, 6149657, 6149657, 6149657, 6149657, 6149657, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 4531074, 4472742, 2787512, 2212690]⟩,
⟨50956,99366206914,13071331022,126002473,3102676,87101988,4571730,[65472708, 65472708, 65472708, 65472708, 65472708, 65472708, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 87906405, 89060582, 139483888, 172035335],[6149657, 6149657, 6149657, 6149657, 6149657, 6149657, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 4531074, 4472742, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82382265, 82382265, 146170634, 146170634, 83596133, 75609838, 75609838, 75609838, 83596133, 75609838, 75609838, 75609838, 83596133, 70583751, 48470041, 92366904, 92366938, 140644378, 172829266],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4851410, 4851410, 2640577, 2640577, 4779169, 5300987, 5300987, 5300987, 4779169, 5300987, 5300987, 5300987, 4779169, 5692492, 8380869, 4305639, 4305637, 2762012, 2203095]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91876551, 91876551, 160009056, 160009056, 93090419, 77775279, 77775279, 77775279, 93090419, 77775279, 77775279, 77775279, 93090419, 72605246, 52659840, 93091710, 93091744, 141149858, 173175082],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4330421, 4330421, 2405865, 2405865, 4269072, 5151099, 5151099, 5151099, 4269072, 5151099, 5151099, 5151099, 4269072, 5531468, 7695123, 4269007, 4269005, 2750904, 2198916]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82881137, 82881137, 147042928, 147042928, 84095004, 76033833, 76033833, 76033833, 84095004, 76033833, 76033833, 76033833, 84095004, 70979560, 48690192, 92508821, 92508856, 140670938, 172847437],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4821720, 4821720, 2621928, 2621928, 4749479, 5271639, 5271639, 5271639, 4749479, 5271639, 5271639, 5271639, 4749479, 5660963, 8342732, 4298466, 4298465, 2761428, 2202875]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 162049205, 162049205, 102106446, 78766930, 78766930, 78766930, 102106446, 78766930, 78766930, 78766930, 102106446, 73530978, 56638586, 93423630, 93423665, 141629875, 173503479],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2371868, 2371868, 3874446, 5082458, 5082458, 5082458, 3874446, 5082458, 5082458, 5082458, 3874446, 5457727, 7145100, 4252231, 4252230, 2740356, 2194947]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83718284, 83718284, 148506708, 148506708, 84932152, 76745329, 76745329, 76745329, 84932152, 76745329, 76745329, 76745329, 84932152, 71643761, 49059622, 92746970, 92747004, 140715508, 172877929],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4771899, 4771899, 2597536, 2597536, 4699658, 5222390, 5222390, 5222390, 4699658, 5222390, 5222390, 5222390, 4699658, 5608056, 8278736, 4286430, 4286428, 2760449, 2202507]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89373919, 89373919, 158395775, 158395775, 90587787, 90217748, 90217748, 90217748, 90587787, 90217748, 90217748, 90217748, 90587787, 84220615, 51555437, 94051480, 97256425, 141016617, 173083928],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4456906, 4456906, 2432748, 2432748, 4395556, 4414258, 4414258, 4414258, 4395556, 4414258, 4414258, 4414258, 4395556, 4742004, 7868509, 4220500, 4079602, 2753832, 2200017]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340320, 101340320, 162990856, 162990856, 140601960, 79224637, 79224637, 79224637, 148776493, 79224637, 79224637, 79224637, 146945235, 73958259, 131072916, 93576831, 93576866, 150610036, 176877795],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906853, 3906853, 2356177, 2356177, 2762944, 5050776, 5050776, 5050776, 2593041, 5050776, 5050776, 5050776, 2623556, 5423692, 2972336, 4244489, 4244487, 2562487, 2154165]⟩,
⟨0,193588933907,0,0,0,0,0,[250671239, 327800809, 327800809, 327800809, 327800809, 327800809, 170456466, 202924353, 202924353, 250671239, 306745636, 211772444, 211772444, 211772444, 146945235, 202924353, 211772444, 202924353, 146945235, 197695085, 146945235, 137942574, 137942609, 152524958, 180957180],[1445925, 1050459, 1050459, 1050459, 1050459, 1050459, 2231772, 1839373, 1839373, 1445925, 1158415, 1766462, 1766462, 1766462, 2623556, 1839373, 1766462, 1839373, 2623556, 1902573, 2623556, 2821381, 2821381, 2530577, 2104863]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 156918292, 156918292, 135363540, 76272957, 76272957, 76272957, 143233513, 76272957, 76272957, 76272957, 143233513, 71202789, 110641153, 92588860, 92588894, 148145037, 175818470],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2457368, 2457368, 2878053, 5255087, 5255087, 5255087, 2705118, 5255087, 5255087, 5255087, 2705118, 5643182, 3563761, 4294421, 4294419, 2603563, 2166968]⟩,
⟨44896,96840762362,10503291944,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 155451715, 155451715, 134098416, 75560101, 75560101, 75560101, 115173298, 75560101, 75560101, 75560101, 115173298, 70537319, 108142630, 92350256, 92350291, 147843602, 175562634],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2481807, 2481807, 2905853, 5304430, 5304430, 5304430, 3406077, 5304430, 5304430, 5304430, 3406077, 5696191, 3650690, 4306480, 4306478, 2608586, 2170060]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 110490453, 110490453, 146945235, 170456466, 111704320, 114865598, 114865598, 114865598, 111704320, 114865598, 114865598, 114865598, 111704320, 107230024, 60874098, 98558881, 105506431, 142140871, 173853068],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3569004, 3569004, 2623556, 2231772, 3526771, 3416782, 3416782, 3416782, 3526771, 3416782, 3416782, 3416782, 3526771, 3682442, 6633256, 4024508, 3742410, 2729128, 2190722]⟩]
private theorem success : checkAll pk1_26_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_24_0 lg mn ≤ 104017077081971022 := by decide +kernel
theorem cert : Cert pk1_26_26_24_0 ![5000000000000,1490000000000,0,0] 104017077081971022 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_24_0 104017077081971022 ≤ 106468986453964200 := by decide +kernel
end pk1_26_26_24_0_v

namespace pk1_26_26_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,76123113232,0,377808293],
![0,0,0,0],
![201229657102,0,7039091724,832697172],
![0,0,0,0],
![379607044931,0,0,0],
![0,45110103344,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7585453675,0,273062509],
![105033525017,459958897035,72086468418,771174782],
![6386292467792,0,0,1018640001],
![0,0,0,0],
![40905757438182,713255120798,49910264179,0],
![38408058643611,239518410913,15340286376,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572881,94453510777,25251647362,487250842]
  | some i => match i.val with
    | 1 => ![379917954009,87140499698,15809090467,451680044]
    | 3 => ![375235368612,87140499698,15809090467,457173505]
    | 4 => ![375235368612,87140499698,15809090467,457173505]
    | 5 => ![730001695201,90945659706,15809090467,660524520]
    | 7 => ![1114198541179,86794025072,15984582472,610240974]
    | 9 => ![739738195820,86050457938,18218968979,651982118]
    | 10 => ![1143008100029,86975248736,16108504437,604999094]
    | 12 => ![759521633382,113457500933,15809090467,634700689]
    | 13 => ![825490861577,88897295782,23178137362,581298395]
    | 15 => ![2584582639351,91668706482,19809825627,519829755]
    | 16 => ![2806773667951,180897091711,48484911494,227010939]
    | 17 => ![2039620394491,86794025072,15984582472,610240974]
    | 18 => ![1968659778961,86794025072,15984582472,610240974]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,87139498682,15808082210,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 145529771, 145529771, 88861486, 70737335, 70737335, 70737335, 88861486, 70737335, 70737335, 70737335, 88861486, 66035142, 41806058, 96444724, 98377804, 145831568, 177983010],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2654660, 2654660, 4482804, 5680258, 5680258, 5680258, 4482804, 5680258, 5680258, 5680258, 4482804, 6097532, 9747562, 4113937, 4032168, 2648028, 2140808]⟩,
⟨50956,87139498682,15808082210,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 145529771, 145529771, 88599659, 70737335, 70737335, 70737335, 88599659, 70737335, 70737335, 70737335, 88599659, 66035142, 41690515, 96388836, 98377804, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2654660, 2654660, 4496037, 5680258, 5680258, 5680258, 4496037, 5680258, 5680258, 5680258, 4496037, 6097532, 9775617, 4116301, 4032168, 2648334, 2140808]⟩,
⟨50956,87139498682,15808082210,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 145529771, 145529771, 88599659, 70737335, 70737335, 70737335, 88599659, 70737335, 70737335, 70737335, 88599659, 66035142, 41690515, 96388836, 98377804, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2654660, 2654660, 4496037, 5680258, 5680258, 5680258, 4496037, 5680258, 5680258, 5680258, 4496037, 6097532, 9775617, 4116301, 4032168, 2648334, 2140808]⟩,
⟨51339,90944879363,15808074954,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 145529771, 145529771, 99184054, 70737335, 70737335, 70737335, 99184054, 70737335, 70737335, 70737335, 99184054, 66035142, 46361376, 98377788, 98377804, 146381146, 177983010],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2654660, 2654660, 3998063, 5680258, 5680258, 5680258, 3998063, 5680258, 5680258, 5680258, 3998063, 6097532, 8770918, 4032168, 4032168, 2635951, 2140808]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 88188760, 88188760, 146647554, 146647554, 120666768, 71280654, 71280654, 71280654, 120666768, 71280654, 71280654, 71280654, 120666768, 66542344, 55841632, 98559645, 98559661, 147524895, 178178001],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4516804, 4516804, 2630097, 2630097, 3252166, 5636979, 5636979, 5636979, 3252166, 5636979, 5636979, 5636979, 3252166, 6051465, 7247693, 4024476, 4024475, 2613897, 2138451]⟩,
⟨53259,86049464181,18217944737,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 160879316, 160879316, 99728474, 78198260, 78198260, 78198260, 99728474, 78198260, 78198260, 78198260, 99728474, 73000109, 46601627, 98764322, 100875087, 146410131, 178388362],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2391363, 2391363, 3975034, 5121821, 5121821, 5121821, 3975034, 5121821, 5121821, 5121821, 3975034, 5500014, 8725384, 4015818, 3926532, 2635314, 2135909]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 89799672, 89799672, 147436866, 147436866, 122277680, 71664313, 71664313, 71664313, 122277680, 71664313, 71664313, 71664313, 122277680, 66900500, 56552523, 98688062, 98688077, 147610661, 178315692],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4435388, 4435388, 2615364, 2615364, 3207033, 5606419, 5606419, 5606419, 3207033, 5606419, 5606419, 5606419, 3207033, 6018935, 7156179, 4019044, 4019043, 2612468, 2136787]⟩,
⟨56174,113456720590,15808038531,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 145529771, 145529771, 100834689, 70737335, 70737335, 70737335, 100834689, 70737335, 70737335, 70737335, 100834689, 66035142, 47089796, 98377788, 98377804, 146469026, 177983010],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 2654660, 2654660, 3928241, 5680258, 5680258, 5680258, 3928241, 5680258, 5680258, 5680258, 3928241, 6097532, 8632863, 4032168, 4032168, 2634020, 2140808]⟩,
⟨60565,88896515439,23177073990,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 192466377, 192466377, 104523417, 83450749, 83450749, 83450749, 104523417, 83450749, 83450749, 83450749, 104523417, 83450749, 48717621, 99787820, 106014122, 146665416, 178563011],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 1965766, 1965766, 3776611, 4787821, 4787821, 4787821, 3776611, 4787821, 4787821, 4787821, 3776611, 4787821, 8337981, 3972524, 3724746, 2629705, 2133798]⟩,
⟨42118,91667924600,9416615961,0,0,0,0,[118566365, 118566365, 118566365, 118566365, 118566365, 118566365, 115173298, 115173298, 146945235, 171012161, 147521423, 83123512, 83123512, 83123512, 156098250, 83123512, 83123512, 83123512, 146945235, 77597961, 92124118, 102523628, 102523643, 151902211, 182145682],[3311013, 3311013, 3311013, 3311013, 3311013, 3311013, 3406077, 3406077, 2623556, 2225056, 2613955, 4807296, 4807296, 4807296, 2471033, 4807296, 4807296, 4807296, 2623556, 5163372, 4317909, 3856799, 3856798, 2540955, 2090499]⟩,
⟨0,180896305011,0,0,0,0,0,[308821042, 250671239, 250671239, 308821042, 308821042, 308821042, 182830617, 182830617, 170456466, 202924353, 215308626, 171900868, 171900868, 171900868, 202924353, 171900868, 171900868, 171900868, 215308626, 160473932, 97606795, 123435326, 132238758, 152563671, 182598210],[1147774, 1445925, 1445925, 1147774, 1147774, 1147774, 2082221, 2082221, 2231772, 1839373, 1737323, 2214315, 2214315, 2214315, 1839373, 2214315, 2214315, 2214315, 1737323, 2398118, 4064781, 3174600, 2946718, 2529932, 2085030]⟩,
⟨46734,86793243373,13829137019,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933512, 92933512, 146647554, 146647554, 126503604, 71280654, 71280654, 71280654, 133858464, 71280654, 71280654, 71280654, 133858464, 66542344, 78676894, 98559645, 98559661, 150279865, 178178001],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277002, 4277002, 2630097, 2630097, 3088636, 5636979, 5636979, 5636979, 2911126, 5636979, 5636979, 5636979, 2911126, 6051465, 5088690, 4024476, 4024475, 2567989, 2138451]⟩,
⟨44896,86793243373,12658581164,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933512, 92933512, 146647554, 146647554, 126503604, 71280654, 71280654, 71280654, 133858464, 71280654, 71280654, 71280654, 129133695, 66542344, 76925905, 98559645, 98559661, 150068616, 178178001],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277002, 4277002, 2630097, 2630097, 3088636, 5636979, 5636979, 5636979, 2911126, 5636979, 5636979, 5636979, 3014949, 6051465, 5209891, 4024476, 4024475, 2571509, 2138451]⟩,
⟨63666,94452730434,25250556140,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80407052, 80407052, 170456466, 170456466, 112885060, 90126625, 90126625, 90126625, 112885060, 90126625, 90126625, 90126625, 112885060, 90126625, 52407588, 101572643, 108162837, 147110594, 178867572],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4968961, 4968961, 2231772, 2231772, 3485690, 4418863, 4418863, 4418863, 3485690, 4418863, 4418863, 4418863, 3485690, 4418863, 7734155, 3897025, 3649987, 2620801, 2130117]⟩]
private theorem success : checkAll pk1_26_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_2_0 lg mn ≤ 98107416973457364 := by decide +kernel
theorem cert : Cert pk1_26_26_2_0 ![5000000000000,1490000000000,0,0] 98107416973457364 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_2_0 98107416973457364 ≤ 100453271176313918 := by decide +kernel
end pk1_26_26_2_0_v

namespace pk1_26_26_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![294419494587,0,0,508323426],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![413849387114,56875872979,0,234638321],
![0,0,0,0],
![21708805699,0,8159021742,0],
![0,22138693885,0,0],
![0,0,0,33403484],
![0,0,0,811022159],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,255147911],
![0,5960530594,0,0],
![469263664192,285876829408,64712152232,1092859085],
![5790673600102,210579925510,0,1113764992],
![41616449437086,0,0,0],
![0,708374127478,74241687910,0],
![38408058643610,239868003139,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162022727,110919896237,28942583722,396754786]
  | some i => match i.val with
    | 1 => ![379917954010,99366998620,13072339108,451680044]
    | 3 => ![375235373065,99367091040,13072339108,457173630]
    | 4 => ![375235373065,99367091040,13072339108,457173630]
    | 5 => ![1059475067643,96882776797,16262973575,635391905]
    | 7 => ![1229270878467,97554212014,16962410925,584742483]
    | 9 => ![1068396945197,96833721692,16399923480,624482871]
    | 10 => ![1390513567197,97964581339,17282714165,562571440]
    | 12 => ![1083368517197,109493638151,16629736825,607769476]
    | 13 => ![1184514026197,99161309408,20981328530,531950939]
    | 15 => ![4407039237877,98153980982,17430553146,557427644]
    | 16 => ![5609661346197,193589719619,60243495125,227010939]
    | 17 => ![3579021549999,96932524446,16477160675,618330645]
    | 18 => ![2932911317295,96841556150,16246908255,636671759]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99366206914,13071331022,127574842,3058623,88188923,4516796,[65930521, 65930521, 65930521, 65930521, 65930521, 65930521, 60846944, 60846944, 108515405, 108515405, 62060811, 65731714, 65731714, 65731714, 62060811, 65731714, 65731714, 65731714, 62060811, 61362265, 38966569, 87962293, 89060563, 145831568, 177983010],[6107034, 6107034, 6107034, 6107034, 6107034, 6107034, 6636388, 6636388, 3637720, 3637720, 6500158, 6125091, 6125091, 6125091, 6500158, 6125091, 6125091, 6125091, 6500158, 6576939, 10470719, 4528250, 4472743, 2648028, 2140808]⟩,
⟨50956,99366206914,13071331022,126002473,3102676,87101988,4571730,[65472708, 65472708, 65472708, 65472708, 65472708, 65472708, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 87906405, 89060563, 145817628, 177983010],[6149657, 6149657, 6149657, 6149657, 6149657, 6149657, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 4531074, 4472743, 2648334, 2140808]⟩,
⟨50956,99366206914,13071331022,126002473,3102676,87101988,4571730,[65472708, 65472708, 65472708, 65472708, 65472708, 65472708, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 87906405, 89060563, 145817628, 177983010],[6149657, 6149657, 6149657, 6149657, 6149657, 6149657, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 4531074, 4472743, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82382265, 82382265, 146170634, 146170634, 83596133, 75609838, 75609838, 75609838, 83596133, 75609838, 75609838, 75609838, 83596133, 70583751, 48470041, 92366904, 92366920, 146978118, 178776941],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4851410, 4851410, 2640577, 2640577, 4779169, 5300987, 5300987, 5300987, 4779169, 5300987, 5300987, 5300987, 4779169, 5692492, 8380869, 4305639, 4305638, 2623008, 2131213]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91876551, 91876551, 160009056, 160009056, 93090419, 77775279, 77775279, 77775279, 93090419, 77775279, 77775279, 77775279, 93090419, 72605246, 52659840, 93091710, 93091725, 147483598, 179122757],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4330421, 4330421, 2405865, 2405865, 4269072, 5151099, 5151099, 5151099, 4269072, 5151099, 5151099, 5151099, 4269072, 5531468, 7695123, 4269007, 4269006, 2614585, 2127033]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82881137, 82881137, 147042928, 147042928, 84095004, 76033833, 76033833, 76033833, 84095004, 76033833, 76033833, 76033833, 84095004, 70979560, 48690192, 92508821, 92508837, 147004678, 178795112],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4821720, 4821720, 2621928, 2621928, 4749479, 5271639, 5271639, 5271639, 4749479, 5271639, 5271639, 5271639, 4749479, 5660963, 8342732, 4298466, 4298465, 2622565, 2130993]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 162049205, 162049205, 102106446, 78766930, 78766930, 78766930, 102106446, 78766930, 78766930, 78766930, 102106446, 73530978, 56638586, 93423630, 93423646, 147963615, 179451154],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2371868, 2371868, 3874446, 5082458, 5082458, 5082458, 3874446, 5082458, 5082458, 5082458, 3874446, 5457727, 7145100, 4252231, 4252231, 2606586, 2123064]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83718284, 83718284, 148506708, 148506708, 84932152, 76745329, 76745329, 76745329, 84932152, 76745329, 76745329, 76745329, 84932152, 71643761, 49059622, 92746970, 92746985, 147049248, 178825604],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4771899, 4771899, 2597536, 2597536, 4699658, 5222390, 5222390, 5222390, 4699658, 5222390, 5222390, 5222390, 4699658, 5608056, 8278736, 4286430, 4286429, 2621823, 2130625]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89373919, 89373919, 158395775, 158395775, 90587787, 90217748, 90217748, 90217748, 90587787, 90217748, 90217748, 90217748, 90587787, 84220615, 51555437, 94051480, 97256407, 147350357, 179031603],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4456906, 4456906, 2432748, 2432748, 4395556, 4414258, 4414258, 4414258, 4395556, 4414258, 4414258, 4414258, 4395556, 4742004, 7868509, 4220500, 4079603, 2616805, 2128135]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340320, 101340320, 162990856, 162990856, 140601960, 79224637, 79224637, 79224637, 148776493, 79224637, 79224637, 79224637, 129133695, 73958259, 131072916, 93576831, 93576847, 156943776, 182825470],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906853, 3906853, 2356177, 2356177, 2762944, 5050776, 5050776, 5050776, 2593041, 5050776, 5050776, 5050776, 3014949, 5423692, 2972336, 4244489, 4244488, 2456943, 2082283]⟩,
⟨0,193588933907,0,0,0,0,0,[250671239, 327800809, 327800809, 327800809, 327800809, 250671239, 146945235, 250671239, 327800809, 327800809, 327800809, 211772444, 211772444, 211772444, 170456466, 211772444, 211772444, 211772444, 146945235, 197695085, 160748234, 137942574, 137942590, 160523967, 188044123],[1445925, 1050459, 1050459, 1050459, 1050459, 1445925, 2623556, 1445925, 1050459, 1050459, 1050459, 1766462, 1766462, 1766462, 2231772, 1766462, 1766462, 1766462, 2623556, 1902573, 2393547, 2821381, 2821381, 2397284, 2019212]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 156918292, 156918292, 135363540, 76272957, 76272957, 76272957, 143233513, 76272957, 76272957, 76272957, 143233513, 71202789, 110641153, 92588860, 92588875, 154478777, 181766145],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2457368, 2457368, 2878053, 5255087, 5255087, 5255087, 2705118, 5255087, 5255087, 5255087, 2705118, 5643182, 3563761, 4294421, 4294420, 2498019, 2095086]⟩,
⟨44896,96840762362,10503291944,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 155451715, 155451715, 134098416, 75560101, 75560101, 75560101, 141894835, 75560101, 75560101, 75560101, 129133695, 70537319, 94698049, 92350256, 92350272, 152555315, 181510309],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2481807, 2481807, 2905853, 5304430, 5304430, 5304430, 2734534, 5304430, 5304430, 5304430, 3014949, 5696191, 4187822, 4306480, 4306479, 2530071, 2098178]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 110490453, 110490453, 146945235, 146945235, 111704320, 114865598, 114865598, 114865598, 111704320, 114865598, 114865598, 114865598, 111704320, 107230024, 60874098, 98558881, 105506412, 148474611, 179800743],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3569004, 3569004, 2623556, 2623556, 3526771, 3416782, 3416782, 3416782, 3526771, 3416782, 3416782, 3416782, 3526771, 3682442, 6633256, 4024508, 3742410, 2598071, 2118839]⟩]
private theorem success : checkAll pk1_26_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_8_0 lg mn ≤ 105965668792182959 := by decide +kernel
theorem cert : Cert pk1_26_26_8_0 ![5000000000000,1490000000000,0,0] 105965668792182959 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_8_0 105965668792182959 ≤ 108417578164176137 := by decide +kernel
end pk1_26_26_8_0_v

namespace pk1_26_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![285350600171,0,0,522624081],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![422918281530,56438112434,0,230230164],
![0,0,0,0],
![500662854179,0,11342652871,0],
![0,0,0,0],
![460868251970,0,0,0],
![0,74715982086,0,664077360],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8805534598,0,0],
![0,0,0,224347603],
![0,143979634342,76434775874,498745505],
![6906517954954,302447474642,0,1318509154],
![42016374987136,0,0,0],
![0,688473030483,64430979267,0],
![39148176997450,239832349296,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162132781,112342668845,28652148703,396754786]
  | some i => match i.val with
    | 1 => ![379917954010,99804762714,12974353389,451680044]
    | 3 => ![375235384580,99804771157,12974353389,457173568]
    | 4 => ![375235384580,99804771157,12974353389,457173568]
    | 5 => ![1059475068478,96882565084,16262973221,615495307]
    | 7 => ![1229271006781,97554212014,16962410818,573715703]
    | 9 => ![1068396893821,96834000979,16399923428,608170010]
    | 10 => ![1390513513941,97964581339,17282713941,562571830]
    | 12 => ![1083368432274,109493638151,16629736811,591589475]
    | 13 => ![1184513901781,99161309408,20981328165,531950263]
    | 15 => ![4380034093101,98153980982,17430553548,557428380]
    | 16 => ![5361200696299,175377465427,62533606523,304524665]
    | 17 => ![3611576817021,96932565900,16477160600,600670030]
    | 18 => ![3283063891131,96722309638,16246908188,616607970]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99803967459,12973345394,127574842,3058623,88188923,4516796,[65043848, 65043848, 65043848, 65043848, 65043848, 65043848, 60846944, 60846944, 154885324, 154885324, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 104405902, 104405902, 151744844, 183535855],[6193713, 6193713, 6193713, 6193713, 6193713, 6193713, 6636388, 6636388, 2491245, 2491245, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3780700, 3780700, 2543577, 2073698]⟩,
⟨50956,99803967459,12973345394,126002473,3102676,87101988,4571730,[64586034, 64586034, 64586034, 64586034, 64586034, 64586034, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[6240744, 6240744, 6240744, 6240744, 6240744, 6240744, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,99803967459,12973345394,126002473,3102676,87101988,4571730,[64586034, 64586034, 64586034, 64586034, 64586034, 64586034, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[6240744, 6240744, 6240744, 6240744, 6240744, 6240744, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82889361, 82889361, 175831947, 175831947, 136654240, 85466249, 85466249, 85466249, 136654240, 85466249, 85466249, 85466249, 136654240, 79784967, 60305098, 107622712, 107622712, 152918392, 184348256],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4821231, 4821231, 2166805, 2166805, 2849691, 4667872, 4667872, 4667872, 2849691, 4667872, 4667872, 4667872, 2849691, 5011991, 6698898, 3668779, 3668779, 2524021, 2063879]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 92383647, 92383647, 180286962, 180286962, 146148526, 87631690, 87631690, 87631690, 146148526, 87631690, 87631690, 87631690, 146148526, 81806462, 64494898, 108538604, 108538604, 153423872, 184694073],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4304793, 4304793, 2112963, 2112963, 2641063, 4544959, 4544959, 4544959, 2641063, 4544959, 4544959, 4544959, 2641063, 4885678, 6250106, 3636913, 3636913, 2515598, 2059700]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 83388232, 83388232, 176704241, 176704241, 137153112, 85890244, 85890244, 85890244, 137153112, 85890244, 85890244, 85890244, 137153112, 80180776, 60525249, 107512406, 107512406, 152944952, 184366427],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4791542, 4791542, 2156263, 2156263, 2838729, 4642639, 4642639, 4642639, 2838729, 4642639, 4642639, 4642639, 2838729, 4984594, 6673500, 3672617, 3672617, 2523579, 2063660]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 182327111, 182327111, 155164554, 88623341, 88623341, 88623341, 155164554, 88623341, 88623341, 88623341, 155164554, 82732194, 68473643, 108870524, 108870524, 153903889, 185022469],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2088306, 2088306, 2486592, 4494840, 4494840, 4494840, 2486592, 4494840, 4494840, 4494840, 2486592, 4830584, 5876052, 3625365, 3625365, 2507599, 2055731]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 84225380, 84225380, 178168021, 178168021, 137990259, 86601740, 86601740, 86601740, 137990259, 86601740, 86601740, 86601740, 137990259, 80844977, 60894679, 108193864, 108193864, 152989522, 184396919],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4741720, 4741720, 2138572, 2138572, 2820334, 4600295, 4600295, 4600295, 2820334, 4600295, 4600295, 4600295, 2820334, 4942899, 6630881, 3648908, 3648908, 2522836, 2063291]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89881015, 89881015, 205885163, 205885163, 143645894, 94572344, 94572344, 94572344, 143645894, 94572344, 94572344, 94572344, 143645894, 93421831, 63390494, 110516703, 112703285, 153290631, 184602918],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4431277, 4431277, 1814975, 1814975, 2696056, 4194175, 4194175, 4194175, 2696056, 4194175, 4194175, 4194175, 2696056, 4252322, 6363561, 3568091, 3492014, 2517818, 2060801]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340320, 101340320, 170456466, 183268762, 158094439, 89081048, 89081048, 89081048, 167285976, 89081048, 89081048, 89081048, 167285976, 83159475, 142241607, 109023726, 109023726, 162803656, 188487188],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906853, 3906853, 2231772, 2076926, 2437769, 4471707, 4471707, 4471707, 2284604, 4471707, 4471707, 4471707, 2284604, 4805156, 2726914, 3620035, 3620035, 2359296, 2013857]⟩,
⟨0,175376664488,0,0,0,0,0,[194627843, 194627843, 202924353, 202924353, 194627843, 250671239, 170456466, 202924353, 115173298, 129133695, 327800809, 202924353, 228718984, 228718984, 202924353, 228718984, 228718984, 170456466, 170456466, 170456466, 166452402, 155762641, 155762641, 165724577, 193109408],[1939643, 1939643, 1839373, 1839373, 1939643, 1445925, 2231772, 1839373, 3406077, 3014949, 1050459, 1839373, 1626818, 1626818, 1839373, 1626818, 1626818, 2231772, 2231772, 2231772, 2298495, 2476625, 2476625, 2310623, 1957994]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 177196198, 177196198, 152856018, 86129368, 86129368, 86129368, 161742996, 86129368, 86129368, 86129368, 161742996, 80404005, 123279525, 107735791, 107735791, 160515968, 187427863],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2150317, 2150317, 2525061, 4628408, 4628408, 4628408, 2376971, 4628408, 4628408, 4628408, 2376971, 4969142, 3178965, 3664845, 3664845, 2397417, 2026660]⟩,
⟨44896,96721461121,10528883205,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 170456466, 175729621, 151590894, 85416512, 85416512, 85416512, 160404318, 85416512, 85416512, 85416512, 160404318, 79738536, 115173298, 107261096, 107261096, 159537989, 187172027],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2231772, 2168042, 2546142, 4670832, 4670832, 4670832, 2399278, 4670832, 4670832, 4670832, 2399278, 5015205, 3406077, 3681361, 3681361, 2413714, 2029752]⟩,
⟨73618,112341888502,28651007721,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 110997548, 110997548, 115173298, 115173298, 164762428, 108474866, 108474866, 108474866, 164762428, 108474866, 108474866, 108474866, 164762428, 108474866, 72709156, 114921378, 120652322, 154414885, 185372059],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3551361, 3551361, 3406077, 3406077, 2326656, 3639131, 3639131, 3639131, 2326656, 3639131, 3639131, 3639131, 2326656, 3639131, 5523191, 3414842, 3252571, 2499084, 2051506]⟩]
private theorem success : checkAll pk1_26_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_2_0_0 lg mn ≤ 110860536341082636 := by decide +kernel
theorem cert : Cert pk1_26_2_0_0 ![5000000000000,1490000000000,0,0] 110860536341082636 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_2_0_0 110860536341082636 ≤ 113312445713075814 := by decide +kernel
end pk1_26_2_0_0_v

namespace pk1_2_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![295314272473,0,0,506912459],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![412954609228,56919064402,0,235073249],
![0,0,0,0],
![622894306891,101514363238,13101293340,0],
![0,0,0,0],
![1003042631678,0,0,0],
![0,0,0,570352150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10234455482,0,0],
![0,0,0,210997162],
![0,52777102707,20843499391,75996690],
![11578258553436,467282234171,73796616375,1337870831],
![983946173935,0,0,0],
![39019980155580,801033665761,41531155865,0],
![40386598359171,0,11190526212,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562161942081,110919896237,28942583665,396755149]
  | some i => match i.val with
    | 1 => ![379917954009,99323822011,13082006767,451680044]
    | 3 => ![375235371303,99323822011,13082006767,457173445]
    | 4 => ![375235371303,99323822011,13082006767,457173445]
    | 5 => ![1059475160081,96882759489,16262973280,610987219]
    | 7 => ![1229270874452,97554257346,16962410560,573715657]
    | 9 => ![1068397121081,96833704384,16399923443,602836843]
    | 10 => ![1390513743081,97964629986,17282713936,562571435]
    | 12 => ![1083368586952,109493638151,16629736764,590529099]
    | 13 => ![1184513847839,99161392512,20981328051,531950188]
    | 15 => ![4407039182201,98153995614,17430553174,557427644]
    | 16 => ![5583458953117,158013883272,60558960658,350388918]
    | 17 => ![3579021673342,96932622066,16477160542,598240401]
    | 18 => ![1798841771002,96833623014,16246908007,611943563]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99323015490,13080998725,127574842,3058623,88188923,4516796,[66018004, 66018004, 66018004, 66018004, 66018004, 66018004, 60846944, 60846944, 166772546, 166772546, 143864187, 81062744, 81062744, 81062744, 151762675, 81062744, 81062744, 81062744, 151762675, 75674180, 66972404, 125205493, 125205493, 161639452, 192827340],[6099089, 6099089, 6099089, 6099089, 6099089, 6099089, 6636388, 6636388, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2543280, 4929939, 4929939, 4929939, 2543280, 5296533, 6012404, 3125005, 3125005, 2378696, 1961403]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 166772546, 166772546, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 125205493, 125205493, 161625512, 192827340],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3125005, 3125005, 2378928, 1961403]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 166772546, 166772546, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 125205493, 125205493, 161625512, 192827340],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3125005, 3125005, 2378928, 1961403]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82332233, 82332233, 187033478, 187033478, 161342024, 90910937, 90910937, 90910937, 170722375, 90910937, 90910937, 90910937, 170722375, 84867725, 76453797, 125418989, 125418989, 162783338, 193619449],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4854387, 4854387, 2031426, 2031426, 2383652, 4379224, 4379224, 4379224, 2228558, 4379224, 4379224, 4379224, 2228558, 4703492, 5242569, 3119023, 3119023, 2359635, 1951830]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91826519, 91826519, 191488493, 191488493, 165185087, 93076378, 93076378, 93076378, 174788871, 93076378, 93076378, 93076378, 170456466, 86889220, 80643596, 128354188, 128354188, 163288818, 193965265],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4332950, 4332950, 1977584, 1977584, 2319613, 4269782, 4269782, 4269782, 2179412, 4269782, 4269782, 4269782, 2231772, 4583187, 4954884, 3036788, 3036788, 2351212, 1947650]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82831105, 82831105, 187905772, 187905772, 146945235, 91334932, 91334932, 91334932, 170456466, 91334932, 91334932, 91334932, 171518596, 85263534, 76673947, 125205493, 125205493, 162809898, 193637620],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4824698, 4824698, 2020884, 2020884, 2623556, 4357795, 4357795, 4357795, 2231772, 4357795, 4357795, 4357795, 2218935, 4679936, 5227331, 3125005, 3125005, 2359192, 1951610]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 193528642, 193528642, 166944995, 94068029, 94068029, 94068029, 176651100, 94068029, 94068029, 94068029, 170456466, 87814952, 84622342, 129386249, 129386249, 163768836, 194293662],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 1952927, 1952927, 2290286, 4219663, 4219663, 4219663, 2156905, 4219663, 4219663, 4219663, 2231772, 4535696, 4718096, 3009399, 3009399, 2343213, 1943681]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83668252, 83668252, 189369552, 189369552, 163357209, 92046428, 92046428, 92046428, 170456466, 92046428, 92046428, 92046428, 172854721, 85927735, 77043378, 128823093, 128881897, 162854469, 193668111],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4774877, 4774877, 2003193, 2003193, 2350072, 4321836, 4321836, 4321836, 2231772, 4321836, 4321836, 4321836, 2202787, 4640408, 5201760, 3023651, 3022003, 2358449, 1951242]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89323887, 89323887, 202924353, 217086694, 180239618, 96439843, 96439843, 96439843, 180239618, 96439843, 96439843, 96439843, 180239618, 96439843, 79539192, 129709447, 130689248, 163155577, 193874110],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4459434, 4459434, 1839373, 1722671, 2113535, 4114144, 4114144, 4114144, 2113535, 4114144, 4114144, 4114144, 2113535, 4114144, 5029003, 3002297, 2980767, 2353432, 1948752]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340320, 101340320, 194470293, 194470293, 167757299, 94525736, 94525736, 94525736, 177510630, 94525736, 94525736, 94525736, 170456466, 88242233, 159056672, 129592475, 129592475, 172748996, 197659058],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906853, 3906853, 1941547, 1941547, 2276750, 4196531, 4196531, 4196531, 2146517, 4196531, 4196531, 4196531, 2231772, 4514101, 2421735, 3004867, 3004867, 2204065, 1903008]⟩,
⟨0,158013063509,0,0,0,0,0,[202924353, 170456466, 202924353, 250671239, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 327800809, 228050217, 228050217, 228050217, 170456466, 228050217, 228050217, 228050217, 202924353, 212890809, 188085438, 168258136, 174404409, 176251183, 202833265],[1839373, 2231772, 1839373, 1445925, 1839373, 1839373, 1839373, 2231772, 2231772, 2231772, 1050459, 1632329, 1632329, 1632329, 2231772, 1632329, 1632329, 1632329, 1839373, 1757247, 2018713, 2268404, 2184058, 2161738, 1840474]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 188397729, 188397729, 162518878, 91574056, 91574056, 91574056, 171967650, 91574056, 91574056, 91574056, 171967650, 85486763, 138624909, 125637852, 125637852, 170283998, 196599733],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2014938, 2014938, 2364042, 4345710, 4345710, 4345710, 2213508, 4345710, 4345710, 4345710, 2213508, 4666651, 2806388, 3112892, 3112892, 2234646, 1915811]⟩,
⟨44896,96832785519,10505003054,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 186931152, 170456466, 161253754, 90861200, 90861200, 90861200, 170628972, 90861200, 90861200, 90861200, 170628972, 84821293, 94698049, 125205493, 125205493, 164984424, 195125287],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2032663, 2231772, 2385123, 4381738, 4381738, 4381738, 2229687, 4381738, 4381738, 4381738, 2229687, 4706256, 4187822, 3125005, 3125005, 2322956, 1933631]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 110440421, 110440421, 146945235, 115173298, 201356152, 107738553, 107738553, 107738553, 146945235, 107738553, 107738553, 107738553, 146945235, 107738553, 88857854, 133018840, 141641324, 164279831, 194643251],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3570745, 3570745, 2623556, 3406077, 1858326, 3664749, 3664749, 3664749, 2623556, 3664749, 3664749, 3664749, 2623556, 3664749, 4482988, 2929576, 2740105, 2334698, 1939456]⟩]
private theorem success : checkAll pk1_2_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_0_0 lg mn ≤ 116396640751877750 := by decide +kernel
theorem cert : Cert pk1_2_2_0_0 ![5000000000000,1490000000000,0,0] 116396640751877750 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_0_0 116396640751877750 ≤ 118848550123870928 := by decide +kernel
end pk1_2_2_0_0_v

namespace pk1_2_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,171227779862,0,377808293],
![0,0,0,0],
![362860176857,0,10217275524,603218580],
![0,0,0,0],
![1337879197688,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,240701418],
![0,10263830407,0,0],
![0,52935190694,94688648776,0],
![11583280743404,465568034057,0,1203753706],
![669625816711,0,0,0],
![39334300512804,802122559912,39454984294,0],
![40386598359170,0,13266697783,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572881,94447094106,25252961459,487251374]
  | some i => match i.val with
    | 1 => ![379917954009,86656199613,15917491546,451680044]
    | 3 => ![375235374560,86656199613,15917491546,457173444]
    | 4 => ![375235374560,86656199613,15917491546,457173444]
    | 5 => ![730001695201,90449658052,15917491546,660524520]
    | 7 => ![1121025456631,86794025072,15984582236,610240246]
    | 9 => ![739738195821,85566157853,18324786798,651982118]
    | 10 => ![1151167737923,86975248736,16108504212,604998330]
    | 12 => ![759521631578,112933904070,15917491546,634700689]
    | 13 => ![825490865828,88428418862,23278505434,581298395]
    | 15 => ![2574577208821,92819982683,19645557023,504942073]
    | 16 => ![3298458999821,161399513543,42567587160,227010939]
    | 17 => ![2040798861206,86656199613,15917491546,614233335]
    | 18 => ![1969873385731,86656199613,15917491546,614233335]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,86655204999,15916483530,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 166463434, 166463434, 143597522, 80912487, 80912487, 80912487, 146945235, 80912487, 80912487, 80912487, 151481855, 75533911, 66848479, 125205493, 125205493, 161639452, 192827340],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2298311, 2298311, 2697119, 4938881, 4938881, 4938881, 2623556, 4938881, 4938881, 4938881, 2547959, 5306243, 6023660, 3125005, 3125005, 2378696, 1961403]⟩,
⟨50956,86655204999,15916483530,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 166463434, 166463434, 143597522, 80912487, 80912487, 80912487, 151220028, 80912487, 80912487, 80912487, 151220028, 75533911, 66732936, 125205493, 125205493, 161625512, 192827340],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2298311, 2298311, 2697119, 4938881, 4938881, 4938881, 2552322, 4938881, 4938881, 4938881, 2552322, 5306243, 6034154, 3125005, 3125005, 2378928, 1961403]⟩,
⟨50956,86655204999,15916483530,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 166463434, 166463434, 143597522, 80912487, 80912487, 80912487, 151220028, 80912487, 80912487, 80912487, 151220028, 75533911, 66732936, 125205493, 125205493, 161625512, 192827340],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2298311, 2298311, 2697119, 4938881, 4938881, 4938881, 2552322, 4938881, 4938881, 4938881, 2552322, 5306243, 6034154, 3125005, 3125005, 2378928, 1961403]⟩,
⟨51339,90448877709,15916476274,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 166463434, 166463434, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 71403797, 125205493, 125205493, 162189030, 192827340],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2298311, 2298311, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 5627170, 3125005, 3125005, 2369538, 1961403]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 88570490, 88570490, 166890763, 166890763, 143966152, 81120198, 81120198, 81120198, 146945235, 81120198, 81120198, 81120198, 152336277, 75727815, 81052509, 125275017, 125275017, 163353103, 192901885],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4497511, 4497511, 2291190, 2291190, 2689019, 4926519, 4926519, 4926519, 2623556, 4926519, 4926519, 4926519, 2533721, 5292821, 4930548, 3123057, 3123057, 2350140, 1960502]⟩,
⟨53259,85565170498,18323762596,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 181796524, 170456466, 156824418, 86867122, 86867122, 86867122, 162348843, 86867122, 86867122, 86867122, 162348843, 82491412, 71644048, 125205493, 125205493, 162218015, 193232692],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2094719, 2231772, 2458932, 4584502, 4584502, 4584502, 2366875, 4584502, 4584502, 4584502, 2366875, 4844914, 5608033, 3125005, 3125005, 2369055, 1956504]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 90255926, 90255926, 167680075, 167680075, 144647042, 81503857, 81503857, 81503857, 153056753, 81503857, 81503857, 81503857, 153056753, 76085971, 81796287, 125403433, 125403433, 163442836, 193039576],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4412329, 4412329, 2278037, 2278037, 2674057, 4903687, 4903687, 4903687, 2521716, 4903687, 4903687, 4903687, 2521716, 5268030, 4886283, 3119459, 3119459, 2348645, 1958838]⟩,
⟨56174,112933123727,15916439851,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 166463434, 166463434, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 72132217, 125205493, 125205493, 162276910, 192827340],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 2298311, 2298311, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 5569147, 3125005, 3125005, 2368074, 1961403]⟩,
⟨60565,88427572007,23277442077,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 202924353, 213348873, 167143786, 89432726, 89432726, 89432726, 167143786, 89432726, 89432726, 89432726, 167143786, 89432726, 73760041, 127701072, 131271381, 162473300, 193407341],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 1839373, 1753472, 2286974, 4453933, 4453933, 4453933, 2286974, 4453933, 4453933, 4453933, 2286974, 4453933, 5439481, 3055086, 2967975, 2364801, 1954393]⟩,
⟨42118,92819195842,9166877383,0,0,0,0,[121950978, 121950978, 121950978, 121950978, 121950978, 121950978, 114218248, 114218248, 190209072, 190209072, 164081396, 92454484, 92454484, 92454484, 173621013, 92454484, 92454484, 92454484, 170456466, 86308666, 116919647, 129068773, 129068773, 167680308, 196969635],[3216187, 3216187, 3216187, 3216187, 3216187, 3216187, 3439305, 3439305, 1993047, 1993047, 2338004, 4301213, 4301213, 4301213, 2193526, 4301213, 4301213, 4301213, 2231772, 4617737, 3357149, 3016768, 3016768, 2278033, 1911340]⟩,
⟨0,161398730469,0,0,0,0,0,[271131078, 271131078, 271131078, 250671239, 271131078, 271131078, 202924353, 170456466, 202924353, 170456466, 290026618, 163420523, 163420523, 163420523, 250671239, 163420523, 163420523, 163420523, 202924353, 152557309, 134781808, 149372103, 152822172, 169835296, 198443936],[1341021, 1341021, 1341021, 1445925, 1341021, 1341021, 1839373, 2231772, 1839373, 2231772, 1244138, 2349017, 2349017, 2349017, 1445925, 2349017, 2349017, 2349017, 1839373, 2530038, 2890836, 2583115, 2525625, 2242123, 1893522]⟩,
⟨46734,86655204999,13858891987,0,0,0,0,[101211355, 101211355, 101211355, 101211355, 101211355, 101211355, 92543450, 92543450, 166463434, 166463434, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 103748395, 125205493, 125205493, 166091257, 192827340],[3912308, 3912308, 3912308, 3912308, 3912308, 3912308, 4296716, 4296716, 2298311, 2298311, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 3804991, 3125005, 3125005, 2304513, 1961403]⟩,
⟨44896,86655204999,12688191720,0,0,0,0,[101211355, 101211355, 101211355, 101211355, 101211355, 101211355, 92543450, 92543450, 166463434, 166463434, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 101998272, 125205493, 125205493, 165880113, 192827340],[3912308, 3912308, 3912308, 3912308, 3912308, 3912308, 4296716, 4296716, 2298311, 2298311, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 3879021, 3125005, 3125005, 2308031, 1961403]⟩,
⟨63666,94446313763,25251870237,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80407052, 80407052, 146945235, 170456466, 170456466, 93906746, 93906746, 93906746, 175505429, 93906746, 93906746, 93906746, 115173298, 93906746, 77450009, 129011512, 134879555, 162918478, 193711902],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4968961, 4968961, 2623556, 2231772, 2231772, 4227815, 4227815, 4227815, 2170751, 4227815, 4227815, 4227815, 3406077, 4227815, 5173613, 3018372, 2888689, 2357383, 1950712]⟩]
private theorem success : checkAll pk1_2_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_2_0 lg mn ≤ 106835242027751809 := by decide +kernel
theorem cert : Cert pk1_2_2_2_0 ![5000000000000,1490000000000,0,0] 106835242027751809 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_2_0 106835242027751809 ≤ 109181096230608363 := by decide +kernel
end pk1_2_2_2_0_v

namespace pk1_30_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484237,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,32098895830,0,206957936],
![0,0,0,0],
![577452896298,0,8968624286,0],
![0,0,0,0],
![31148990397,0,0,0],
![0,77256097254,0,827093806],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8630020949,0,290820142],
![233569003417,221959581366,16730536836,849112571],
![6641314011986,245307488235,56040503153,983983946],
![573233675073,0,0,0],
![42063830760076,689592337395,71416975177,0],
![39148176997450,239834694300,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001844,112342668845,28652148703,396754786]
  | some i => match i.val with
    | 1 => ![379917954007,104041080631,12026122092,451680080]
    | 3 => ![375235368612,104041080995,12026122092,457173542]
    | 4 => ![375235368612,104041080995,12026122092,457173542]
    | 5 => ![1059475219844,96882782456,16262973135,622129644]
    | 7 => ![1229270945604,97554212014,16962410573,573716080]
    | 9 => ![1068396928404,96833724106,16399923653,612649917]
    | 10 => ![1390513511817,97964581339,17282714338,562571435]
    | 12 => ![1083368437104,109493638151,16629736862,596742813]
    | 13 => ![1184513961294,99161309408,20981328051,531950880]
    | 15 => ![4380034020881,98153980982,17430553548,557427644]
    | 16 => ![5418032137844,180313958004,61849375923,288782275]
    | 17 => ![3611576685749,96932524446,16477160608,607303944]
    | 18 => ![3509520736764,96865406274,16246908428,623241410]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,104040285759,12025113955,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 133724432, 133724432, 100624369, 64999144, 64999144, 64999144, 100624369, 64999144, 64999144, 64999144, 100624369, 60678392, 41806058, 97166528, 97166528, 151744844, 183535855],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2914071, 2914071, 3937138, 6198306, 6198306, 6198306, 3937138, 6198306, 6198306, 6198306, 3937138, 6655833, 9747562, 4083405, 4083405, 2543577, 2073698]⟩,
⟨50956,104040285759,12025113955,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 133724432, 133724432, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 97166528, 97166528, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2914071, 2914071, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨50956,104040285759,12025113955,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 133724432, 133724432, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 97166528, 97166528, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2914071, 2914071, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 160710745, 160710745, 127944616, 78116330, 78116330, 78116330, 127944616, 78116330, 78116330, 78116330, 127944616, 72923626, 51591892, 101557047, 101557047, 152925460, 184353092],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2394172, 2394172, 3048263, 5127492, 5127492, 5127492, 3048263, 5127492, 5127492, 5127492, 3048263, 5506107, 7862761, 3897685, 3897685, 2523903, 2063821]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 165165760, 165165760, 139641764, 80281771, 80281771, 80281771, 139641764, 80281771, 80281771, 80281771, 139641764, 74945121, 55781691, 102281853, 102281853, 153430940, 184698908],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2319935, 2319935, 2784043, 4977603, 4977603, 4977603, 2784043, 4977603, 4977603, 4977603, 2784043, 5346998, 7255409, 3867026, 3867026, 2515480, 2059641]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 161583039, 161583039, 128559236, 78540325, 78540325, 78540325, 128559236, 78540325, 78540325, 78540325, 128559236, 73319436, 51812043, 101698965, 101698965, 152952020, 184371262],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2379636, 2379636, 3031043, 5098143, 5098143, 5098143, 3031043, 5098143, 5098143, 5098143, 3031043, 5474578, 7828051, 3891682, 3891682, 2523461, 2063601]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 167205909, 167205909, 144238041, 81273422, 81273422, 81273422, 150749689, 81273422, 81273422, 81273422, 150749689, 75870854, 59760437, 102613774, 102613774, 153910957, 185027304],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2285938, 2285938, 2683044, 4917401, 4917401, 4917401, 2560160, 4917401, 4917401, 4917401, 2560160, 5282920, 6761732, 3852985, 3852985, 2507481, 2055672]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 163046819, 163046819, 129590618, 79251821, 79251821, 79251821, 129590618, 79251821, 79251821, 79251821, 129590618, 73983637, 52181473, 101937113, 101937113, 152996590, 184401754],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2355244, 2355244, 3004908, 5048895, 5048895, 5048895, 3004908, 5048895, 5048895, 5048895, 3004908, 5421670, 7769806, 3881608, 3881608, 2522718, 2063233]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 190763961, 170456466, 136558472, 88494767, 88494767, 88494767, 136558472, 88494767, 88494767, 88494767, 136558472, 86560490, 54677288, 103305019, 106446534, 153297699, 184607753],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 1986341, 2231772, 2851796, 4501338, 4501338, 4501338, 2851796, 4501338, 4501338, 4501338, 2851796, 4602750, 7406968, 3823746, 3709701, 2517701, 2060743]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340340, 101340340, 168147561, 168147561, 145050345, 81731129, 81731129, 81731129, 153483504, 81731129, 81731129, 81731129, 153483504, 76298135, 133528401, 102766975, 102766975, 162810723, 189540779],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906852, 3906852, 2270247, 2270247, 2665195, 4890161, 4890161, 4890161, 2514604, 4890161, 4890161, 4890161, 2514604, 5253344, 2918379, 3846505, 3846505, 2359178, 2001124]⟩,
⟨0,180313169642,0,0,0,0,0,[250671239, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 129133695, 146945235, 202924353, 219250703, 219250703, 219250703, 250671239, 219250703, 219250703, 219250703, 146945235, 170456466, 159141541, 148796843, 148796843, 165900831, 193229990],[1445925, 1839373, 1839373, 1839373, 1839373, 1839373, 2231772, 1839373, 3014949, 2623556, 1839373, 1704839, 1704839, 1704839, 1445925, 1704839, 1704839, 1704839, 2623556, 2231772, 2420321, 2592701, 2592701, 2307686, 1956537]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 162074996, 162074996, 139811924, 78779449, 78779449, 78779449, 147940524, 78779449, 78779449, 78779449, 147940524, 73542665, 114566319, 101779003, 101779003, 160523035, 188481453],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2371438, 2371438, 2780304, 5081592, 5081592, 5081592, 2606971, 5081592, 5081592, 5081592, 2606971, 5456796, 3427195, 3888296, 3888296, 2397300, 2013926]⟩,
⟨44896,96864614221,10498175492,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 146945235, 129133695, 138546800, 78066593, 78066593, 78066593, 146601846, 78066593, 78066593, 78066593, 146601846, 72877195, 112048032, 101540400, 101540400, 160219216, 188225617],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2623556, 3014949, 2808104, 5130934, 5130934, 5130934, 2631102, 5130934, 5130934, 5130934, 2631102, 5509805, 3514812, 3898389, 3898389, 2402362, 2017018]⟩,
⟨73618,112341888502,28651007721,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 120648180, 120648180, 129133695, 129133695, 162574461, 105354056, 105354056, 105354056, 162574461, 105354056, 105354056, 105354056, 146945235, 105354056, 63995949, 107709695, 114395571, 154421952, 185376894],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3252687, 3252687, 3014949, 3014949, 2363115, 3747711, 3747711, 3747711, 2363115, 3747711, 3747711, 3747711, 2623556, 3747711, 6301363, 3665753, 3433136, 2498966, 2051447]⟩]
private theorem success : checkAll pk1_30_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_0_0 lg mn ≤ 108822088314113259 := by decide +kernel
theorem cert : Cert pk1_30_10_0_0 ![5000000000000,1490000000000,0,0] 108822088314113259 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_0_0 108822088314113259 ≤ 111273997686106437 := by decide +kernel
end pk1_30_10_0_0_v

namespace pk1_30_10_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![132200515432,0,0,506912459],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228024397829,58302469080,0,413432161],
![0,0,0,0],
![264147775448,0,3916468552,0],
![0,0,0,0],
![6596634019,0,0,0],
![0,35236840251,0,1083246838],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6512114289,0,315430896],
![0,0,0,0],
![568272028864,281257297325,5193003627,616372031],
![6029120474123,218728094318,63295373663,1152840614],
![610182751668,924951791421,0,0],
![42735735109999,0,62237991774,0],
![39141097520011,0,15080272282,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030472771,94188042413,25306014878,487251161]
  | some i => match i.val with
    | 1 => ![379917954008,88910340636,15412923574,451680044]
    | 3 => ![375235370648,88910340636,15412923574,457173631]
    | 4 => ![375235370648,88910340636,15412923574,457173631]
    | 5 => ![730001788200,92758362157,15412923574,694541591]
    | 7 => ![1086564298160,86975258336,16108504246,604998531]
    | 9 => ![739738295039,87638080281,17872062976,651675372]
    | 10 => ![1113187533407,86975258336,16108504246,604998531]
    | 12 => ![759521626038,115371053661,15412923574,694541591]
    | 13 => ![825490954039,90611110448,22811329102,581298395]
    | 15 => ![2583268008039,90514563523,19984229886,534754803]
    | 16 => ![2944456215840,175762456144,46926600029,227010939]
    | 17 => ![2033330572740,86975258336,16108504246,604998531]
    | 18 => ![1962407265988,86975258336,16108504246,604998531]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,88909412835,15411915509,127574842,3058623,88188923,4516796,[66165167, 66165167, 66165167, 66165167, 66165167, 66165167, 50988067, 50988067, 123117097, 123117097, 69639514, 59843266, 59843266, 59843266, 69639514, 59843266, 59843266, 59843266, 69639514, 55865245, 38966569, 88738711, 91002780, 151690028, 183483935],[6085722, 6085722, 6085722, 6085722, 6085722, 6085722, 7957963, 7957963, 3183516, 3183516, 5770160, 6752177, 6752177, 6752177, 5770160, 6752177, 6752177, 6752177, 5770160, 7244653, 10470719, 4489009, 4374582, 2544490, 2074325]⟩,
⟨50956,88909412835,15411915509,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 50665491, 50665491, 123117097, 123117097, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 88684097, 91002780, 151676088, 183483935],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 8008822, 8008822, 3183516, 3183516, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4491769, 4374582, 2544723, 2074325]⟩,
⟨50956,88909412835,15411915509,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 50665491, 50665491, 123117097, 123117097, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 88684097, 91002780, 151676088, 183483935],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 8008822, 8008822, 3183516, 3183516, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4491769, 4374582, 2544723, 2074325]⟩,
⟨51339,92757581814,15411908253,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 65997938, 65997938, 123117097, 123117097, 84649385, 59843266, 59843266, 59843266, 84649385, 59843266, 59843266, 59843266, 84649385, 55865245, 44342952, 91002780, 91002780, 152338664, 183483935],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6100911, 6100911, 3183516, 3183516, 4716486, 6752177, 6752177, 6752177, 4716486, 6752177, 6752177, 6752177, 4716486, 7244653, 9178645, 4374582, 4374582, 2533682, 2074325]⟩,
⟨50434,86974466854,15943790658,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 90561358, 90561358, 127547546, 127547546, 109212805, 61996766, 61996766, 61996766, 109212805, 61996766, 61996766, 61996766, 109212805, 57875594, 53141319, 91723589, 91723589, 153400146, 184256802],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4396892, 4396892, 3059388, 3059388, 3613456, 6506737, 6506737, 6506737, 3613456, 6506737, 6506737, 6506737, 3613456, 6985858, 7626353, 4338152, 4338152, 2515993, 2064985]⟩,
⟨53259,87637140758,17871038424,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 66668674, 66668674, 138780402, 138780402, 85320122, 67456699, 67456699, 67456699, 85320122, 67456699, 67456699, 67456699, 85320122, 62972584, 44583203, 91393540, 93551111, 152367649, 183957056],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 6039991, 6039991, 2802971, 2802971, 4676569, 5968417, 5968417, 5968417, 4676569, 5968417, 5968417, 5968417, 4676569, 6406492, 9129019, 4354833, 4245789, 2533199, 2068607]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 92395420, 92395420, 127547546, 127547546, 110027241, 61996766, 61996766, 61996766, 111046867, 61996766, 61996766, 61996766, 111046867, 57875594, 53798261, 91723589, 91723589, 153479403, 184256802],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4304198, 4304198, 3059388, 3059388, 3585120, 6506737, 6506737, 6506737, 3549645, 6506737, 6506737, 6506737, 3549645, 6985858, 7532521, 4338152, 4338152, 2514673, 2064985]⟩,
⟨56174,115370273318,15411871830,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68031552, 68031552, 123117097, 123117097, 86682999, 59843266, 59843266, 59843266, 86682999, 59843266, 59843266, 59843266, 86682999, 55865245, 45071372, 91002780, 91002780, 152426544, 183483935],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5916206, 5916206, 3183516, 3183516, 4595459, 6752177, 6752177, 6752177, 4595459, 6752177, 6752177, 6752177, 4595459, 7244653, 9028185, 4374582, 4374582, 2532217, 2074325]⟩,
⟨60565,90610330105,22810265784,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72576139, 72576139, 170240699, 170240699, 91227586, 78759346, 78759346, 78759346, 91227586, 78759346, 78759346, 78759346, 91227586, 77247920, 46699197, 92393712, 98669521, 152622934, 184131705],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5533786, 5533786, 2235368, 2235368, 4363220, 5082983, 5082983, 5082983, 4363220, 5082983, 5082983, 5082983, 4363220, 5187602, 8706892, 4304284, 4019828, 2528945, 2066496]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116187296, 116187296, 152233696, 152233696, 131322436, 73995916, 73995916, 73995916, 138957462, 73995916, 73995916, 73995916, 138957462, 69077113, 90073254, 95739885, 95739885, 157855815, 187711699],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3377668, 3377668, 2535431, 2535431, 2966853, 5420692, 5420692, 5420692, 2799080, 5420692, 5420692, 5420692, 2799080, 5821241, 4421561, 4143752, 4143752, 2441745, 2023229]⟩,
⟨0,175761670732,0,0,0,0,0,[250671239, 298895491, 298895491, 298895491, 298895491, 298895491, 218550599, 202924353, 170456466, 115173298, 202924353, 157408828, 157408828, 157408828, 202924353, 157408828, 146945235, 157408828, 170456466, 146945235, 98985760, 117108136, 123659439, 158931068, 188447316],[1445925, 1198665, 1198665, 1198665, 1198665, 1198665, 1710608, 1839373, 2231772, 3406077, 1839373, 2449194, 2449194, 2449194, 1839373, 2449194, 2623556, 2449194, 2231772, 2623556, 4006451, 3351868, 3168321, 2423828, 2014339]⟩,
⟨46734,86974466854,13790073252,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654008, 93654008, 127547546, 127547546, 110027241, 61996766, 61996766, 61996766, 116424174, 61996766, 61996766, 61996766, 116424174, 57875594, 76503265, 91723589, 91723589, 156218658, 184256802],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240588, 4240588, 3059388, 3059388, 3585120, 6506737, 6506737, 6506737, 3371031, 6506737, 6506737, 6506737, 3371031, 6985858, 5239145, 4338152, 4338152, 2469027, 2064985]⟩,
⟨44896,86974466854,12619706989,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654008, 93654008, 127547546, 127547546, 110027241, 61996766, 61996766, 61996766, 116424174, 61996766, 61996766, 61996766, 116424174, 57875594, 74753197, 91723589, 91723589, 156007520, 184256802],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240588, 4240588, 3059388, 3059388, 3585120, 6506737, 6506737, 6506737, 3371031, 6506737, 6506737, 6506737, 3371031, 6985858, 5360370, 4338152, 4338152, 2472545, 2064985]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 82877849, 82877849, 146945235, 146945235, 101529296, 87653102, 87653102, 87653102, 101529296, 87653102, 87653102, 87653102, 101529296, 84457995, 50389164, 94137858, 101254688, 153068111, 184436266],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4821916, 4821916, 2623556, 2623556, 3898859, 4543876, 4543876, 4543876, 3898859, 4543876, 4543876, 4543876, 3898859, 4727877, 8052388, 4216134, 3910475, 2521526, 2062816]⟩]
private theorem success : checkAll pk1_30_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_10_0 lg mn ≤ 97907981835161365 := by decide +kernel
theorem cert : Cert pk1_30_10_10_0 ![5000000000000,1490000000000,0,0] 97907981835161365 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_10_0 97907981835161365 ≤ 100253836038017919 := by decide +kernel
end pk1_30_10_10_0_v

namespace pk1_30_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![194749918049,57869576466,0,474735119],
![0,0,0,0],
![384730217440,0,5693553568,0],
![0,0,0,0],
![335790348689,0,0,0],
![0,66183396927,0,846838620],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8570760844,0,288686630],
![233569003416,462958653811,4067593920,1636199749],
![6641314011986,0,70000881477,0],
![758833891695,0,0,0],
![41878230543454,689395356167,70104704953,0],
![39148176997450,239438351399,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572881,94188042413,25306014861,487250863]
  | some i => match i.val with
    | 1 => ![379917954009,89343475106,15316027948,451680044]
    | 3 => ![375235368612,89343475106,15316027948,457173548]
    | 4 => ![375235368612,89343475106,15316027948,457173548]
    | 5 => ![730001695201,93201720103,15316027948,690948081]
    | 7 => ![1077893088823,86975572956,16108504482,604999198]
    | 9 => ![739738195821,88253433346,17737656994,651675372]
    | 10 => ![1112690857711,86975572956,16108504482,604999198]
    | 12 => ![759521630107,115402925787,15406325382,680531059]
    | 13 => ![825490861578,90639655738,22805219615,581298395]
    | 15 => ![2583261525821,90514563523,19984452856,534754803]
    | 16 => ![2829723425130,180733449431,48307943082,227010939]
    | 17 => ![2033330521346,86975572956,16108504482,604999198]
    | 18 => ![1962407265578,86975572956,16108504482,604999198]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,89342305449,15315019489,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 50988067, 50988067, 133818937, 133818937, 100624369, 65045072, 65045072, 65045072, 100624369, 65045072, 65045072, 65045072, 100624369, 60721267, 41806058, 97221142, 98526394, 151744844, 183535855],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7957963, 7957963, 2911995, 2911995, 3937138, 6193588, 6193588, 6193588, 3937138, 6193588, 6193588, 6193588, 3937138, 6650887, 9747562, 4081095, 4025882, 2543577, 2073698]⟩,
⟨50956,89342305449,15315019489,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 133818937, 133818937, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60721267, 41690515, 97166528, 98526394, 151730904, 183535855],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2911995, 2911995, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6650887, 9775617, 4083405, 4025882, 2543809, 2073698]⟩,
⟨50956,89342305449,15315019489,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 133818937, 133818937, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60721267, 41690515, 97166528, 98526394, 151730904, 183535855],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2911995, 2911995, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6650887, 9775617, 4083405, 4025882, 2543809, 2073698]⟩,
⟨51339,93200939760,15315012232,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 63705676, 63705676, 133818937, 133818937, 113341978, 65045072, 65045072, 65045072, 113341978, 65045072, 65045072, 65045072, 113341978, 60721267, 46361376, 98526394, 98526394, 152294422, 183535855],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6331182, 6331182, 2911995, 2911995, 3469793, 6193588, 6193588, 6193588, 3469793, 6193588, 6193588, 6193588, 3469793, 6650887, 8770918, 4025882, 4025882, 2534419, 2073698]⟩,
⟨50434,86974466854,15943790658,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 87671741, 87671741, 138866559, 138866559, 119791445, 67498560, 67498560, 67498560, 126756064, 67498560, 67498560, 67498560, 126756064, 63011662, 54945776, 99347613, 99347613, 153330090, 184416385],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4542934, 4542934, 2801078, 2801078, 3276690, 5964615, 5964615, 5964615, 3081563, 5964615, 5964615, 5964615, 3081563, 6402478, 7368619, 3991145, 3991145, 2517161, 2063056]⟩,
⟨53259,88252270948,17736632872,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 64376412, 64376412, 149243329, 149243329, 114012714, 72542377, 72542377, 72542377, 114012714, 72542377, 72542377, 72542377, 114012714, 67720196, 46601627, 99487876, 101035854, 152323407, 183941207],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 6262278, 6262278, 2585261, 2585261, 3446456, 5536476, 5536476, 5536476, 3446456, 5536476, 5536476, 5536476, 3446456, 5944485, 8725384, 3985211, 3919732, 2533936, 2068799]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 90068941, 90068941, 138866559, 138866559, 119791445, 67498560, 67498560, 67498560, 126756064, 67498560, 67498560, 67498560, 126756064, 63011662, 55804429, 99347613, 99347613, 153433683, 184416385],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4421779, 4421779, 2801078, 2801078, 3276690, 5964615, 5964615, 5964615, 3081563, 5964615, 5964615, 5964615, 3081563, 6402478, 7252482, 3991145, 3991145, 2515435, 2063056]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 65739290, 65739290, 134394080, 134394080, 115375592, 65324631, 65324631, 65324631, 115375592, 65324631, 65324631, 65324631, 115375592, 60982242, 47089796, 98619966, 98619966, 152382302, 183636186],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 6124403, 6124403, 2899356, 2899356, 3400409, 6164869, 6164869, 6164869, 3400409, 6164869, 6164869, 6164869, 3400409, 6620780, 8632863, 4021924, 4021924, 2532954, 2072485]⟩,
⟨60565,90638875395,22804156228,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 70283876, 70283876, 181520798, 181520798, 119920179, 77712558, 77712558, 77712558, 119920179, 77712558, 77712558, 77712558, 119920179, 77712558, 48717621, 100488048, 106287214, 152578692, 184115856],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5716379, 5716379, 2098051, 2098051, 3273084, 5155440, 5155440, 5155440, 3273084, 5155440, 5155440, 5155440, 3273084, 5155440, 8337981, 3942904, 3715244, 2529682, 2066688]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116188594, 116188594, 163554130, 163554130, 141087866, 79498401, 79498401, 79498401, 149290649, 79498401, 79498401, 79498401, 149290649, 74213825, 92091515, 103364140, 103364140, 157811553, 187695837],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3377631, 3377631, 2346790, 2346790, 2752266, 5031827, 5031827, 5031827, 2584473, 5031827, 5031827, 5031827, 2584473, 5403334, 4319557, 3821245, 3821245, 2442483, 2023421]⟩,
⟨0,180732669088,0,0,0,0,0,[307693854, 250671239, 307693854, 250671239, 250671239, 307693854, 146945235, 202924353, 146945235, 115173298, 250671239, 167187225, 167187225, 167187225, 250671239, 167187225, 167187225, 167187225, 202924353, 156073624, 98173095, 123864294, 132714907, 158545268, 188197796],[1153553, 1445925, 1153553, 1445925, 1445925, 1153553, 2623556, 1839373, 2623556, 3406077, 1445925, 2286250, 2286250, 2286250, 1445925, 2286250, 2286250, 2286250, 1839373, 2471443, 4040827, 3162581, 2936255, 2430257, 2017355]⟩,
⟨46734,86974466854,13790073252,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654008, 93654008, 138866559, 138866559, 119791445, 67498560, 67498560, 67498560, 126756064, 67498560, 67498560, 67498560, 126756064, 63011662, 78521689, 99347613, 99347613, 156174416, 184416385],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240588, 4240588, 2801078, 2801078, 3276690, 5964615, 5964615, 5964615, 3081563, 5964615, 5964615, 5964615, 3081563, 6402478, 5099433, 3991145, 3991145, 2469764, 2063056]⟩,
⟨44896,86974466854,12619706989,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654008, 93654008, 115173298, 115173298, 119791445, 67498560, 67498560, 67498560, 126756064, 67498560, 67498560, 67498560, 126756064, 63011662, 76771621, 99347613, 99347613, 155963278, 184416385],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240588, 4240588, 3406077, 3406077, 3276690, 5964615, 5964615, 5964615, 3081563, 5964615, 5964615, 5964615, 3081563, 6402478, 5220570, 3991145, 3991145, 2473282, 2063056]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80585587, 80585587, 146945235, 146945235, 130221889, 84388434, 84388434, 84388434, 129133695, 84388434, 84388434, 84388434, 129133695, 84388434, 52407588, 102232194, 108878712, 153023870, 184420417],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4958336, 4958336, 2623556, 2623556, 2991037, 4732016, 4732016, 4732016, 3014949, 4732016, 4732016, 4732016, 3014949, 4732016, 7734155, 3869126, 3625080, 2522264, 2063007]⟩]
private theorem success : checkAll pk1_30_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_2_0 lg mn ≤ 99467886791579071 := by decide +kernel
theorem cert : Cert pk1_30_10_2_0 ![5000000000000,1490000000000,0,0] 99467886791579071 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_2_0 99467886791579071 ≤ 101813740994435625 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,35172983700,0,206957936],
![0,0,0,0],
![158825730032,46031354652,6615185180,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,995948647],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6790300215,0,0],
![0,0,0,325697029],
![568272028864,1426824095217,18382057391,1975614540],
![6029120474123,0,48698262962,0],
![43345917861666,0,0,0],
![0,0,66011309193,0],
![39141097520010,0,12715011801,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001846,110919896237,28942583794,396754786]
  | some i => match i.val with
    | 1 => ![379917954010,100966992975,12714207280,451680256]
    | 3 => ![375235368837,100966992975,12714207280,457173542]
    | 4 => ![375235368837,100966992975,12714207280,457173542]
    | 5 => ![1059475219846,96882540601,16262973550,629429959]
    | 7 => ![1229270945606,97554212014,16962410490,573716049]
    | 9 => ![1068396928406,96833973251,16399923455,618520957]
    | 10 => ![1390513511819,97964581339,17282714140,562571435]
    | 12 => ![1083368437106,109493638151,16629736907,600214949]
    | 13 => ![1184513961296,99161309408,20981328505,531950849]
    | 15 => ![4407039337586,98153980982,17430553579,557427644]
    | 16 => ![5545812923846,179387180585,61012206380,350388918]
    | 17 => ![3579021542061,96932524446,16477160873,612369124]
    | 18 => ![2921468306945,96672351097,16246908230,630709685]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,100966197888,12713198881,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 98835275, 98835275, 69639514, 59843266, 59843266, 59843266, 69639514, 59843266, 59843266, 59843266, 69639514, 55865245, 38966569, 88738711, 89543654, 151690028, 183483935],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 4012817, 4012817, 5770160, 6752177, 6752177, 6752177, 5770160, 6752177, 6752177, 6752177, 5770160, 7244653, 10470719, 4489009, 4448327, 2544490, 2074325]⟩,
⟨50956,100966197888,12713198881,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 88684097, 89543654, 151676088, 183483935],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4491769, 4448327, 2544723, 2074325]⟩,
⟨50956,100966197888,12713198881,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 88684097, 89543654, 151676088, 183483935],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4491769, 4448327, 2544723, 2074325]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 137609297, 137609297, 96959761, 70830158, 70830158, 70830158, 96959761, 70830158, 70830158, 70830158, 96959761, 66121795, 48752403, 93221132, 93221132, 152870644, 184301172],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2828705, 2828705, 4092151, 5672864, 5672864, 5672864, 4092151, 5672864, 5672864, 5672864, 4092151, 6089662, 8331956, 4262466, 4262466, 2524817, 2064448]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 150175702, 150175702, 108656909, 72995599, 72995599, 72995599, 108656909, 72995599, 72995599, 72995599, 108656909, 68143290, 52942202, 93945937, 93945937, 153376124, 184646988],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2569725, 2569725, 3632797, 5500374, 5500374, 5500374, 3632797, 5500374, 5500374, 5500374, 3632797, 5906057, 7654793, 4225834, 4225834, 2516394, 2060269]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 138481591, 138481591, 97574381, 71254153, 71254153, 71254153, 97574381, 71254153, 71254153, 71254153, 97574381, 66517605, 48972554, 93363049, 93363049, 152897204, 184319342],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2809537, 2809537, 4066153, 5639090, 5639090, 5639090, 4066153, 5639090, 5639090, 5639090, 4066153, 6053712, 8293819, 4255293, 4255293, 2524374, 2064229]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 152215851, 152215851, 119764834, 73987251, 73987251, 73987251, 119764834, 73987251, 73987251, 73987251, 115173298, 69069023, 56920948, 94277858, 94277858, 153856141, 184975384],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2535728, 2535728, 3277436, 5421382, 5421382, 5421382, 3277436, 5421382, 5421382, 5421382, 3406077, 5821976, 7108751, 4209058, 4209058, 2508395, 2056300]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 139945371, 139945371, 98605763, 71965650, 71965650, 71965650, 98605763, 71965650, 71965650, 71965650, 98605763, 67181806, 49341984, 93402598, 93601197, 152941774, 184349834],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2777372, 2777372, 4022525, 5582415, 5582415, 5582415, 4022525, 5582415, 5582415, 5582415, 4022525, 5993385, 8229823, 4253294, 4243257, 2523632, 2063860]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 149834438, 149834438, 105573617, 85438068, 85438068, 85438068, 105573617, 85438068, 85438068, 85438068, 105573617, 79758659, 51837799, 94822588, 98110619, 153242883, 184555833],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2575411, 2575411, 3740072, 4669549, 4669549, 4669549, 3740072, 4669549, 4669549, 4669549, 3740072, 5013812, 7823991, 4182554, 4043470, 2518614, 2061370]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340340, 101340340, 153157503, 153157503, 132119360, 74444957, 74444957, 74444957, 139800719, 74444957, 74444957, 74444957, 139800719, 69496304, 131355278, 94431059, 94431059, 162836302, 188724320],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906852, 3906852, 2520037, 2520037, 2949341, 5384923, 5384923, 5384923, 2780550, 5384923, 5384923, 5384923, 2780550, 5783168, 2966131, 4201316, 4201316, 2358752, 2010991]⟩,
⟨0,179386387950,0,0,0,0,0,[250671239, 170456466, 202924353, 170456466, 202924353, 170456466, 250671239, 202924353, 115173298, 170456466, 250671239, 170456466, 199650387, 199650387, 170456466, 199650387, 199650387, 170456466, 250671239, 195454839, 159455108, 139593394, 139593394, 166226417, 193438316],[1445925, 2231772, 1839373, 2231772, 1839373, 2231772, 1445925, 1839373, 3406077, 2231772, 1445925, 2231772, 1878941, 1878941, 2231772, 1878941, 1878941, 2231772, 1445925, 1929648, 2415095, 2785106, 2785106, 2302260, 1954019]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 101492101, 104950001, 104950001, 104950001, 95797360, 95797360, 147084938, 147084938, 126880940, 71493277, 71493277, 71493277, 134257739, 71493277, 71493277, 71493277, 103936881, 66740834, 110923515, 93153402, 93443087, 160371303, 187664995],[3761769, 3761769, 3900432, 3761769, 3761769, 3761769, 4141321, 4141321, 2621228, 2621228, 3078064, 5620043, 5620043, 5620043, 2902352, 5620043, 5620043, 5620043, 3797018, 6033437, 3553937, 4265889, 4251248, 2399828, 2023794]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 145618361, 129133695, 125615816, 70780421, 70780421, 70780421, 132919061, 70780421, 70780421, 70780421, 132919061, 66075364, 94698049, 93204484, 93204484, 158413775, 187409158],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2652713, 3014949, 3113509, 5676826, 5676826, 5676826, 2931769, 5676826, 5676826, 5676826, 2931769, 6093879, 4187822, 4263307, 4263307, 2432448, 2026886]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 120648180, 120648180, 129133695, 146945235, 131589605, 110085919, 110085919, 110085919, 129133695, 110085919, 110085919, 110085919, 129133695, 102768068, 61156460, 99227264, 106360624, 154367136, 185324974],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3252687, 3252687, 3014949, 2623556, 2960982, 3583079, 3583079, 3583079, 3014949, 3583079, 3583079, 3583079, 3014949, 3846459, 6600681, 3996235, 3712690, 2499880, 2052075]⟩]
private theorem success : checkAll pk1_30_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_8_0 lg mn ≤ 107244918507001583 := by decide +kernel
theorem cert : Cert pk1_30_10_8_0 ![5000000000000,1490000000000,0,0] 107244918507001583 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_8_0 107244918507001583 ≤ 109696827878994761 := by decide +kernel
end pk1_30_10_8_0_v

namespace pk1_30_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260273,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,182573063],
![0,0,0,0],
![0,9417338066,5695142834,0],
![0,71471904425,0,0],
![0,0,0,0],
![0,0,0,1446209557],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5351147314,596871035,274034784],
![0,0,0,0],
![703267091318,273822253600,22341954746,590198034],
![6029120474122,219180485401,46347792380,961404048],
![608244622180,925723708291,0,0],
![42737673239487,0,66193243923,0],
![39141097520010,0,12920058980,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2187923837883,125005808591,32264312020,339402529]
  | some i => match i.val with
    | 1 => ![379918035610,109993387260,10693793051,451680090]
    | 3 => ![375235372367,110156301416,10657332165,457173723]
    | 4 => ![375235372367,110156301416,10657332165,457173723]
    | 5 => ![1387025989818,106107383013,17541746042,586741460]
    | 7 => ![1516963990883,106904294380,18434749355,524878205]
    | 9 => ![1393648436423,106071118573,17625500268,583588805]
    | 10 => ![1638928910693,107416151645,18818888279,514115583]
    | 12 => ![1399906775633,106133742489,17704647740,580608885]
    | 13 => ![1537567823883,108251286586,19445649493,515068980]
    | 15 => ![4530005171783,104904268292,15703720227,622121255]
    | 16 => ![6204651690324,182792209169,69036382858,294914932]
    | 17 => ![5145658679124,106355621585,17983133201,538202209]
    | 18 => ![3134466272883,106191856835,17777591209,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403612, 64403612, 70556801, 70556801, 92156945, 51927418, 51927418, 51927418, 97514907, 51927418, 51927418, 51927418, 97668614, 50200656, 38966569, 88738711, 89180419, 151690028, 183493472],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259484, 6259484, 5694639, 5694639, 4316250, 7809861, 7809861, 7809861, 4068668, 7809861, 7809861, 7809861, 4062166, 8082109, 10470719, 4489009, 4466685, 2544490, 2074210]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64191630, 64191630, 70179605, 70179605, 91956611, 51814536, 51814536, 51814536, 97146479, 51814536, 51814536, 51814536, 97146479, 50095278, 38851026, 88684097, 89142636, 151676088, 183483935],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6281261, 6281261, 5724685, 5724685, 4326375, 7827658, 7827658, 7827658, 4084253, 7827658, 7827658, 7827658, 4084253, 8099331, 10503302, 4491769, 4468595, 2544723, 2074325]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64191630, 64191630, 70179605, 70179605, 91956611, 51814536, 51814536, 51814536, 97146479, 51814536, 51814536, 51814536, 97146479, 50095278, 38851026, 88684097, 89142636, 151676088, 183483935],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6281261, 6281261, 5724685, 5724685, 4326375, 7827658, 7827658, 7827658, 4084253, 7827658, 7827658, 7827658, 4084253, 8099331, 10503302, 4491769, 4468595, 2544723, 2074325]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 101986842, 101986842, 111730786, 111730786, 127675163, 71940779, 71940779, 71940779, 135098138, 71940779, 71940779, 71940779, 138568318, 68883649, 51579061, 94700290, 95879192, 153211667, 184534477],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3879505, 3879505, 3525850, 3525850, 3055812, 5584396, 5584396, 5584396, 2883885, 5584396, 5584396, 5584396, 2807631, 5838813, 7864784, 4187727, 4137859, 2519134, 2061629]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178722, 107178722, 122197826, 122197826, 132581774, 74705495, 74705495, 74705495, 140290017, 74705495, 74705495, 74705495, 143760198, 71464584, 54785345, 96215812, 96804584, 153598490, 184799117],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684227, 3684227, 3209271, 3209271, 2939180, 5364170, 5364170, 5364170, 2769798, 5364170, 5364170, 5364170, 2693544, 5622328, 7391534, 4123620, 4098715, 2512688, 2058430]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 102473783, 102473783, 112264250, 112264250, 128135349, 72200079, 72200079, 72200079, 135585079, 72200079, 72200079, 72200079, 139055259, 69125713, 51742473, 94777530, 95965984, 153231382, 184547965],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3858907, 3858907, 3507289, 3507289, 3042919, 5563742, 5563742, 5563742, 2873185, 5563742, 5563742, 5563742, 2796931, 5816827, 7839020, 4184460, 4134188, 2518806, 2061466]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412088, 109412088, 132022617, 132022617, 134692428, 75894780, 75894780, 75894780, 129133695, 75894780, 75894780, 75894780, 145993564, 72574812, 57794893, 97202655, 97202655, 153961579, 185047518],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606523, 3606523, 2951467, 2951467, 2892800, 5281264, 5281264, 5281264, 3014949, 5281264, 5281264, 5281264, 2644468, 5533892, 6996247, 4081877, 4081877, 2506638, 2055428]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 102933945, 102933945, 112768376, 112768376, 128570227, 72445119, 72445119, 72445119, 136045240, 72445119, 72445119, 72445119, 139515421, 69354463, 51896898, 94850523, 96048002, 153250013, 184560711],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3839442, 3839442, 3489750, 3489750, 3030735, 5544223, 5544223, 5544223, 2863074, 5544223, 5544223, 5544223, 2786820, 5796051, 7814673, 4181372, 4130719, 2518495, 2061312]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 113056046, 113056046, 123857557, 123857557, 138136169, 77835216, 77835216, 77835216, 129133695, 77835216, 77835216, 77835216, 149637522, 74386259, 55293756, 96456125, 97852149, 153659828, 184841080],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3479741, 3479741, 3162770, 3162770, 2817127, 5146950, 5146950, 5146950, 3014949, 5146950, 5146950, 5146950, 2578693, 5389599, 7318917, 4113455, 4054403, 2511666, 2057923]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300644, 91300644, 136298409, 136298409, 117576119, 66250296, 66250296, 66250296, 124411940, 66250296, 66250296, 66250296, 127882120, 63571435, 129133695, 93974502, 93974502, 162568278, 188664769],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359528, 4359528, 2857510, 2857510, 3338757, 6077990, 6077990, 6077990, 3147238, 6077990, 6077990, 6077990, 3050014, 6344973, 3014949, 4224390, 4224390, 2363218, 2011711]⟩,
⟨0,182791420471,0,0,0,0,0,[202924353, 202924353, 250671239, 250671239, 202924353, 250671239, 250671239, 250671239, 202924353, 250671239, 146945235, 202924353, 202924353, 202924353, 115173298, 202924353, 202924353, 146945235, 129133695, 170456466, 170456466, 149241510, 149241510, 167553680, 194346342],[1839373, 1839373, 1445925, 1445925, 1839373, 1445925, 1445925, 1445925, 1839373, 1445925, 2623556, 1839373, 1839373, 1839373, 3406077, 1839373, 1839373, 2623556, 3014949, 2231772, 2231772, 2585292, 2585292, 2280143, 1943045]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553046, 104553046, 150816964, 150816964, 130100367, 73307303, 73307303, 73307303, 115173298, 73307303, 73307303, 73307303, 141134522, 70159335, 144325266, 96336588, 96336588, 164401071, 191197450],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775580, 3775580, 2559039, 2559039, 2993707, 5475545, 5475545, 5475545, 3406077, 5475545, 5475545, 5475545, 2751241, 5726299, 2681128, 4118511, 4118511, 2332677, 1981102]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358034, 103358034, 149507779, 146945235, 115173298, 72670950, 72670950, 72670950, 129133695, 72670950, 72670950, 72670950, 139939510, 69565283, 94698049, 96123591, 96123591, 158413775, 188093419],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821503, 3821503, 2580855, 2623556, 3406077, 5526234, 5526234, 5526234, 3014949, 5526234, 5526234, 5526234, 2777501, 5776903, 4187822, 4127521, 4127521, 2432448, 2018616]⟩,
⟨82362,125005027372,32263127199,0,0,0,0,[176246472, 176246472, 176246472, 176246472, 176246472, 176246472, 170456466, 172132459, 176246472, 176246472, 146945235, 117521479, 117521479, 117521479, 146945235, 117521479, 117521479, 117521479, 146945235, 111434418, 71341627, 104041512, 111135737, 155595930, 186165634],[2161795, 2161795, 2161795, 2161795, 2161795, 2161795, 2231772, 2211516, 2161795, 2161795, 2623556, 3340288, 3340288, 3340288, 2623556, 3340288, 3340288, 3340288, 2623556, 3536161, 5632123, 3793378, 3546553, 2479403, 2041915]⟩]
private theorem success : checkAll pk1_30_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_12_12_0 lg mn ≤ 116066347791247330 := by decide +kernel
theorem cert : Cert pk1_30_12_12_0 ![5000000000000,1490000000000,0,0] 116066347791247330 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_12_12_0 116066347791247330 ≤ 118611439076316336 := by decide +kernel
end pk1_30_12_12_0_v

namespace pk1_30_14_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,118066090],
![0,0,0,0],
![186496672008,7072518976,3278319253,0],
![0,2760260417,0,0],
![0,0,0,0],
![0,83663835028,0,1506993074],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1106560808,0],
![0,2977738146,0,193665666],
![729768195346,1418344381218,69389742300,1685493321],
![6029120474123,0,0,0],
![618629410612,0,0,0],
![42727288451055,0,78412708987,0],
![39141097520011,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001845,110919900571,28942583957,396754786]
  | some i => match i.val with
    | 1 => ![379918035609,99763694089,12983544709,451680112]
    | 3 => ![375235373556,99919360687,12948702213,457173642]
    | 4 => ![375235373556,99919360687,12948702213,457173642]
    | 5 => ![1059475219845,96882540600,16262973241,605066970]
    | 7 => ![1229270945606,97554212014,16962410579,573715452]
    | 9 => ![1068396928406,96833973250,16399923381,598145990]
    | 10 => ![1390513511820,97964581339,17282713964,562571435]
    | 12 => ![1083368437106,109493638151,16629736902,588495990]
    | 13 => ![1184513961296,99161312795,20981328185,531950850]
    | 15 => ![4407039337586,98153980982,17430553552,557427644]
    | 16 => ![5312482055306,175040272656,63821432017,232322828]
    | 17 => ![3579021542062,96932524446,16477160752,594241600]
    | 18 => ![3295881304946,96672351097,16246908115,605879500]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99762904992,12982536564,127574842,3058623,88188923,4516796,[64811728, 64694519, 64811728, 64811728, 64811728, 64811728, 73917747, 73917747, 83045662, 83045662, 89350850, 50346275, 50346275, 50346275, 94545667, 50346275, 50346275, 50346275, 94713540, 50197709, 38966569, 88738711, 89904746, 151690028, 183493472],[6217559, 6229600, 6217559, 6217559, 6217559, 6217559, 5426919, 5426919, 4811929, 4811929, 4458071, 8059150, 8059150, 8059150, 4195523, 8059150, 8059150, 8059150, 4187167, 8082574, 10470719, 4489009, 4430077, 2544490, 2074210]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 73395611, 73395611, 82587849, 82587849, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50097009, 38851026, 88684097, 89868640, 151676088, 183483935],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 5468510, 5468510, 4839175, 4839175, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8099031, 10503302, 4491769, 4431902, 2544723, 2074325]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 73395611, 73395611, 82587849, 82587849, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50097009, 38851026, 88684097, 89868640, 151676088, 183483935],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 5468510, 5468510, 4839175, 4839175, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8099031, 10503302, 4491769, 4431902, 2544723, 2074325]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552116, 94552116, 115173298, 121819684, 107369688, 60499304, 60499304, 60499304, 113612112, 60499304, 60499304, 60499304, 120045605, 59675827, 48752403, 93303118, 93303118, 152870644, 184301172],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195197, 4195197, 3406077, 3219865, 3677583, 6676493, 6676493, 6676493, 3460394, 6676493, 6676493, 6676493, 3269569, 6771493, 8331956, 4258322, 4258322, 2524817, 2064448]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618612, 98618612, 128921779, 128921779, 111212751, 62664745, 62664745, 62664745, 117678608, 62664745, 62664745, 62664745, 124112101, 61697322, 52942202, 94027923, 94027923, 153376124, 184646988],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021981, 4021981, 3020886, 3020886, 3543873, 6438116, 6438116, 6438116, 3335886, 6438116, 6438116, 6438116, 3155639, 6538285, 7654793, 4221690, 4221690, 2516394, 2060269]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 95348338, 95348338, 122691978, 122691978, 108122162, 60923298, 60923298, 60923298, 114408334, 60923298, 60923298, 60923298, 120841827, 60071636, 48972554, 93445035, 93445035, 152897204, 184319342],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4160314, 4160314, 3195426, 3195426, 3651402, 6627580, 6627580, 6627580, 3432692, 6627580, 6627580, 6627580, 3247262, 6725831, 8293819, 4251150, 4251150, 2524374, 2064229]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480842, 100480842, 130961928, 130961928, 112972659, 63656396, 63656396, 63656396, 115173298, 63656396, 63656396, 63656396, 125974330, 62623054, 56920948, 94359844, 94359844, 153856141, 184975384],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943209, 3943209, 2974775, 2974775, 3482642, 6336245, 6336245, 6336245, 3406077, 6336245, 6336245, 6336245, 3103465, 6442399, 7108751, 4204915, 4204915, 2508395, 2056300]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684463, 96684463, 124155758, 124155758, 109384873, 61634795, 61634795, 61634795, 115744459, 61634795, 61634795, 61634795, 122177952, 60735837, 49341984, 93642885, 93683184, 152941774, 184349834],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103796, 4103796, 3154415, 3154415, 3607470, 6545499, 6545499, 6545499, 3390075, 6545499, 6545499, 6545499, 3209828, 6649206, 8229823, 4241150, 4239113, 2523632, 2063860]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 109302485, 109302485, 134044825, 134044825, 133294715, 75107214, 75107214, 75107214, 115173298, 75107214, 75107214, 75107214, 146945235, 73312691, 51837799, 94822588, 98192605, 153242883, 184555833],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3610336, 3610336, 2907031, 2907031, 2923514, 5335778, 5335778, 5335778, 3406077, 5335778, 5335778, 5335778, 2623556, 5475115, 7823991, 4182554, 4040002, 2518614, 2061370]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340372, 101340372, 131903579, 131903579, 113784963, 64114103, 64114103, 64114103, 120400368, 64114103, 64114103, 64114103, 126833861, 63050335, 131355278, 94513045, 94513045, 162836302, 188463770],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906851, 3906851, 2954083, 2954083, 3454380, 6289225, 6289225, 6289225, 3259630, 6289225, 6289225, 6289225, 3079383, 6398505, 2966131, 4197172, 4197172, 2358752, 2014140]⟩,
⟨0,175039483465,0,0,0,0,0,[291553492, 291553492, 250671239, 291553492, 250671239, 291553492, 202924353, 202924353, 170456466, 250671239, 202924353, 207739114, 207739114, 207739114, 146945235, 207739114, 207739114, 207739114, 115173298, 197128019, 153697546, 142586495, 142586495, 165531794, 192963100],[1236309, 1236309, 1445925, 1236309, 1445925, 1236309, 1839373, 1839373, 2231772, 1445925, 1839373, 1799698, 1799698, 1799698, 2623556, 1799698, 1799698, 1799698, 3406077, 1909426, 2511038, 2719335, 2719335, 2313835, 1959762]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797392, 95797392, 125831015, 125831015, 108546542, 61162423, 61162423, 61162423, 114857388, 61162423, 61162423, 61162423, 121290881, 60294865, 110923515, 93525074, 93525074, 160371303, 187404444],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141319, 4141319, 3107480, 3107480, 3636637, 6599993, 6599993, 6599993, 3417068, 6599993, 6599993, 6599993, 3234681, 6700078, 3553937, 4247104, 4247104, 2399828, 2026943]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94279473, 94458714, 124364438, 124364438, 107281418, 60449567, 60449567, 60449567, 113518710, 60449567, 60449567, 60449567, 119952203, 59629396, 103936881, 93286470, 93286470, 159528398, 187148608],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4208977, 4199918, 3148569, 3148569, 3680654, 6682231, 6682231, 6682231, 3463644, 6682231, 6682231, 6682231, 3272186, 6776850, 3797018, 4259164, 4259164, 2413874, 2030035]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 141167312, 141167312, 170967790, 170967790, 146945235, 99755064, 99755064, 99755064, 170456466, 99755064, 99755064, 99755064, 170456466, 96322100, 61156460, 99227264, 106442611, 154367136, 185324974],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 2750521, 2750521, 2225592, 2225592, 2623556, 3973909, 3973909, 3973909, 2231772, 3973909, 3973909, 3973909, 2231772, 4119124, 6600681, 3996235, 3709838, 2499880, 2052075]⟩]
private theorem success : checkAll pk1_30_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_12_0 lg mn ≤ 106278499257714498 := by decide +kernel
theorem cert : Cert pk1_30_14_12_0 ![5000000000000,1490000000000,0,0] 106278499257714498 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_12_0 106278499257714498 ≤ 108730408629707676 := by decide +kernel
end pk1_30_14_12_0_v

namespace pk1_30_14_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,115661311],
![0,0,0,0],
![582620063953,16549453474,4943673433,0],
![0,2949844821,0,0],
![0,107756883078,0,0],
![0,0,0,1260404635],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1274068487,0],
![0,3046685510,0,168021535],
![448717934616,454961042189,19481419203,629896974],
![6641314011986,0,55983652777,983983946],
![42637064435148,0,0,0],
![0,689580511955,70551245449,0],
![39148176997450,239834694300,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001847,112342676534,28652148738,396754786]
  | some i => match i.val with
    | 1 => ![379918035611,99693326505,12999294828,451680044]
    | 3 => ![375235368612,99919357732,12948702112,457173542]
    | 4 => ![375235368612,99919357732,12948702099,457173542]
    | 5 => ![1059475219847,96882782458,16262973208,605913356]
    | 7 => ![1229270945607,97554212014,16962410868,576120860]
    | 9 => ![1068396928407,96833724108,16399923340,599913900]
    | 10 => ![1390513511819,97964581339,17282713968,562572260]
    | 12 => ![1083368437107,109493638151,16629736886,590192490]
    | 13 => ![1184513961297,99161312194,20981328120,531950880]
    | 15 => ![4380034020883,98153980982,17430553551,557427644]
    | 16 => ![5254630774847,158585625179,63816674433,433060210]
    | 17 => ![3611576685751,96932524446,16477160618,596646410]
    | 18 => ![2806395268407,96865403994,16246908029,606725368]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99692539816,12998286672,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 73917747, 73917747, 114286355, 114286355, 98587687, 55550914, 55550914, 55550914, 104319529, 55550914, 55550914, 55550914, 111726904, 55540502, 41806058, 97221142, 98116085, 151744844, 183545392],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 5426919, 5426919, 3436936, 3436936, 4023290, 7285118, 7285118, 7285118, 3783705, 7285118, 7285118, 7285118, 3525985, 7286458, 9747562, 4081095, 4043238, 2543577, 2073582]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 73395611, 73395611, 113964109, 113964109, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41690515, 97166528, 98063657, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 5468510, 5468510, 3448147, 3448147, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9775617, 4083405, 4045456, 2543809, 2073698]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 73395611, 73395611, 113964109, 113964109, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 103936881, 55394281, 41690515, 97166528, 98063657, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 5468510, 5468510, 3448147, 3448147, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3797018, 7305281, 9775617, 4083405, 4045456, 2543809, 2073698]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552116, 94552116, 129133695, 129133695, 116519986, 65655182, 65655182, 65655182, 123294404, 65655182, 65655182, 65655182, 130701779, 64973099, 51591892, 101498135, 101498135, 152925460, 184353092],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195197, 4195197, 3014949, 3014949, 3368347, 6132042, 6132042, 6132042, 3178548, 6132042, 6132042, 6132042, 2980491, 6200981, 7862761, 3900177, 3900177, 2523903, 2063821]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618612, 98618612, 139529131, 139529131, 120363048, 67820623, 67820623, 67820623, 127360900, 67820623, 67820623, 67820623, 103936881, 66994594, 55781691, 102222941, 102222941, 153430940, 184698908],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021981, 4021981, 2786518, 2786518, 3260676, 5935364, 5935364, 5935364, 3064617, 5935364, 5935364, 5935364, 3797018, 6010389, 7255409, 3869518, 3869518, 2515480, 2059641]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 95348338, 95348338, 129133695, 129133695, 117272459, 66079176, 66079176, 66079176, 124090625, 66079176, 66079176, 66079176, 131498000, 65368909, 51812043, 101640052, 101640052, 152952020, 184371262],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4160314, 4160314, 3014949, 3014949, 3347265, 6093533, 6093533, 6093533, 3156240, 6093533, 6093533, 6093533, 2962995, 6160320, 7828051, 3894174, 3894174, 2523461, 2063601]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480842, 100480842, 141569280, 141569280, 122122957, 68812274, 68812274, 68812274, 129223129, 68812274, 68812274, 68812274, 136630504, 67920327, 59760437, 102554861, 102554861, 153910957, 185027304],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943209, 3943209, 2741688, 2741688, 3211368, 5845296, 5845296, 5845296, 3012983, 5845296, 5845296, 5845296, 2850213, 5926308, 6761732, 3855478, 3855478, 2507481, 2055672]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684463, 96684463, 137410190, 137410190, 118535171, 66790673, 66790673, 66790673, 125426750, 66790673, 66790673, 66790673, 132834125, 66033110, 52181473, 101878201, 101878201, 152996590, 184401754],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103796, 4103796, 2833080, 2833080, 3311887, 6028910, 6028910, 6028910, 3118806, 6028910, 6028910, 6028910, 2933635, 6097717, 7769806, 3884100, 3884100, 2522718, 2063233]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 109302485, 109302485, 165127332, 165127332, 142445013, 78889904, 78889904, 78889904, 150726700, 78889904, 78889904, 78889904, 158134075, 78609963, 54677288, 103305019, 106387622, 153297699, 184607753],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3610336, 3610336, 2320575, 2320575, 2722444, 5073946, 5073946, 5073946, 2560543, 5073946, 5073946, 5073946, 2437109, 5093323, 7406968, 3823746, 3711751, 2517701, 2060743]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340372, 101340372, 142510931, 142510931, 122935260, 69269981, 69269981, 69269981, 130082659, 69269981, 69269981, 69269981, 137490034, 68347608, 133528401, 102708062, 102708062, 162810723, 188515690],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906851, 3906851, 2720996, 2720996, 3188610, 5803724, 5803724, 5803724, 2994096, 5803724, 5803724, 5803724, 2831326, 5887499, 2918379, 3848997, 3848997, 2359178, 2013513]⟩,
⟨0,158584844754,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 250671239, 236630024, 236630024, 170456466, 202924353, 129133695, 212880262, 212880262, 170456466, 170456466, 202924353, 202924353, 212880262, 202924353, 202411541, 155109524, 150776582, 150776582, 165414387, 192897197],[1839373, 1839373, 1839373, 1839373, 1839373, 1445925, 1561628, 1561628, 2231772, 1839373, 3014949, 1757333, 1757333, 2231772, 2231772, 1839373, 1839373, 1757333, 1839373, 1845571, 2487509, 2559712, 2559712, 2315792, 1960559]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797392, 95797392, 136438367, 136438367, 117696840, 66318301, 66318301, 66318301, 124539679, 66318301, 66318301, 66318301, 131947054, 65592138, 114566319, 101720091, 101720091, 160523035, 187456364],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141319, 4141319, 2854435, 2854435, 3335375, 6071814, 6071814, 6071814, 3143659, 6071814, 6071814, 6071814, 2953128, 6137768, 3427195, 3890788, 3890788, 2397300, 2026315]⟩,
⟨44896,96864614221,10498175492,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458714, 94458714, 129133695, 134971790, 116431716, 65605445, 65605445, 65605445, 123201001, 65605445, 65605445, 65605445, 129133695, 64926668, 94698049, 101481487, 101481487, 158126020, 187200528],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199918, 4199918, 3014949, 2886662, 3370820, 6136560, 6136560, 6136560, 3181165, 6136560, 6136560, 6136560, 3014949, 6205751, 4187822, 3900881, 3900881, 2437243, 2029407]⟩,
⟨73618,112341888502,28651007721,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 144604497, 144604497, 170456466, 202924353, 146945235, 95749193, 95749193, 95749193, 170456466, 95749193, 95749193, 95749193, 146945235, 95749193, 63995949, 107709695, 114336659, 154421952, 185376894],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 2674992, 2674992, 2231772, 1839373, 2623556, 4143358, 4143358, 4143358, 2231772, 4143358, 4143358, 4143358, 2623556, 4143358, 6301363, 3665753, 3435185, 2498966, 2051447]⟩]
private theorem success : checkAll pk1_30_14_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_4_0 lg mn ≤ 107697564929132048 := by decide +kernel
theorem cert : Cert pk1_30_14_4_0 ![5000000000000,1490000000000,0,0] 107697564929132048 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_4_0 107697564929132048 ≤ 110149474301125226 := by decide +kernel
end pk1_30_14_4_0_v

namespace pk1_30_14_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![92809644018,15307907367,0,121709384],
![0,0,0,0],
![181688158005,0,4976667865,0],
![0,0,0,0],
![0,71082925455,0,0],
![0,0,0,1251116501],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7605254708,0,352394588],
![641767065332,495137687637,20020574706,1778997678],
![6029120474122,0,48849464011,0],
![43345917861666,925684958617,0,0],
![0,0,78340624766,0],
![39141097520010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001847,110919896237,28942583802,396754819]
  | some i => match i.val with
    | 1 => ![379918035611,99763705787,12983544632,451680272]
    | 3 => ![375235373988,99919357732,12948702256,457173575]
    | 4 => ![375235373988,99919357732,12948702256,457173575]
    | 5 => ![1059475219847,96882540601,16262973526,604828034]
    | 7 => ![1229270945607,97554212014,16962410519,573715452]
    | 9 => ![1068396928407,96833973251,16399923431,597013080]
    | 10 => ![1390513511819,97964581339,17282714116,562571435]
    | 12 => ![1083368437107,109493638151,16629737216,588495990]
    | 13 => ![1184513961297,99161309408,20981328481,531950850]
    | 15 => ![4407039337587,98153980982,17430553552,557427644]
    | 16 => ![5447941941563,177290618838,62190539091,290189633]
    | 17 => ![3579021542061,96932524446,16477160605,590598725]
    | 18 => ![3295881304947,96672545736,16246908206,606287695]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99762904992,12982536564,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 63175389, 63175389, 91649605, 91649605, 78364166, 55604320, 55604320, 55604320, 78364166, 55604320, 55604320, 55604320, 78364166, 51908079, 38966569, 88738711, 89979445, 151690028, 183493472],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6385658, 6385658, 4341891, 4341891, 5110337, 7278243, 7278243, 7278243, 5110337, 7278243, 7278243, 7278243, 5110337, 7812910, 10470719, 4489009, 4426302, 2544490, 2074210]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 62783940, 62783940, 91191792, 91191792, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51807378, 38851026, 88684097, 89943339, 151676088, 183483935],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6425871, 6425871, 4365030, 4365030, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7828787, 10503302, 4491769, 4428127, 2544723, 2074325]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 62783940, 62783940, 91191792, 91191792, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51807378, 38851026, 88684097, 89943339, 151676088, 183483935],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6425871, 6425871, 4365030, 4365030, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7828787, 10503302, 4491769, 4428127, 2544723, 2074325]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552099, 94552099, 130423627, 130423627, 111517543, 65757349, 65757349, 65757349, 111517543, 65757349, 65757349, 65757349, 111517543, 61386196, 48752403, 93364206, 93377817, 152870644, 184301172],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195198, 4195198, 2986604, 2986604, 3533269, 6122763, 6122763, 6122763, 3533269, 6122763, 6122763, 6122763, 3533269, 6574178, 8331956, 4255235, 4254547, 2524817, 2064448]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618595, 98618595, 139739286, 139739286, 120544320, 67922790, 67922790, 67922790, 125712144, 67922790, 67922790, 67922790, 125712144, 63407691, 52942202, 94102622, 94102622, 153376124, 184646988],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021982, 4021982, 2781900, 2781900, 3255597, 5926084, 5926084, 5926084, 3110810, 5926084, 5926084, 5926084, 3110810, 6361794, 7654793, 4217915, 4217915, 2516394, 2060269]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 95348321, 95348321, 131295921, 131295921, 112263390, 66181344, 66181344, 66181344, 112263390, 66181344, 66181344, 66181344, 112263390, 61782006, 48972554, 93468265, 93519734, 152897204, 184319342],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4160315, 4160315, 2967436, 2967436, 3507319, 6084253, 6084253, 6084253, 3507319, 6084253, 6084253, 6084253, 3507319, 6528799, 8293819, 4249976, 4247374, 2524374, 2064229]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480824, 100480824, 141779435, 141779435, 122304229, 68914442, 68914442, 68914442, 129414940, 68914442, 68914442, 68914442, 115173298, 64333424, 56920948, 94434543, 94434543, 153856141, 184975384],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2737070, 2737070, 3206290, 5836016, 5836016, 5836016, 3008769, 5836016, 5836016, 5836016, 3406077, 6266695, 7108751, 4201139, 4201139, 2508395, 2056300]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684445, 96684445, 132759701, 132759701, 113514982, 66892840, 66892840, 66892840, 113514982, 66892840, 66892840, 66892840, 113514982, 62446207, 49341984, 93642885, 93757883, 152941774, 184349834],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103797, 4103797, 2935270, 2935270, 3463773, 6019631, 6019631, 6019631, 3463773, 6019631, 6019631, 6019631, 3463773, 6460566, 8229823, 4241150, 4235338, 2523632, 2063860]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 106781762, 106781762, 142648768, 142648768, 121970539, 80365259, 80365259, 80365259, 121970539, 80365259, 80365259, 80365259, 121970539, 75023060, 51837799, 94822588, 98267304, 153242883, 184555833],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3698038, 3698038, 2717967, 2717967, 3215639, 4971824, 4971824, 4971824, 3215639, 4971824, 4971824, 4971824, 3215639, 5341603, 7823991, 4182554, 4036842, 2518614, 2061370]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340355, 101340355, 142721087, 142721087, 123116532, 69372148, 69372148, 69372148, 130274470, 69372148, 69372148, 69372148, 130274470, 64760705, 131355278, 94587744, 94587744, 162836302, 188463770],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906851, 3906851, 2716378, 2716378, 3183531, 5794444, 5794444, 5794444, 2989881, 5794444, 5794444, 5794444, 2989881, 6222800, 2966131, 4193397, 4193397, 2358752, 2014140]⟩,
⟨0,177289830141,0,0,0,0,0,[202924353, 202924353, 202182651, 202924353, 202182651, 250671239, 202924353, 202924353, 170456466, 146945235, 168571830, 202924353, 202924353, 202924353, 250671239, 202924353, 202924353, 202924353, 202924353, 194124826, 157040092, 140971149, 140971149, 165935056, 193238986],[1839373, 1839373, 1848337, 1839373, 1848337, 1445925, 1839373, 1839373, 2231772, 2623556, 2263177, 1839373, 1839373, 1839373, 1445925, 1839373, 1839373, 1839373, 1839373, 1945722, 2455338, 2754831, 2754831, 2307115, 1956428]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797374, 95797374, 136648522, 136648522, 117878111, 66420468, 66420468, 66420468, 124731490, 66420468, 66420468, 66420468, 115173298, 62005235, 110923515, 93599772, 93599772, 160371303, 187404444],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141320, 4141320, 2849817, 2849817, 3330296, 6062534, 6062534, 6062534, 3138285, 6062534, 6062534, 6062534, 3406077, 6505867, 3553937, 4243329, 4243329, 2399828, 2026943]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458697, 93813385, 129133695, 135181945, 116612987, 65707612, 65707612, 65707612, 123392812, 65707612, 65707612, 65707612, 123392812, 61339765, 103936881, 93278097, 93361169, 159528398, 184379295],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4232533, 3014949, 2882044, 3365741, 6127280, 6127280, 6127280, 3175791, 6127280, 6127280, 6127280, 3175791, 6579535, 3797018, 4259587, 4255388, 2413874, 2063504]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 138352409, 138352409, 118876823, 129133695, 136699354, 105013110, 105013110, 105013110, 115173298, 105013110, 105013110, 105013110, 146945235, 98032469, 61156460, 99227264, 106517309, 154367136, 185324974],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 2812376, 2812376, 3302315, 3014949, 2848700, 3759573, 3759573, 3759573, 3406077, 3759573, 3759573, 3759573, 2623556, 4046775, 6600681, 3996235, 3707239, 2499880, 2052075]⟩]
private theorem success : checkAll pk1_30_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_8_0 lg mn ≤ 106791165333981801 := by decide +kernel
theorem cert : Cert pk1_30_14_8_0 ![5000000000000,1490000000000,0,0] 106791165333981801 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_8_0 106791165333981801 ≤ 109243074705974979 := by decide +kernel
end pk1_30_14_8_0_v

namespace pk1_30_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,36220614241,0,206957936],
![0,0,0,0],
![612881545067,0,9466335502,0],
![0,1223565861,0,0],
![424821048616,0,0,0],
![0,99574691365,0,797090532],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9904447882,0,242295400],
![0,0,0,0],
![0,160777925443,18006487231,593696181],
![6797304475437,271107317504,59579782614,1121087961],
![40299213726966,0,0,0],
![0,950802749650,60183893501,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001844,110919896237,28942583665,396754786]
  | some i => match i.val with
    | 1 => ![379917954009,99919367797,12948702492,451680044]
    | 3 => ![375235374034,99919367797,12948702492,457173542]
    | 4 => ![375235374034,99919367797,12948702492,457173542]
    | 5 => ![1059475219844,96882613814,16262973200,619125330]
    | 7 => ![1229270945605,97554212014,16962410587,573715771]
    | 9 => ![1068396928405,96834046464,16399923667,609359011]
    | 10 => ![1390513517242,97964581339,17282714352,562571951]
    | 12 => ![1083368437105,109493638151,16629737012,593513909]
    | 13 => ![1184513961295,99161313045,20981328112,531950155]
    | 15 => ![4407039337585,98153980982,17430553552,557428501]
    | 16 => ![5276120469625,169081941566,64259211572,288782275]
    | 17 => ![3579021547484,96932554170,16477160608,602856841]
    | 18 => ![3479387687542,96672407130,16246908025,620404838]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 130184903, 69396316, 69396316, 69396316, 130184903, 64783266, 46630904, 103628210, 103628226, 145831568, 177983010],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2991849, 5792249, 5792249, 5792249, 2991849, 6220483, 8719835, 3810075, 3810074, 2648028, 2140808]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 103628210, 103628226, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 103628210, 103628226, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 163880881, 163880881, 141369747, 79657217, 79657217, 79657217, 149588918, 79657217, 79657217, 79657217, 129133695, 74362084, 56416738, 106821510, 107062703, 147012184, 178800247],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2341346, 2341346, 2746072, 5020834, 5020834, 5020834, 2579503, 5020834, 5020834, 5020834, 3014949, 5391525, 7173659, 3696655, 3688263, 2622440, 2130931]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 168335896, 168335896, 145212809, 81822658, 81822658, 81822658, 153655415, 81822658, 81822658, 81822658, 153655415, 76383579, 60606537, 107787493, 107787509, 147517664, 179146063],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2267109, 2267109, 2661625, 4884714, 4884714, 4884714, 2511740, 4884714, 4884714, 4884714, 2511740, 5247430, 6664123, 3663046, 3663046, 2614017, 2126752]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 146945235, 146945235, 142122220, 80081211, 80081211, 80081211, 146945235, 80081211, 80081211, 80081211, 150385140, 74757894, 56636889, 106725880, 107204621, 147038744, 178818417],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2623556, 2623556, 2729537, 4991486, 4991486, 4991486, 2623556, 4991486, 4991486, 4991486, 2566235, 5359996, 7145318, 3699982, 3683326, 2621998, 2130712]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 170376045, 170376045, 146972718, 82814309, 82814309, 82814309, 146945235, 82814309, 82814309, 82814309, 155517644, 77309312, 64585283, 108119414, 108119430, 147997681, 179474459],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2233112, 2233112, 2623098, 4825698, 4825698, 4825698, 2623556, 4825698, 4825698, 4825698, 2480708, 5183352, 6240821, 3651498, 3651497, 2606018, 2122783]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 166216955, 166216955, 143384932, 80792708, 80792708, 80792708, 151721265, 80792708, 80792708, 80792708, 151721265, 75422095, 57006319, 107442754, 107442769, 147083314, 178848909],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2302418, 2302418, 2701791, 4946009, 4946009, 4946009, 2543970, 4946009, 4946009, 4946009, 2543970, 5313982, 7097761, 3675040, 3675040, 2621255, 2130343]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 193934097, 193934097, 166119006, 88771296, 88771296, 88771296, 166119006, 88771296, 88771296, 88771296, 166119006, 87998948, 59502134, 109909862, 111952190, 147384423, 179054908],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 1948027, 1948027, 2304050, 4487362, 4487362, 4487362, 2304050, 4487362, 4487362, 4487362, 2304050, 4526397, 6791531, 3589204, 3518147, 2616238, 2127853]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340340, 101340340, 171317696, 170456466, 147785022, 83272016, 83272016, 83272016, 156377174, 83272016, 83272016, 83272016, 156377174, 77736593, 139019613, 108272615, 108272631, 156977842, 182962845],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906852, 3906852, 2221363, 2231772, 2609562, 4798458, 4798458, 4798458, 2466385, 4798458, 4798458, 4798458, 2466385, 5153776, 2797714, 3646168, 3646167, 2456376, 2080623]⟩,
⟨0,169081138382,0,0,0,0,0,[250671239, 202924353, 202924353, 202924353, 250671239, 250671239, 146945235, 202924353, 170456466, 170456466, 170456466, 228252382, 228252382, 228252382, 202924353, 228252382, 228252382, 202924353, 250671239, 146945235, 160464643, 156799722, 156799738, 159565086, 187388119],[1445925, 1839373, 1839373, 1839373, 1445925, 1445925, 2623556, 1839373, 2231772, 2231772, 2231772, 1630663, 1630663, 1630663, 1839373, 1630663, 1630663, 1839373, 1445925, 2623556, 2398273, 2459344, 2459344, 2413263, 2027140]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 165245132, 165245132, 142546601, 80320336, 80320336, 80320336, 150834194, 80320336, 80320336, 80320336, 150834194, 74981123, 118587850, 106919544, 107284659, 154512843, 181903519],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2318612, 2318612, 2720212, 4974934, 4974934, 4974934, 2558752, 4974934, 4974934, 4974934, 2558752, 5344506, 3310411, 3693244, 3680541, 2497452, 2093426]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 146945235, 129133695, 141281477, 79607480, 79607480, 79607480, 129133695, 79607480, 79607480, 79607480, 115173298, 74315653, 116129333, 106410360, 107046055, 154216234, 181647683],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2623556, 3014949, 2748012, 5024277, 5024277, 5024277, 3014949, 5024277, 5024277, 5024277, 3406077, 5395223, 3379292, 3710960, 3688842, 2502394, 2096518]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 120648180, 120648180, 146945235, 129133695, 192134994, 102673817, 102673817, 102673817, 192134994, 102673817, 102673817, 102673817, 115173298, 102673817, 68820795, 114417263, 120202196, 148508676, 179824049],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3252687, 3252687, 2623556, 3014949, 1969771, 3850446, 3850446, 3850446, 1969771, 3850446, 3850446, 3850446, 3406077, 3850446, 5844522, 3432381, 3265182, 2597503, 2118558]⟩]
private theorem success : checkAll pk1_30_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_0_0 lg mn ≤ 108322110934130020 := by decide +kernel
theorem cert : Cert pk1_30_18_0_0 ![5000000000000,1490000000000,0,0] 108322110934130020 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_0_0 108322110934130020 ≤ 110774020306123198 := by decide +kernel
end pk1_30_18_0_0_v

namespace pk1_30_18_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,36220614241,0,206957936],
![0,0,0,0],
![1037702593682,0,9466335502,0],
![0,1223565861,0,0],
![0,0,0,0],
![0,99574691365,0,797090532],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,242295400],
![0,9904447882,0,0],
![0,160777925443,77586269844,593696181],
![6797304475436,270929115923,0,1121087961],
![0,0,0,0],
![38171647123566,735675232044,54830986002,0],
![37615316822010,231299656082,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001847,112385419885,28643422132,396754786]
  | some i => match i.val with
    | 1 => ![379917954011,99919367797,12948702101,451680044]
    | 3 => ![375235374035,99919367797,12948702101,457173542]
    | 4 => ![375235374035,99919367797,12948702101,457173542]
    | 5 => ![1059475219847,96882533544,16262973200,619125330]
    | 7 => ![1229270945607,97554239793,16962410757,573715771]
    | 9 => ![1068396928407,96833966194,16399923358,621068321]
    | 10 => ![1390513517243,97964581339,17282713960,562571951]
    | 12 => ![1083368437107,109493638151,16629737013,593513909]
    | 13 => ![1184513961297,99161313045,20981328112,531950155]
    | 15 => ![4379222630487,98153980982,17430553552,557428501]
    | 16 => ![5211003308397,169258140484,64320862697,288782275]
    | 17 => ![3610890099683,97110755751,16477160608,602856841]
    | 18 => ![2985276412977,96843882709,16246908025,620405366]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 130184903, 69396316, 69396316, 69396316, 130184903, 64783266, 46630904, 103628210, 103628244, 139497828, 172035335],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2991849, 5792249, 5792249, 5792249, 2991849, 6220483, 8719835, 3810075, 3810073, 2787206, 2212690]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 103628210, 103628244, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 103628210, 103628244, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 163880881, 163880881, 141369747, 79657217, 79657217, 79657217, 149588918, 79657217, 79657217, 79657217, 146945235, 74362084, 56416738, 106472752, 107062722, 140678444, 172852572],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2341346, 2341346, 2746072, 5020834, 5020834, 5020834, 2579503, 5020834, 5020834, 5020834, 2623556, 5391525, 7173659, 3708789, 3688263, 2761263, 2202813]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 168335896, 168335896, 145212809, 81822658, 81822658, 81822658, 153655415, 81822658, 81822658, 81822658, 146945235, 76383579, 60606537, 107787493, 107787528, 141183924, 173198388],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2267109, 2267109, 2661625, 4884714, 4884714, 4884714, 2511740, 4884714, 4884714, 4884714, 2623556, 5247430, 6664123, 3663046, 3663045, 2750156, 2198634]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 164753175, 164753175, 142122220, 80081211, 80081211, 80081211, 150385140, 80081211, 80081211, 80081211, 150385140, 74757894, 56636889, 106377122, 107204639, 140705004, 172870742],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2326810, 2326810, 2729537, 4991486, 4991486, 4991486, 2566235, 4991486, 4991486, 4991486, 2566235, 5359996, 7145318, 3712116, 3683325, 2760680, 2202594]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 170376045, 170376045, 146972718, 82814309, 82814309, 82814309, 155517644, 82814309, 82814309, 82814309, 155517644, 77309312, 64585283, 108119414, 108119448, 141663941, 173526784],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2233112, 2233112, 2623098, 4825698, 4825698, 4825698, 2480708, 4825698, 4825698, 4825698, 2480708, 5183352, 6240821, 3651498, 3651497, 2739608, 2194665]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 166216955, 166216955, 143384932, 80792708, 80792708, 80792708, 151721265, 80792708, 80792708, 80792708, 151721265, 75422095, 57006319, 107442754, 107442788, 140749574, 172901234],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2302418, 2302418, 2701791, 4946009, 4946009, 4946009, 2543970, 4946009, 4946009, 4946009, 2543970, 5313982, 7097761, 3675040, 3675039, 2759700, 2202225]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 193934097, 170456466, 166119006, 88771296, 88771296, 88771296, 166119006, 88771296, 88771296, 88771296, 166119006, 87998948, 59502134, 109909862, 111952209, 141050683, 173107233],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 1948027, 2231772, 2304050, 4487362, 4487362, 4487362, 2304050, 4487362, 4487362, 4487362, 2304050, 4526397, 6791531, 3589204, 3518146, 2753084, 2199736]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340340, 101340340, 171317696, 146945235, 147785022, 83272016, 83272016, 83272016, 156377174, 83272016, 83272016, 83272016, 156377174, 77736593, 138333224, 108272615, 108272650, 150561292, 177015170],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906852, 3906852, 2221363, 2623556, 2609562, 4798458, 4798458, 4798458, 2466385, 4798458, 4798458, 4798458, 2466385, 5153776, 2812797, 3646168, 3646166, 2563299, 2152505]⟩,
⟨0,169257342718,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 250671239, 202924353, 250671239, 170456466, 170456466, 146945235, 202924353, 228443252, 228443252, 228443252, 202924353, 228443252, 228443252, 170456466, 250671239, 213257718, 158857840, 156863609, 156863644, 153037493, 181307822],[1839373, 1839373, 1839373, 1839373, 1445925, 1839373, 1445925, 2231772, 2231772, 2623556, 1839373, 1629090, 1629090, 1629090, 1839373, 1629090, 1629090, 2231772, 1445925, 1754223, 2425048, 2458279, 2458279, 2522037, 2100625]⟩,
⟨46734,97109941345,11605313235,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 165245132, 165245132, 142546601, 80320336, 80320336, 80320336, 150834194, 80320336, 80320336, 80320336, 150834194, 74981123, 119374223, 106919544, 107284678, 148273975, 175955844],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2318612, 2318612, 2720212, 4974934, 4974934, 4974934, 2558752, 4974934, 4974934, 4974934, 2558752, 5344506, 3288380, 3693244, 3680540, 2601414, 2165308]⟩,
⟨44896,96842879989,10502837693,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 115173298, 103936881, 141281477, 79607480, 79607480, 79607480, 146945235, 79607480, 79607480, 79607480, 146945235, 74315653, 103936881, 106396878, 107046074, 146411531, 172866989],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 3406077, 3797018, 2748012, 5024277, 5024277, 5024277, 2623556, 5024277, 5024277, 5024277, 2623556, 5395223, 3797018, 3711429, 3688842, 2635284, 2202639]⟩,
⟨73618,112384639542,28642280836,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 120648180, 120648180, 146945235, 170456466, 192134994, 102673817, 102673817, 102673817, 170456466, 102673817, 102673817, 102673817, 115173298, 102673817, 68820795, 114417263, 119892203, 142174936, 173876374],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3252687, 3252687, 2623556, 2231772, 1969771, 3850446, 3850446, 3850446, 2231772, 3850446, 3850446, 3850446, 3406077, 3850446, 5844522, 3432381, 3273867, 2728379, 2190440]⟩]
private theorem success : checkAll pk1_30_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_16_0 lg mn ≤ 106422943395142297 := by decide +kernel
theorem cert : Cert pk1_30_18_16_0 ![5000000000000,1490000000000,0,0] 106422943395142297 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_16_0 106422943395142297 ≤ 108874852767135475 := by decide +kernel
end pk1_30_18_16_0_v

namespace pk1_30_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![194749918049,58820776246,0,474735119],
![0,0,0,0],
![449118765029,0,6886099363,0],
![0,0,0,0],
![700502508088,0,0,0],
![0,89725556899,0,748569877],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9904447882,0,274954625],
![0,0,0,0],
![0,160777925443,77586269845,422538728],
![6797304475436,268194514810,0,1127475109],
![0,0,0,0],
![40299213726966,713357859818,44564638244,0],
![38408058643611,239729158437,15619255258,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572882,94188042413,25306014861,487250842]
  | some i => match i.val with
    | 1 => ![379917954010,88391906119,15528938631,451680044]
    | 3 => ![375235374034,88391989796,15528938631,457173548]
    | 4 => ![375235374034,88391989796,15528938631,457173548]
    | 5 => ![730001695202,92227524732,15528938631,660524520]
    | 7 => ![1100221004867,86869186125,15968189490,610933733]
    | 9 => ![739738195821,87091317400,17991541745,651675372]
    | 10 => ![1121696604812,86946306928,16114698016,605836603]
    | 12 => ![759521631052,114810682927,15528938631,654029045]
    | 13 => ![825490854821,90109231630,22918746511,581298395]
    | 15 => ![2583383784821,90514563523,19980305198,534754803]
    | 16 => ![3062103630086,170913800587,45510164151,227010939]
    | 17 => ![2034325885856,86869186125,15968189490,610933733]
    | 18 => ![1963428280562,86869186125,15968189490,610933733]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,88391105669,15527930198,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 50988067, 50988067, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 130184903, 69396316, 69396316, 69396316, 130184903, 64783266, 46630904, 103628210, 103628226, 145831568, 177983010],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7957963, 7957963, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2991849, 5792249, 5792249, 5792249, 2991849, 6220483, 8719835, 3810075, 3810074, 2648028, 2140808]⟩,
⟨50956,88391105669,15527930198,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 103628210, 103628226, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,88391105669,15527930198,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 103628210, 103628226, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,92226744389,15527922942,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 63705676, 63705676, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 130319900, 69396316, 69396316, 69396316, 129133695, 64783266, 51186222, 103628210, 103628226, 146381146, 177983010],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6331182, 6331182, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2988883, 5792249, 5792249, 5792249, 3014949, 6220483, 7926721, 3810075, 3810074, 2635951, 2140808]⟩,
⟨50434,86867921404,15967179080,0,0,0,0,[101708161, 101708161, 101708161, 101708161, 101708161, 101708161, 89209900, 89209900, 145568666, 145568666, 125572933, 70756226, 70756226, 70756226, 132873685, 70756226, 70756226, 70756226, 132873685, 66052778, 60321575, 104083392, 104083408, 147483284, 178471067],[3891293, 3891293, 3891293, 3891293, 3891293, 3891293, 4465195, 4465195, 2653805, 2653805, 3114710, 5678753, 5678753, 5678753, 2932766, 5678753, 5678753, 5678753, 2932766, 6095930, 6696997, 3791920, 3791920, 2614590, 2134910]⟩,
⟨53259,87090323644,17990517612,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 64376412, 64376412, 158456262, 158456262, 136690255, 76723209, 76723209, 76723209, 143573248, 76723209, 76723209, 76723209, 143573248, 71900617, 51426473, 104518656, 106180146, 146410131, 178388362],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 6262278, 6262278, 2431740, 2431740, 2848900, 5223921, 5223921, 5223921, 2697652, 5223921, 5223921, 5223921, 2697652, 5587596, 7888842, 3776777, 3718969, 2635314, 2135909]⟩,
⟨49792,86945496429,16113684315,0,0,0,0,[102475707, 102475707, 102475707, 102475707, 102475707, 102475707, 90689334, 90689334, 146501841, 146501841, 126377924, 71209813, 71209813, 71209813, 133725478, 71209813, 71209813, 71209813, 133725478, 66476212, 60851493, 104235215, 104235230, 147547217, 178633854],[3858826, 3858826, 3858826, 3858826, 3858826, 3858826, 4390424, 4390424, 2633299, 2633299, 3092157, 5642622, 5642622, 5642622, 2914048, 5642622, 5642622, 5642622, 2914048, 6057471, 6635864, 3786638, 3786638, 2613525, 2132942]⟩,
⟨56174,114809902584,15527886519,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 65739290, 65739290, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 130319900, 69396316, 69396316, 69396316, 129133695, 64783266, 51914642, 103628210, 103628226, 146469026, 177983010],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 6124403, 6124403, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2988883, 5792249, 5792249, 5792249, 3014949, 6220483, 7811875, 3810075, 3810074, 2634020, 2140808]⟩,
⟨60565,90108451287,22917683040,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 70283876, 70283876, 189839731, 189839731, 149480712, 79880062, 79880062, 79880062, 149480712, 79880062, 79880062, 79880062, 149480712, 79880062, 53542466, 107027194, 111286058, 146665416, 178563011],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5716379, 5716379, 1997511, 1997511, 2581306, 5005409, 5005409, 5005409, 2581306, 5005409, 5005409, 5005409, 2581306, 5005409, 7569056, 3689499, 3541323, 2629705, 2133798]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116164479, 116164479, 171123545, 170456466, 147617526, 83177638, 83177638, 83177638, 156199940, 83177638, 83177638, 83177638, 156199940, 77648488, 96919378, 108241025, 108241041, 151898641, 182143241],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3378307, 3378307, 2223710, 2231772, 2612353, 4804075, 4804075, 4804075, 2469338, 4804075, 4804075, 4804075, 2469338, 5159875, 4093859, 3647267, 3647266, 2541014, 2090529]⟩,
⟨0,170913013707,0,0,0,0,0,[250671239, 250671239, 289522750, 289522750, 289522750, 289522750, 224363014, 202924353, 146945235, 146945235, 170456466, 162217449, 162217449, 162217449, 250671239, 162217449, 162217449, 162217449, 202924353, 151434208, 108732043, 133722181, 134696853, 153323785, 183118230],[1445925, 1445925, 1246722, 1246722, 1246722, 1246722, 1662712, 1839373, 2623556, 2623556, 2231772, 2369065, 2369065, 2369065, 1445925, 2369065, 2369065, 2369065, 1839373, 2548753, 3630183, 2914121, 2892703, 2517266, 2078745]⟩,
⟨46734,86867921404,13813039738,0,0,0,0,[101708161, 101708161, 101708161, 101708161, 101708161, 101708161, 92838224, 92838224, 145568666, 145568666, 125572933, 70756226, 70756226, 70756226, 132873685, 70756226, 70756226, 70756226, 132873685, 66052778, 83371096, 104083392, 104083408, 150264103, 178471067],[3891293, 3891293, 3891293, 3891293, 3891293, 3891293, 4281818, 4281818, 2653805, 2653805, 3114710, 5678753, 5678753, 5678753, 2932766, 5678753, 5678753, 5678753, 2932766, 6095930, 4792561, 3791920, 3791920, 2568251, 2134910]⟩,
⟨44896,86867921404,12642562010,0,0,0,0,[101708161, 101708161, 101708161, 101708161, 101708161, 101708161, 92838224, 92838224, 145568666, 129133695, 125572933, 70756226, 70756226, 70756226, 115173298, 70756226, 70756226, 70756226, 129133695, 66052778, 81621659, 104083392, 104083408, 150053042, 178471067],[3891293, 3891293, 3891293, 3891293, 3891293, 3891293, 4281818, 4281818, 2653805, 3014949, 3114710, 5678753, 5678753, 5678753, 3406077, 5678753, 5678753, 5678753, 3014949, 6095930, 4896676, 3791920, 3791920, 2571768, 2134910]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80585587, 80585587, 146945235, 129133695, 159782423, 85385129, 85385129, 85385129, 159782423, 85385129, 85385129, 85385129, 115173298, 85385129, 57232434, 108812017, 113759911, 147110594, 178867572],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4958336, 4958336, 2623556, 3014949, 2409641, 4672700, 4672700, 4672700, 2409641, 4672700, 4672700, 4672700, 3406077, 4672700, 7068653, 3627401, 3455252, 2620801, 2130117]⟩]
private theorem success : checkAll pk1_30_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_2_0 lg mn ≤ 98946998078482382 := by decide +kernel
theorem cert : Cert pk1_30_18_2_0 ![5000000000000,1490000000000,0,0] 98946998078482382 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_2_0 98946998078482382 ≤ 101292852281338936 := by decide +kernel
end pk1_30_18_2_0_v

namespace pk1_30_22_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![95276034444,12476143571,0,118066216],
![0,0,0,0],
![614795340420,6133359774,8659812817,0],
![398062799109,7948550649,0,0],
![0,3628772229,0,0],
![0,110071325925,0,937361293],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8763970945,365664708,220793489],
![0,0,0,0],
![21413560372,172843972364,78632458163,720223786],
![6894626443233,257084782848,0,943622374],
![38171647123566,0,0,0],
![0,733666782266,54830986001,0],
![37615316822010,232987588270,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001846,112369183280,28646736590,396754786]
  | some i => match i.val with
    | 1 => ![379918035610,102381872628,12397506921,451680044]
    | 3 => ![375235368612,102623753101,12343371713,457173694]
    | 4 => ![375235368612,102623753101,12343371713,457173694]
    | 5 => ![1059475219846,96882546329,16262973615,624365124]
    | 7 => ![1229270945606,97554218239,16962410796,573715547]
    | 9 => ![1068396928406,96833966194,16399923520,621069013]
    | 10 => ![1390513511819,97964581339,17282714205,562571678]
    | 12 => ![1083368437106,109493638151,16629736879,596742863]
    | 13 => ![1184513961296,99161316340,20981328117,531950298]
    | 15 => ![4379530728489,98153980982,17430553526,557428228]
    | 16 => ![5153072825846,165266203381,64113885320,350388918]
    | 17 => ![3611150979086,97043096971,16477160811,607304253]
    | 18 => ![3164552923616,96763950673,16246908295,625645043]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,102381086754,12396498858,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 63381574, 63381574, 134122989, 134122989, 115699492, 65192855, 65192855, 65192855, 122426207, 65192855, 65192855, 65192855, 124552164, 61916060, 44229434, 103684098, 103684343, 139497828, 172044872],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6364477, 6364477, 2905313, 2905313, 3391334, 6178406, 6178406, 6178406, 3202872, 6178406, 6178406, 6178406, 3143309, 6515028, 9202093, 3807711, 3807700, 2787206, 2212575]⟩,
⟨50956,102622940876,12342363718,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 62990125, 62990125, 133778179, 133778179, 115402046, 65025254, 65025254, 65025254, 122111467, 65025254, 65025254, 65025254, 124237425, 61759600, 44113891, 103628210, 103628244, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6404690, 6404690, 2912890, 2912890, 3399668, 6195624, 6195624, 6195624, 3211690, 6195624, 6195624, 6195624, 3152127, 6531101, 9225959, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,102622940876,12342363718,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 62990125, 62990125, 133778179, 133778179, 115402046, 65025254, 65025254, 65025254, 122111467, 65025254, 65025254, 65025254, 124237425, 61759600, 44113891, 103628210, 103628244, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6404690, 6404690, 2912890, 2912890, 3399668, 6195624, 6195624, 6195624, 3211690, 6195624, 6195624, 6195624, 3152127, 6531101, 9225959, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552099, 94552099, 158743793, 158743793, 136938318, 77160243, 77160243, 77160243, 144899848, 77160243, 77160243, 77160243, 146945235, 73087928, 54015268, 107100037, 107690008, 140678444, 172852572],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195198, 4195198, 2426948, 2426948, 2843449, 5193670, 5193670, 5193670, 2668502, 5193670, 5193670, 5193670, 2623556, 5493019, 7501525, 3686964, 3666438, 2761263, 2202813]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618595, 98618595, 163198808, 163198808, 140781380, 79325684, 79325684, 79325684, 148966344, 79325684, 79325684, 79325684, 151092302, 75109423, 58205067, 108414779, 108414813, 141183924, 173198388],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021982, 4021982, 2352711, 2352711, 2759001, 5043782, 5043782, 5043782, 2589877, 5043782, 5043782, 5043782, 2554451, 5335625, 6943444, 3641221, 3641220, 2750156, 2198634]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 95348321, 95348321, 159616087, 159616087, 137690791, 77584237, 77584237, 77584237, 145696070, 77584237, 77584237, 77584237, 147822027, 73483738, 54235419, 107004407, 107831925, 140705004, 172870742],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4160315, 4160315, 2412413, 2412413, 2826914, 5164322, 5164322, 5164322, 2651005, 5164322, 5164322, 5164322, 2608945, 5461490, 7470081, 3690292, 3661500, 2760680, 2202594]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480824, 100480824, 165238957, 146945235, 142541289, 80317335, 80317335, 80317335, 146945235, 80317335, 80317335, 80317335, 146945235, 76035156, 62183813, 108746699, 108746734, 141663941, 173526784],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2318715, 2623556, 2720329, 4975142, 4975142, 4975142, 2623556, 4975142, 4975142, 4975142, 2623556, 5271547, 6487522, 3629673, 3629672, 2739608, 2194665]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684445, 96684445, 161079867, 161079867, 138953502, 78295734, 78295734, 78295734, 147032194, 78295734, 78295734, 78295734, 149158152, 74147939, 54604849, 108070039, 108070073, 140749574, 172901234],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103797, 4103797, 2388021, 2388021, 2799167, 5115074, 5115074, 5115074, 2622107, 5115074, 5115074, 5115074, 2586681, 5408583, 7417314, 3653216, 3653215, 2759700, 2202225]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 106987947, 106987947, 170456466, 188797009, 162863345, 84400234, 84400234, 84400234, 172332144, 84400234, 84400234, 84400234, 174458101, 84400234, 57100664, 109658733, 112579494, 141050683, 173107233],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3690864, 3690864, 2231772, 2010113, 2358301, 4731314, 4731314, 4731314, 2209103, 4731314, 4731314, 4731314, 2183409, 4731314, 7085616, 3597941, 3496321, 2753084, 2199736]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340355, 101340355, 166180609, 166180609, 143353592, 80775042, 80775042, 80775042, 151688103, 80775042, 80775042, 80775042, 153814061, 76462437, 135939358, 108899901, 108899935, 150562209, 177687759],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906851, 3906851, 2303024, 2303024, 2702479, 4947061, 4947061, 4947061, 2544522, 4947061, 4947061, 4947061, 2509096, 5241971, 2865400, 3624343, 3624342, 2563284, 2144376]⟩,
⟨0,165265422290,0,0,0,0,0,[202924353, 170456466, 202924353, 250671239, 250671239, 202924353, 202924353, 202924353, 130551841, 130551841, 170456466, 225305481, 225305481, 225305481, 250671239, 225305481, 225305481, 202924353, 170456466, 202924353, 155026905, 157276410, 157276445, 152865034, 181189838],[1839373, 2231772, 1839373, 1445925, 1445925, 1839373, 1839373, 1839373, 2983786, 2983786, 2231772, 1654946, 1654946, 1654946, 1445925, 1654946, 1654946, 1839373, 2231772, 1839373, 2488886, 2451400, 2451400, 2524910, 2102051]⟩,
⟨46734,97042261383,11619902042,0,0,0,0,[104950001, 104950001, 102254757, 104950001, 104950001, 104950001, 94115530, 95797374, 160108044, 160108044, 138115172, 77823362, 77823362, 77823362, 146145123, 77823362, 77823362, 77823362, 148271081, 73706967, 116979188, 107414373, 107911963, 148274752, 176628434],[3761769, 3761769, 3868172, 3761769, 3761769, 3761769, 4217263, 4141320, 2404215, 2404215, 2817589, 5147770, 5147770, 5147770, 2641138, 5147770, 5147770, 5147770, 2601463, 5443709, 3355481, 3676028, 3658716, 2601401, 2157179]⟩,
⟨44896,96763135862,10519943573,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458697, 94458697, 129133695, 129133695, 115173298, 77003011, 77110506, 77110506, 144806446, 77003011, 77110506, 77110506, 129133695, 73041497, 105959152, 106868096, 107673360, 146945235, 176372597],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 3014949, 3014949, 3406077, 5204554, 5197113, 5197113, 2670554, 5204554, 5197113, 5197113, 3014949, 5496718, 3726658, 3695034, 3667017, 2623556, 2160271]⟩,
⟨73618,112368402937,28645595258,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 138558595, 138558595, 170456466, 202924353, 170456466, 98302755, 98302755, 98302755, 202924353, 98302755, 98302755, 98302755, 146945235, 98302755, 66419325, 114417263, 120522923, 142174936, 173876374],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 2807845, 2807845, 2231772, 1839373, 2231772, 4035342, 4035342, 4035342, 1839373, 4035342, 4035342, 4035342, 2623556, 4035342, 6062638, 3432381, 3256196, 2728379, 2190440]⟩]
private theorem success : checkAll pk1_30_22_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_22_16_0 lg mn ≤ 105834435427498003 := by decide +kernel
theorem cert : Cert pk1_30_22_16_0 ![5000000000000,1490000000000,0,0] 105834435427498003 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_22_16_0 105834435427498003 ≤ 108286344799491181 := by decide +kernel
end pk1_30_22_16_0_v

namespace pk1_30_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,381429494,442836567],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![58674869469,20268275090,0,182706185],
![0,0,0,0],
![526096349648,0,9976535679,0],
![0,0,0,0],
![0,5244801204,0,0],
![0,77682728706,0,919337960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8607480542,0,0],
![0,0,0,300865561],
![233569003416,457811509779,21783096099,854605984],
![6386292467792,0,50367875548,876383339],
![40905757438182,0,0,0],
![0,709493854956,55137172087,0],
![38408058643611,240650764982,11902310933,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2187923837882,125005808591,32264311981,339402529]
  | some i => match i.val with
    | 1 => ![379918035610,110009390597,10690255982,451680125]
    | 3 => ![375235368612,110248088591,10636781349,457173596]
    | 4 => ![375235368612,110248088591,10636781349,457173596]
    | 5 => ![1387025992451,106106965226,17541745973,587029562]
    | 7 => ![1516963990882,106904294380,18434749417,524878737]
    | 9 => ![1393648447379,106070700786,17625500223,583803567]
    | 10 => ![1638928910693,107416151645,18818888305,514115583]
    | 12 => ![1399906775633,106133742489,17704647603,580754167]
    | 13 => ![1537567823882,108251286586,19445649448,516622197]
    | 15 => ![5136762427973,104904300893,15703720354,634622397]
    | 16 => ![7405372325882,199853228625,65331994853,290641522]
    | 17 => ![5145658679123,106355615640,17983133263,538202492]
    | 18 => ![4414931941563,106191856835,17777591503,546897142]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110008400162,10689247925,127574842,3058623,88188923,4516796,[70520209, 70520209, 70520209, 70520209, 70520209, 70520209, 64370179, 64370179, 117662587, 117662587, 100624369, 65164701, 65164701, 65164701, 100624369, 65164701, 65164701, 65164701, 100624369, 60832943, 41806058, 96444724, 96579402, 145831568, 177992547],[5697554, 5697554, 5697554, 5697554, 5697554, 5697554, 6262919, 6262919, 3336334, 3336334, 3937138, 6181298, 6181298, 6181298, 3937138, 6181298, 6181298, 6181298, 3937138, 6638004, 9747562, 4113937, 4108240, 2648028, 2140693]⟩,
⟨50956,110247304409,10635773068,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64059278, 64059278, 117285390, 117285390, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 96388836, 96523988, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6294857, 6294857, 3346902, 3346902, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4116301, 4110584, 2648334, 2140808]⟩,
⟨50956,110247304409,10635773068,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64059278, 64059278, 117285390, 117285390, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 96388836, 96523988, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6294857, 6294857, 3346902, 3346902, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4116301, 4110584, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99593610, 99593610, 146945235, 158836571, 135836125, 85195848, 85195848, 85195848, 135836125, 85195848, 85195848, 85195848, 129133695, 79532540, 54418550, 102545338, 103284128, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3980739, 3980739, 2623556, 2425402, 2867669, 4683965, 4683965, 4683965, 2867669, 4683965, 4683965, 4683965, 3014949, 5029464, 7443924, 3855880, 3824629, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 169303611, 169303611, 144787478, 87960564, 87960564, 87960564, 144787478, 87960564, 87960564, 87960564, 144787478, 82113475, 57624834, 104096205, 104209520, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 2250983, 2250983, 2670971, 4528337, 4528337, 4528337, 2670971, 4528337, 4528337, 4528337, 2670971, 4867406, 7018139, 3791475, 3787532, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100049825, 100049825, 159370035, 159370035, 136292341, 85455148, 85455148, 85455148, 136292341, 85455148, 85455148, 85455148, 115173298, 79774603, 54581962, 102624380, 103370920, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3961441, 3961441, 2416513, 2416513, 2857644, 4668533, 4668533, 4668533, 2857644, 4668533, 4668533, 4668533, 3406077, 5012709, 7420583, 3852537, 3820958, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 179128402, 170456466, 153189583, 89149849, 89149849, 89149849, 153189583, 89149849, 89149849, 89149849, 153189583, 83223703, 60634382, 104607576, 104607591, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 2126965, 2231772, 2519502, 4468230, 4468230, 4468230, 2519502, 4468230, 4468230, 4468230, 2519502, 4801333, 6660910, 3773683, 3773682, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100480951, 100480951, 159874161, 159874161, 136723466, 85700187, 85700187, 85700187, 136723466, 85700187, 85700187, 85700187, 136723466, 80003354, 54736387, 102699074, 103452938, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3943204, 3943204, 2408112, 2408112, 2848170, 4653950, 4653950, 4653950, 2848170, 4653950, 4653950, 4653950, 2848170, 4996875, 7398526, 3849377, 3817489, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109964355, 109964355, 170963342, 170963342, 146206870, 91090285, 91090285, 91090285, 146206870, 91090285, 91090285, 91090285, 146206870, 85035150, 58133245, 104342122, 105257085, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3587308, 3587308, 2225646, 2225646, 2639781, 4370160, 4370160, 4370160, 2639781, 4370160, 4370160, 4370160, 2639781, 4693528, 6952690, 3782919, 3751085, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 163568427, 163568427, 141100225, 79505365, 79505365, 79505365, 149303727, 79505365, 79505365, 79505365, 149303727, 74220326, 146945235, 101379422, 101379438, 158516127, 183189132],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2346552, 2346552, 2751995, 5031345, 5031345, 5031345, 2584255, 5031345, 5031345, 5031345, 2584255, 5402817, 2623556, 3905199, 3905198, 2430742, 2077888]⟩,
⟨0,199852434667,0,0,0,0,0,[202924353, 250671239, 201944524, 202924353, 202924353, 202924353, 170456466, 250671239, 146945235, 129133695, 170456466, 233153274, 233153274, 233153274, 202924353, 233153274, 233153274, 170456466, 250671239, 217654646, 202924353, 152807686, 152807702, 165269751, 191290877],[1839373, 1445925, 1851215, 1839373, 1839373, 1839373, 2231772, 1445925, 2623556, 3014949, 2231772, 1590278, 1590278, 1590278, 1839373, 1590278, 1590278, 2231772, 1445925, 1717991, 1839373, 2525866, 2525866, 2318202, 1979972]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 178086982, 178086982, 153624473, 86562372, 86562372, 86562372, 146945235, 86562372, 86562372, 86562372, 162556128, 80808226, 147164755, 103741508, 103741524, 158542611, 185721813],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2139551, 2139551, 2512255, 4602638, 4602638, 4602638, 2623556, 4602638, 4602638, 4602638, 2363421, 4945086, 2619898, 3805282, 3805282, 2430301, 2047279]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 176777797, 176777797, 152495121, 85926019, 85926019, 85926019, 103936881, 85926019, 85926019, 85926019, 103936881, 80214173, 129133695, 103528512, 103528512, 156367246, 185200367],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2155374, 2155374, 2531074, 4640510, 4640510, 4640510, 3797018, 4640510, 4640510, 4640510, 3797018, 4982282, 3014949, 3814292, 3814292, 2466551, 2053581]⟩,
⟨82362,125005027372,32263127199,0,0,0,0,[176246472, 176246472, 176246472, 176246472, 176246472, 176246472, 154767055, 154767055, 129133695, 129133695, 191009570, 123781023, 123781023, 123781023, 191009570, 123781023, 123781023, 123781023, 115173298, 122083309, 74181116, 112104415, 118540673, 149737470, 180664709],[2161795, 2161795, 2161795, 2161795, 2161795, 2161795, 2493216, 2493216, 3014949, 3014949, 1983372, 3164914, 3164914, 3164914, 1983372, 3164914, 3164914, 3164914, 3406077, 3212479, 5405940, 3512850, 3311733, 2577027, 2108398]⟩]
private theorem success : checkAll pk1_30_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_24_0_0 lg mn ≤ 116607915030114980 := by decide +kernel
theorem cert : Cert pk1_30_24_0_0 ![5000000000000,1490000000000,0,0] 116607915030114980 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_24_0_0 116607915030114980 ≤ 119153006315183986 := by decide +kernel
end pk1_30_24_0_0_v

namespace pk1_30_26_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,31481694794,0,206957936],
![0,0,0,0],
![586452916414,0,9106774771,0],
![0,0,0,0],
![22148970281,0,0,0],
![0,77256097254,0,818488852],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8630020949,0,0],
![0,0,0,299425096],
![233569003417,221959581366,72020565255,849112571],
![6386292467793,238395265779,0,1009885266],
![0,0,0,0],
![40905757438182,709962451497,52926060800,0],
![38408058643611,241926200308,14243828612,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001843,110919896237,28942583848,396754786]
  | some i => match i.val with
    | 1 => ![379917954008,104658281667,11887971903,451680080]
    | 3 => ![375235368612,104658282031,11887971903,457173542]
    | 4 => ![375235368612,104658282031,11887971903,457173542]
    | 5 => ![1059475219843,96882613813,16262973195,621171860]
    | 7 => ![1229270945604,97554212014,16962410893,573716325]
    | 9 => ![1068396928404,96834046463,16399923533,611692456]
    | 10 => ![1390513511817,97964581339,17282714218,562571435]
    | 12 => ![1083368437104,109493638151,16629736911,595785029]
    | 13 => ![1184513961294,99161309408,20981328071,531950160]
    | 15 => ![4407039337584,98153980982,17430553579,557427644]
    | 16 => ![5488558111911,180902278399,61701534383,288782275]
    | 17 => ![3579021542059,96932524446,16477160643,606346160]
    | 18 => ![3477663422395,96852320798,16246908308,622283949]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,104657486795,11886963470,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 133724432, 133724432, 100624369, 64999144, 64999144, 64999144, 100624369, 64999144, 64999144, 64999144, 100624369, 60678392, 41806058, 96388836, 96388852, 145831568, 177983010],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2914071, 2914071, 3937138, 6198306, 6198306, 6198306, 3937138, 6198306, 6198306, 6198306, 3937138, 6655833, 9747562, 4116301, 4116301, 2648028, 2140808]⟩,
⟨50956,104657486795,11886963470,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 133724432, 133724432, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 96388836, 96388852, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2914071, 2914071, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨50956,104657486795,11886963470,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 133724432, 133724432, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 96388836, 96388852, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2914071, 2914071, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 161590685, 146945235, 127944616, 78544041, 78544041, 78544041, 127944616, 78544041, 78544041, 78544041, 127944616, 73322905, 51591892, 100922516, 100922532, 147012184, 178800247],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2379509, 2623556, 3048263, 5097886, 5097886, 5097886, 3048263, 5097886, 5097886, 5097886, 3048263, 5474302, 7862761, 3924526, 3924525, 2622440, 2130931]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 166045700, 166045700, 139641764, 80709482, 80709482, 80709482, 139641764, 80709482, 80709482, 80709482, 139641764, 75344400, 55781691, 101647322, 101647338, 147517664, 179146063],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2305272, 2305272, 2784043, 4950962, 4950962, 4950962, 2784043, 4950962, 4950962, 4950962, 2784043, 5319360, 7255409, 3893867, 3893866, 2614017, 2126752]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 162462979, 162462979, 128559236, 78968035, 78968035, 78968035, 128559236, 78968035, 78968035, 78968035, 128559236, 73718715, 51812043, 101064434, 101064449, 147038744, 178818417],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2364973, 2364973, 3031043, 5068538, 5068538, 5068538, 3031043, 5068538, 5068538, 5068538, 3031043, 5442773, 7828051, 3918523, 3918522, 2621998, 2130712]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 168085849, 168085849, 144997110, 81701133, 81701133, 81701133, 150749689, 81701133, 81701133, 81701133, 150749689, 76270133, 59760437, 101979243, 101979258, 147997681, 179474459],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2271275, 2271275, 2666364, 4891946, 4891946, 4891946, 2560160, 4891946, 4891946, 4891946, 2560160, 5255282, 6761732, 3879826, 3879826, 2606018, 2122783]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 163926759, 163926759, 129590618, 79679532, 79679532, 79679532, 129590618, 79679532, 79679532, 79679532, 129133695, 74382916, 52181473, 101302582, 101302598, 147083314, 178848909],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2340581, 2340581, 3004908, 5019289, 5019289, 5019289, 3004908, 5019289, 5019289, 5019289, 3014949, 5389865, 7769806, 3908449, 3908448, 2621255, 2130343]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 191643901, 191643901, 136558472, 88494767, 88494767, 88494767, 136558472, 88494767, 88494767, 88494767, 136558472, 86959769, 54677288, 102670488, 105812019, 147384423, 179054908],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 1975706, 1975706, 2851796, 4501338, 4501338, 4501338, 2851796, 4501338, 4501338, 4501338, 2851796, 4578988, 7406968, 3850586, 3731777, 2616238, 2127853]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340340, 101340340, 169027500, 169027500, 145809413, 82158840, 82158840, 82158840, 154286705, 82158840, 82158840, 82158840, 154286705, 76697414, 134194767, 102132444, 102132459, 156977842, 184141434],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906852, 3906852, 2255584, 2255584, 2648515, 4864707, 4864707, 4864707, 2501220, 4864707, 4864707, 4864707, 2501220, 5225707, 2903736, 3873346, 3873345, 2456376, 2066379]⟩,
⟨0,180901495104,0,0,0,0,0,[202924353, 250671239, 202924353, 202924353, 202924353, 202924353, 250671239, 202924353, 129133695, 146945235, 202924353, 219220700, 219220700, 219220700, 202924353, 219220700, 219220700, 170456466, 170456466, 202924353, 160881806, 148009108, 148009124, 160197510, 187820782],[1839373, 1445925, 1839373, 1839373, 1839373, 1839373, 1445925, 1839373, 3014949, 2623556, 1839373, 1705086, 1705086, 1705086, 1839373, 1705086, 1705086, 2231772, 2231772, 1839373, 2391321, 2605828, 2605828, 2402724, 2021911]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 162954936, 162954936, 140570992, 79207160, 79207160, 79207160, 148743725, 79207160, 79207160, 79207160, 148743725, 73941944, 113763004, 101144472, 101144488, 154512843, 183082109],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2356775, 2356775, 2763624, 5051986, 5051986, 5051986, 2593587, 5051986, 5051986, 5051986, 2593587, 5424991, 3455144, 3915137, 3915136, 2497452, 2079182]⟩,
⟨44896,96851508104,10500986880,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 161488359, 129133695, 139305868, 78494303, 78494303, 78494303, 115173298, 78494303, 78494303, 78494303, 129133695, 73276474, 111261940, 100905869, 100905884, 154211101, 182826273],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2381214, 3014949, 2791424, 5101329, 5101329, 5101329, 3406077, 5101329, 5101329, 5101329, 3014949, 5478000, 3542162, 3925230, 3925229, 2502480, 2082274]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 120648180, 120648180, 146945235, 129133695, 162574461, 105354056, 105354056, 105354056, 162574461, 105354056, 105354056, 105354056, 115173298, 105354056, 63995949, 107177889, 114062025, 148508676, 179824049],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3252687, 3252687, 2623556, 3014949, 2363115, 3747711, 3747711, 3747711, 2363115, 3747711, 3747711, 3747711, 3406077, 3747711, 6301363, 3684256, 3444741, 2597503, 2118558]⟩]
private theorem success : checkAll pk1_30_26_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_0_0 lg mn ≤ 106979475173056101 := by decide +kernel
theorem cert : Cert pk1_30_26_0_0 ![5000000000000,1490000000000,0,0] 106979475173056101 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_0_0 106979475173056101 ≤ 109431384545049279 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![194749918049,58272989397,0,474735119],
![0,0,0,0],
![270744409467,0,3678621272,0],
![0,0,0,0],
![0,0,0,0],
![0,35254465346,244445831,1021266017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6505613219,0,315259316],
![0,0,0,0],
![568272028864,281246173300,4920925439,1821157370],
![5790673600102,210579925510,62549872907,0],
![41616449437086,0,0,0],
![0,947892538390,57499967565,0],
![38408058643611,0,15885042936,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572882,94188042413,25306015270,487251664]
  | some i => match i.val with
    | 1 => ![379917954010,88939893533,15406325380,451680126]
    | 3 => ![375235368612,88939893533,15406325380,457173548]
    | 4 => ![375235368612,88939893533,15406325380,457173548]
    | 5 => ![730001695202,92788554522,15406325380,695391034]
    | 7 => ![1083579889382,86975258612,16108504295,604999034]
    | 9 => ![739738195821,87849851773,17825802487,651675372]
    | 10 => ![1112690857712,86975258612,16108504295,604999034]
    | 12 => ![759521630107,115402925787,15406325380,695391034]
    | 13 => ![825490861578,90639655738,22805219700,581298395]
    | 15 => ![2583261525821,90514563523,19984452891,534754803]
    | 16 => ![2594962258352,189627109781,51134388880,227010939]
    | 17 => ![2033330521346,86975258612,16108504295,604999034]
    | 18 => ![1962407265578,86975258612,16108504295,604999034]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,88938892518,15405316958,127574842,3058623,88188923,4516796,[70298481, 70298481, 70298481, 70298481, 70298481, 70298481, 50988067, 50988067, 121560117, 121560117, 69639514, 59843266, 59843266, 59843266, 69639514, 59843266, 59843266, 59843266, 69639514, 55865245, 38966569, 87962293, 89948312, 145831568, 177983010],[5715216, 5715216, 5715216, 5715216, 5715216, 5715216, 7957963, 7957963, 3227137, 3227137, 5770160, 6752177, 6752177, 6752177, 5770160, 6752177, 6752177, 6752177, 5770160, 7244653, 10470719, 4528250, 4427876, 2648028, 2140808]⟩,
⟨50956,88938892518,15405316958,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 121560117, 121560117, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 89948312, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 3227137, 3227137, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4427876, 2648334, 2140808]⟩,
⟨50956,88938892518,15405316958,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 121560117, 121560117, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 89948312, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 3227137, 3227137, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4427876, 2648334, 2140808]⟩,
⟨51339,92787774179,15405309702,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 63705676, 63705676, 121560117, 121560117, 82357123, 59843266, 59843266, 59843266, 82357123, 59843266, 59843266, 59843266, 82357123, 55865245, 43521887, 89948296, 89948312, 146381146, 177983010],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6331182, 6331182, 3227137, 3227137, 4852906, 6752177, 6752177, 6752177, 4852906, 6752177, 6752177, 6752177, 4852906, 7244653, 9355527, 4427876, 4427876, 2635951, 2140808]⟩,
⟨50434,86974466854,15943790658,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 88063496, 88063496, 126032595, 126032595, 106714944, 62017195, 62017195, 62017195, 106714944, 62017195, 62017195, 62017195, 106714944, 57894665, 52246610, 90675943, 90675958, 147433744, 178763209],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4523135, 4523135, 3101832, 3101832, 3700363, 6504638, 6504638, 6504638, 3700363, 6504638, 6504638, 6504638, 3700363, 6983403, 7759536, 4391101, 4391100, 2615416, 2131379]⟩,
⟨53259,87848858017,17824778339,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 64376412, 64376412, 136970801, 136970801, 83027859, 67333908, 67333908, 67333908, 83027859, 67333908, 67333908, 67333908, 83027859, 62857955, 43762138, 90281891, 92455542, 146410131, 178388362],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 6262278, 6262278, 2842735, 2842735, 4812988, 5979570, 5979570, 5979570, 4812988, 5979570, 5979570, 5979570, 4812988, 6418268, 9301634, 4411016, 4301159, 2635314, 2135909]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 90068941, 90068941, 126032595, 126032595, 108720388, 62017195, 62017195, 62017195, 108720388, 62017195, 62017195, 62017195, 108720388, 57894665, 52964940, 90675943, 90675958, 147520407, 178763209],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4421779, 4421779, 3101832, 3101832, 3630589, 6504638, 6504638, 6504638, 3630589, 6504638, 6504638, 6504638, 3630589, 6983403, 7651545, 4391101, 4391100, 2613972, 2131379]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 65739290, 65739290, 121560117, 121560117, 84390737, 59843266, 59843266, 59843266, 84390737, 59843266, 59843266, 59843266, 84390737, 55865245, 44250307, 89948296, 89948312, 146469026, 177983010],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 6124403, 6124403, 3227137, 3227137, 4731879, 6752177, 6752177, 6752177, 4731879, 6752177, 6752177, 6752177, 4731879, 7244653, 9197781, 4427876, 4427876, 2634020, 2140808]⟩,
⟨60565,90638875395,22804156228,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 70283876, 70283876, 166793949, 166793949, 88935324, 76780371, 76780371, 76780371, 88935324, 76780371, 76780371, 76780371, 88935324, 76780371, 45878132, 91305389, 97615560, 146665416, 178563011],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5716379, 5716379, 2292803, 2292803, 4479072, 5219965, 5219965, 5219965, 4479072, 5219965, 5219965, 5219965, 4479072, 5219965, 8862505, 4359288, 4064411, 2629705, 2133798]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116188594, 116188594, 150720167, 150720167, 130016810, 74017036, 74017036, 74017036, 138997123, 74017036, 74017036, 74017036, 138997123, 69096829, 89252026, 94692470, 94692485, 151898277, 182142992],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3377631, 3377631, 2560652, 2560652, 2995543, 5419010, 5419010, 5419010, 2798209, 5419010, 5419010, 5419010, 2798209, 5819450, 4463066, 4188104, 4188103, 2541020, 2090532]⟩,
⟨0,189626327405,0,0,0,0,0,[325696692, 325696692, 250671239, 250671239, 250671239, 325696692, 192181871, 170456466, 146945235, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159125545, 89540751, 112424831, 126972212, 151933111, 182166822],[1061247, 1061247, 1445925, 1445925, 1445925, 1061247, 1969204, 2231772, 2623556, 2231772, 1839373, 2231772, 2231772, 2231772, 1839373, 2231772, 2231772, 2231772, 2231772, 2420587, 4448474, 3501702, 3075507, 2540440, 2090244]⟩,
⟨46734,86974466854,13790073252,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654008, 93654008, 126032595, 126032595, 108720388, 62017195, 62017195, 62017195, 116462538, 62017195, 62017195, 62017195, 116462538, 57894665, 75682200, 90675943, 90675958, 150261140, 178763209],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240588, 4240588, 3101832, 3101832, 3630589, 6504638, 6504638, 6504638, 3369956, 6504638, 6504638, 6504638, 3369956, 6983403, 5295978, 4391101, 4391100, 2568301, 2131379]⟩,
⟨44896,86974466854,12619706989,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654008, 93654008, 126032595, 126032595, 108720388, 62017195, 62017195, 62017195, 116462538, 62017195, 62017195, 62017195, 116462538, 57894665, 73932132, 90675943, 90675958, 150050002, 178763209],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240588, 4240588, 3101832, 3101832, 3630589, 6504638, 6504638, 6504638, 3369956, 6504638, 6504638, 6504638, 3369956, 6983403, 5425773, 4391101, 4391100, 2571819, 2131379]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80585587, 80585587, 146945235, 129133695, 99237034, 85674128, 85674128, 85674128, 99237034, 85674128, 85674128, 85674128, 99237034, 84477066, 49568099, 93090212, 100207058, 147110594, 178867572],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4958336, 4958336, 2623556, 3014949, 3995822, 4655501, 4655501, 4655501, 3995822, 4655501, 4655501, 4655501, 3995822, 4726742, 8190653, 4269083, 3954790, 2620801, 2130117]⟩]
private theorem success : checkAll pk1_30_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_10_0 lg mn ≤ 96084035572702394 := by decide +kernel
theorem cert : Cert pk1_30_26_10_0 ![5000000000000,1490000000000,0,0] 96084035572702394 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_10_0 96084035572702394 ≤ 98429889775558948 := by decide +kernel
end pk1_30_26_10_0_v

namespace pk1_30_26_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,31481694794,0,206957936],
![0,0,0,0],
![608601886694,0,9106774771,0],
![0,0,0,0],
![0,0,0,0],
![0,77256097254,0,818488852],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8630020949,0,299425096],
![233569003416,460354847144,72020565255,1858997836],
![6386292467792,0,0,0],
![0,0,0,0],
![38778190834782,734895000429,61816981911,0],
![37615316822010,232987588270,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001847,112342668845,28652148932,396754786]
  | some i => match i.val with
    | 1 => ![379917954011,104658281667,11887971607,451680080]
    | 3 => ![375235368612,104658281667,11887971607,457173542]
    | 4 => ![375235368612,104658281667,11887971607,457173542]
    | 5 => ![1059475219847,96882546330,16262973272,621171860]
    | 7 => ![1229270945607,97554212014,16962410638,573716326]
    | 9 => ![1068396928407,96833966195,16399923533,611692456]
    | 10 => ![1390513511819,97964581339,17282714218,562571435]
    | 12 => ![1083368437107,109493638151,16629736962,595785029]
    | 13 => ![1184513961297,99161309408,20981328227,531950161]
    | 15 => ![4380034020883,98153980982,17430553272,557427644]
    | 16 => ![5487059863847,178866537608,61018307333,350388918]
    | 17 => ![3611576685751,96932524446,16477160812,606346160]
    | 18 => ![3180808081363,96852618505,16246908308,622283949]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,104657486795,11886963470,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 133724432, 133724432, 100624369, 64999144, 64999144, 64999144, 100624369, 64999144, 64999144, 64999144, 100624369, 60678392, 41806058, 96388836, 96388870, 139497828, 172035335],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2914071, 2914071, 3937138, 6198306, 6198306, 6198306, 3937138, 6198306, 6198306, 6198306, 3937138, 6655833, 9747562, 4116301, 4116300, 2787206, 2212690]⟩,
⟨50956,104657486795,11886963470,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 133724432, 133724432, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 96388836, 96388870, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2914071, 2914071, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,104657486795,11886963470,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 133724432, 133724432, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 96388836, 96388870, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2914071, 2914071, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 161590685, 161590685, 127944616, 78544041, 78544041, 78544041, 127944616, 78544041, 78544041, 78544041, 127944616, 73322905, 51591892, 100922516, 100922551, 140678444, 172852572],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2379509, 2379509, 3048263, 5097886, 5097886, 5097886, 3048263, 5097886, 5097886, 5097886, 3048263, 5474302, 7862761, 3924526, 3924524, 2761263, 2202813]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 166045700, 166045700, 139641764, 80709482, 80709482, 80709482, 129133695, 80709482, 80709482, 80709482, 139641764, 75344400, 55781691, 101647322, 101647356, 141183924, 173198388],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2305272, 2305272, 2784043, 4950962, 4950962, 4950962, 3014949, 4950962, 4950962, 4950962, 2784043, 5319360, 7255409, 3893867, 3893865, 2750156, 2198634]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 162462979, 162462979, 128559236, 78968035, 78968035, 78968035, 128559236, 78968035, 78968035, 78968035, 128559236, 73718715, 51812043, 101064434, 101064468, 140705004, 172870742],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2364973, 2364973, 3031043, 5068538, 5068538, 5068538, 3031043, 5068538, 5068538, 5068538, 3031043, 5442773, 7828051, 3918523, 3918521, 2760680, 2202594]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 168085849, 168085849, 144997110, 81701133, 81701133, 81701133, 150749689, 81701133, 81701133, 81701133, 150749689, 76270133, 59760437, 101979243, 101979277, 141663941, 173526784],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2271275, 2271275, 2666364, 4891946, 4891946, 4891946, 2560160, 4891946, 4891946, 4891946, 2560160, 5255282, 6761732, 3879826, 3879825, 2739608, 2194665]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 163926759, 163926759, 129590618, 79679532, 79679532, 79679532, 129590618, 79679532, 79679532, 79679532, 129590618, 74382916, 52181473, 101302582, 101302617, 140749574, 172901234],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2340581, 2340581, 3004908, 5019289, 5019289, 5019289, 3004908, 5019289, 5019289, 5019289, 3004908, 5389865, 7769806, 3908449, 3908448, 2759700, 2202225]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 170456466, 191643901, 136558472, 88494767, 88494767, 88494767, 136558472, 88494767, 88494767, 88494767, 136558472, 86959769, 54677288, 102670488, 105812038, 141050683, 173107233],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2231772, 1975706, 2851796, 4501338, 4501338, 4501338, 2851796, 4501338, 4501338, 4501338, 2851796, 4578988, 7406968, 3850586, 3731777, 2753084, 2199736]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340340, 101340340, 169027500, 169027500, 145809413, 82158840, 82158840, 82158840, 154286705, 82158840, 82158840, 82158840, 154286705, 76697414, 133528401, 102132444, 102132478, 150563707, 178193759],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906852, 3906852, 2255584, 2255584, 2648515, 4864707, 4864707, 4864707, 2501220, 4864707, 4864707, 4864707, 2501220, 5225707, 2918379, 3873346, 3873344, 2563259, 2138261]⟩,
⟨0,178865738308,0,0,0,0,0,[170456466, 170456466, 250671239, 170456466, 202924353, 202924353, 202924353, 250671239, 146945235, 146945235, 250671239, 217105447, 217105447, 217105447, 170456466, 217105447, 217105447, 170456466, 202924353, 170456466, 160844832, 147301101, 147301135, 153859309, 181870056],[2231772, 2231772, 1445925, 2231772, 1839373, 1839373, 1839373, 1445925, 2623556, 2623556, 1445925, 1722517, 1722517, 1722517, 2231772, 1722517, 1722517, 2231772, 1839373, 2231772, 2391937, 2617626, 2617625, 2508342, 2093830]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 162954936, 162954936, 140570992, 79207160, 79207160, 79207160, 148743725, 79207160, 79207160, 79207160, 148743725, 73941944, 114566319, 101144472, 101144507, 148276019, 177134434],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2356775, 2356775, 2763624, 5051986, 5051986, 5051986, 2593587, 5051986, 5051986, 5051986, 2593587, 5424991, 3427195, 3915137, 3915136, 2601380, 2151064]⟩,
⟨44896,96851508104,10500986880,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 129133695, 129133695, 139305868, 78494303, 78494303, 78494303, 146945235, 78494303, 78494303, 78494303, 146945235, 73276474, 103936881, 100905869, 100905903, 146993626, 172863780],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 3014949, 3014949, 2791424, 5101329, 5101329, 5101329, 2623556, 5101329, 5101329, 5101329, 2623556, 5478000, 3797018, 3925230, 3925229, 2622750, 2202678]⟩,
⟨73618,112341888502,28651007721,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 120648180, 120648180, 146945235, 115173298, 162574461, 105354056, 105354056, 105354056, 162574461, 105354056, 105354056, 105354056, 146945235, 105354056, 63995949, 107177889, 113761075, 142174936, 173876374],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3252687, 3252687, 2623556, 3406077, 2363115, 3747711, 3747711, 3747711, 2363115, 3747711, 3747711, 3747711, 2623556, 3747711, 6301363, 3684256, 3455211, 2728379, 2190440]⟩]
private theorem success : checkAll pk1_30_26_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_16_0 lg mn ≤ 105053868367890654 := by decide +kernel
theorem cert : Cert pk1_30_26_16_0 ![5000000000000,1490000000000,0,0] 105053868367890654 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_16_0 105053868367890654 ≤ 107505777739883832 := by decide +kernel
end pk1_30_26_16_0_v

namespace pk1_30_26_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,34094564900,0,206957936],
![0,0,0,0],
![158825730032,0,6861516507,0],
![0,0,0,0],
![0,0,0,0],
![0,46105134463,0,990455233],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6774705416,0,325060490],
![0,0,0,0],
![568272028864,493141748840,66241259434,886552924],
![5790673600103,0,0,1125148276],
![39488882833686,0,0,0],
![0,732501506950,69256697218,0],
![37615316822010,232987588270,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001846,110919896237,28942583767,396754786]
  | some i => match i.val with
    | 1 => ![379918035610,101854764881,12515493673,451680289]
    | 3 => ![375235368837,102045397186,12472820407,457173731]
    | 4 => ![375235368837,102045397186,12472820407,457173731]
    | 5 => ![1059475219846,96882546331,16262973135,615301769]
    | 7 => ![1229270945606,97554212014,16962410888,573715837]
    | 9 => ![1068396928406,96833966196,16399923612,604392767]
    | 10 => ![1390513511819,97964581339,17282714297,562571435]
    | 12 => ![1083368437106,109493638151,16629736769,590828182]
    | 13 => ![1184513961296,99161309408,20981328051,531950637]
    | 15 => ![4407039337586,98153980982,17430553262,557427644]
    | 16 => ![5642530761716,183481752297,59847756833,350388918]
    | 17 => ![3579021542061,96932524446,16477160638,598240347]
    | 18 => ![3477245639863,96895894115,16246908387,616581172]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,101853969056,12514485642,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 98835275, 98835275, 69639514, 59990690, 59990690, 59990690, 69639514, 59990690, 59990690, 59990690, 69639514, 56002870, 38966569, 87962293, 88723542, 139497828, 172044872],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 4012817, 4012817, 5770160, 6735169, 6735169, 6735169, 5770160, 6735169, 6735169, 6735169, 5770160, 7226937, 10470719, 4528250, 4489776, 2787206, 2212575]⟩,
⟨50956,102044616688,12471812248,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55879536, 38851026, 87906405, 88679321, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7242814, 10503302, 4531074, 4492011, 2787512, 2212690]⟩,
⟨50956,102044616688,12471812248,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55879536, 38851026, 87906405, 88679321, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7242814, 10503302, 4531074, 4492011, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 137609297, 137609297, 96959761, 71592794, 71592794, 71592794, 96959761, 71592794, 71592794, 71592794, 96959761, 66833735, 48752403, 92606906, 92606940, 140678444, 172852572],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2828705, 2828705, 4092151, 5612116, 5612116, 5612116, 4092151, 5612116, 5612116, 5612116, 4092151, 6024999, 8331956, 4293509, 4293507, 2761263, 2202813]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 151744692, 151744692, 108656909, 73758235, 73758235, 73758235, 108656909, 73758235, 73758235, 73758235, 108656909, 68855231, 52942202, 93331712, 93331746, 141183924, 173198388],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2543579, 2543579, 3632797, 5439625, 5439625, 5439625, 3632797, 5439625, 5439625, 5439625, 3632797, 5841394, 7654793, 4256877, 4256875, 2750156, 2198634]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 138481591, 138481591, 97574381, 72016788, 72016788, 72016788, 97574381, 72016788, 72016788, 72016788, 97574381, 67229545, 48972554, 92748823, 92748858, 140705004, 172870742],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2809537, 2809537, 4066153, 5578342, 5578342, 5578342, 4066153, 5578342, 5578342, 5578342, 4066153, 5989049, 8293819, 4286336, 4286335, 2760680, 2202594]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 153784841, 153784841, 119764834, 74749886, 74749886, 74749886, 119764834, 74749886, 74749886, 74749886, 119764834, 69780963, 56920948, 93663632, 93663667, 141663941, 173526784],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2509583, 2509583, 3277436, 5360634, 5360634, 5360634, 3277436, 5360634, 5360634, 5360634, 3277436, 5757313, 7108751, 4240102, 4240100, 2739608, 2194665]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 139945371, 139945371, 98605763, 72728285, 72728285, 72728285, 98605763, 72728285, 72728285, 72728285, 98605763, 67893746, 49341984, 92980841, 92987006, 140749574, 172901234],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2777372, 2777372, 4022525, 5521667, 5521667, 5521667, 4022525, 5521667, 5521667, 5521667, 4022525, 5928722, 8229823, 4274610, 4274299, 2759700, 2202225]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 149834438, 149834438, 105573617, 86200704, 86200704, 86200704, 105573617, 86200704, 86200704, 86200704, 105573617, 80470599, 51837799, 94188057, 97496427, 141050683, 173107233],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2575411, 2575411, 3740072, 4624162, 4624162, 4624162, 3740072, 4624162, 4624162, 4624162, 3740072, 4965179, 7823991, 4213597, 4069450, 2753084, 2199736]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340340, 101340340, 154726492, 154726492, 133472829, 75207593, 75207593, 75207593, 141232878, 75207593, 75207593, 75207593, 115173298, 70208244, 131355278, 93816833, 93816868, 150644102, 177543927],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906852, 3906852, 2493892, 2493892, 2919600, 5328830, 5328830, 5328830, 2749080, 5328830, 5328830, 5328830, 3406077, 5722403, 2966131, 4232359, 4232357, 2561919, 2146115]⟩,
⟨0,183480963599,0,0,0,0,0,[202924353, 250671239, 202924353, 202924353, 202924353, 170456466, 202924353, 250671239, 202924353, 170456466, 250671239, 202924353, 202924353, 202924353, 250671239, 202924353, 202924353, 202924353, 202924353, 192801318, 161841670, 137772485, 137772519, 154322145, 182186697],[1839373, 1445925, 1839373, 1839373, 1839373, 2231772, 1839373, 1445925, 1839373, 2231772, 1445925, 1839373, 1839373, 1839373, 1445925, 1839373, 1839373, 1839373, 1839373, 1961718, 2375326, 2825119, 2825118, 2500629, 2090003]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 148653928, 148653928, 128234409, 72255913, 72255913, 72255913, 135689897, 72255913, 72255913, 72255913, 135689897, 67452774, 110923515, 92828862, 92828896, 148179103, 176484602],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2595083, 2595083, 3040144, 5559294, 5559294, 5559294, 2870882, 5559294, 5559294, 5559294, 2870882, 5968774, 3553937, 4282291, 4282290, 2602995, 2158917]⟩,
⟨44896,96895107979,10491634288,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 129133695, 146945235, 126969284, 71543057, 71543057, 71543057, 134351220, 71543057, 71543057, 71543057, 115173298, 66787304, 108412142, 92590258, 92590293, 147876117, 176228766],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 3014949, 2623556, 3075589, 5616077, 5616077, 5616077, 2900298, 5616077, 5616077, 5616077, 3406077, 6029216, 3641313, 4294350, 4294349, 2608044, 2162009]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 120648180, 120648180, 170456466, 146945235, 131589605, 110848554, 110848554, 110848554, 131589605, 110848554, 110848554, 110848554, 131589605, 103480009, 61156460, 98695458, 105746433, 142174936, 173876374],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3252687, 3252687, 2231772, 2623556, 2960982, 3556545, 3556545, 3556545, 2960982, 3556545, 3556545, 3556545, 2960982, 3816344, 6600681, 4018731, 3734059, 2728379, 2190440]⟩]
private theorem success : checkAll pk1_30_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_24_0 lg mn ≤ 103463654636087193 := by decide +kernel
theorem cert : Cert pk1_30_26_24_0 ![5000000000000,1490000000000,0,0] 103463654636087193 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_24_0 103463654636087193 ≤ 105915564008080371 := by decide +kernel
end pk1_30_26_24_0_v

namespace pk1_30_26_26_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![194749918049,57998301469,0,474735119],
![0,0,0,0],
![270744409467,0,3984551559,0],
![0,0,0,0],
![0,0,0,0],
![0,35418693733,0,1014949787],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6445037077,0,313660556],
![568272028864,491722446565,67409313889,686439423],
![5790673600102,0,0,1142632938],
![39488882833686,0,0,0],
![0,733426100816,51387908465,0],
![37615316822010,230460374469,16705678993,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572882,94188042413,25306014983,487251663]
  | some i => match i.val with
    | 1 => ![379917954010,89214501191,15344840575,451680044]
    | 3 => ![375235368612,89214501191,15344840575,457173631]
    | 4 => ![375235368612,89214501191,15344840575,457173631]
    | 5 => ![730001695202,93069883128,15344840931,703306024]
    | 7 => ![1079707671104,86975311484,16108504296,604999033]
    | 9 => ![739738195822,88124459431,17765783360,651675372]
    | 10 => ![1112690857712,86975311484,16108504296,604999033]
    | 12 => ![759521630107,115402925787,15406324953,695391274]
    | 13 => ![825490861578,90639655738,22805219870,581298395]
    | 15 => ![2583261525822,90514563523,19984452871,534754803]
    | 16 => ![2600069098082,190437920786,51072904171,227010939]
    | 17 => ![2033330521346,86975311484,16108504296,604999033]
    | 18 => ![1962407265578,86975311484,16108504296,604999033]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,89213580447,15343832502,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 50988067, 50988067, 123117097, 123117097, 69639514, 59843266, 59843266, 59843266, 69639514, 59843266, 59843266, 59843266, 69639514, 55865245, 38966569, 87962293, 89884616, 139497828, 172035335],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7957963, 7957963, 3183516, 3183516, 5770160, 6752177, 6752177, 6752177, 5770160, 6752177, 6752177, 6752177, 5770160, 7244653, 10470719, 4528250, 4431095, 2787206, 2212690]⟩,
⟨50956,89213580447,15343832502,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 123117097, 123117097, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 89884616, 139483888, 172035335],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 3183516, 3183516, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4431095, 2787512, 2212690]⟩,
⟨50956,89213580447,15343832502,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 123117097, 123117097, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 89884616, 139483888, 172035335],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 3183516, 3183516, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4431095, 2787512, 2212690]⟩,
⟨51339,93069102785,15343825246,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 63705676, 63705676, 123117097, 123117097, 82357123, 59843266, 59843266, 59843266, 82357123, 59843266, 59843266, 59843266, 82357123, 55865245, 43521887, 89884582, 89884616, 140047406, 172035335],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6331182, 6331182, 3183516, 3183516, 4852906, 6752177, 6752177, 6752177, 4852906, 6752177, 6752177, 6752177, 4852906, 7244653, 9355527, 4431096, 4431095, 2775130, 2212690]⟩,
⟨50434,86974466854,15943790658,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 87796746, 87796746, 127981196, 127981196, 106448194, 62207550, 62207550, 62207550, 106448194, 62207550, 62207550, 62207550, 106448194, 58072366, 52151063, 90675943, 90675977, 141088476, 172883850],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4536617, 4536617, 3047238, 3047238, 3709643, 6485083, 6485083, 6485083, 3709643, 6485083, 6485083, 6485083, 3709643, 6960527, 7774600, 4391101, 4391099, 2752253, 2202435]⟩,
⟨53259,88123545946,17764759203,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 64376412, 64376412, 138537114, 138537114, 83027859, 67338445, 67338445, 67338445, 83027859, 67338445, 67338445, 67338445, 83027859, 62862190, 43762138, 90281891, 92393365, 140076391, 172440687],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 6262278, 6262278, 2808317, 2808317, 4812988, 5979158, 5979158, 5979158, 4812988, 5979158, 5979158, 5979158, 4812988, 6417833, 9301634, 4411016, 4304301, 2774493, 2207791]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 90068941, 90068941, 127981196, 127981196, 108720388, 62207550, 62207550, 62207550, 108720388, 62207550, 62207550, 62207550, 108720388, 58072366, 52964940, 90675943, 90675977, 141186667, 172883850],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4421779, 4421779, 3047238, 3047238, 3630589, 6485083, 6485083, 6485083, 3630589, 6485083, 6485083, 6485083, 3630589, 6960527, 7651545, 4391101, 4391099, 2750095, 2202435]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 65739290, 65739290, 123508717, 123508717, 84390737, 60033620, 60033620, 60033620, 84390737, 60033620, 60033620, 60033620, 84390737, 56042946, 44250307, 89948296, 89948330, 140135286, 172103651],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 6124403, 6124403, 3172544, 3172544, 4731879, 6730217, 6730217, 6730217, 4731879, 6730217, 6730217, 6730217, 4731879, 7221778, 9197781, 4427876, 4427875, 2773199, 2211865]⟩,
⟨60565,90638875395,22804156228,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 70283876, 70283876, 166793949, 166793949, 88935324, 76780371, 76780371, 76780371, 88935324, 76780371, 76780371, 76780371, 88935324, 76780371, 45878132, 91305389, 97615579, 140331676, 172615336],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5716379, 5716379, 2292803, 2292803, 4479072, 5219965, 5219965, 5219965, 4479072, 5219965, 5219965, 5219965, 4479072, 5219965, 8862505, 4359288, 4064410, 2768883, 2205680]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116188594, 116188594, 152668767, 152668767, 131697745, 74207391, 74207391, 74207391, 139354591, 74207391, 74207391, 74207391, 139354591, 69274529, 89252026, 94692470, 94692504, 145564537, 176195317],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3377631, 3377631, 2528181, 2528181, 2958606, 5403847, 5403847, 5403847, 2790354, 5403847, 5403847, 5403847, 2790354, 5803311, 4463066, 4188104, 4188102, 2653896, 2162414]⟩,
⟨0,190437140443,0,0,0,0,0,[325305071, 250671239, 325305071, 325305071, 250671239, 325305071, 192533678, 170456466, 146945235, 146945235, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159125545, 89666764, 112485783, 126908516, 145614574, 176229548],[1063255, 1445925, 1063255, 1063255, 1445925, 1063255, 1964952, 2231772, 2623556, 2623556, 2231772, 2231772, 2231772, 2231772, 2231772, 2231772, 2231772, 2231772, 2231772, 2420587, 4442105, 3499582, 3077291, 2652796, 2162000]⟩,
⟨46734,86974466854,13790073252,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654008, 93654008, 127981196, 127981196, 110401324, 62207550, 62207550, 62207550, 116820006, 62207550, 62207550, 62207550, 116820006, 58072366, 75682200, 90675943, 90675977, 143927400, 172883850],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240588, 4240588, 3047238, 3047238, 3572105, 6485083, 6485083, 6485083, 3359941, 6485083, 6485083, 6485083, 3359941, 6960527, 5295978, 4391101, 4391099, 2689870, 2202435]⟩,
⟨44896,86974466854,12619706989,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654008, 93654008, 127981196, 127981196, 110401324, 62207550, 62207550, 62207550, 116820006, 62207550, 62207550, 62207550, 116820006, 58072366, 73932132, 90675943, 90675977, 143716262, 172883850],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240588, 4240588, 3047238, 3047238, 3572105, 6485083, 6485083, 6485083, 3359941, 6485083, 6485083, 6485083, 3359941, 6960527, 5425773, 4391101, 4391099, 2694510, 2202435]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80585587, 80585587, 146945235, 186114314, 99237034, 85674128, 85674128, 85674128, 99237034, 85674128, 85674128, 85674128, 99237034, 84654767, 49568099, 93090212, 100207076, 140776854, 172919897],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4958336, 4958336, 2623556, 2042535, 3995822, 4655501, 4655501, 4655501, 3995822, 4655501, 4655501, 4655501, 3995822, 4716166, 8190653, 4269083, 3954789, 2759101, 2202000]⟩]
private theorem success : checkAll pk1_30_26_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_26_0 lg mn ≤ 94138658728590312 := by decide +kernel
theorem cert : Cert pk1_30_26_26_0 ![5000000000000,1490000000000,0,0] 94138658728590312 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_26_0 94138658728590312 ≤ 96484512931446866 := by decide +kernel
end pk1_30_26_26_0_v

namespace pk1_30_26_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![194749918049,57869576466,0,474735119],
![0,0,0,0],
![384730217440,0,5693553568,0],
![0,0,0,0],
![335790348689,66183396927,0,0],
![0,0,0,846838620],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8570760844,0,288686630],
![233569003416,222018841472,4067593920,1663122387],
![6386292467792,233218993365,69364412654,0],
![0,0,0,0],
![40905757438183,951486723157,65743613276,0],
![38408058643610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572881,94188042413,25306014861,487250842]
  | some i => match i.val with
    | 1 => ![379917954009,89343306464,15316027577,451680044]
    | 3 => ![375235368612,89343306464,15316027577,457173548]
    | 4 => ![375235368612,89343306464,15316027577,457173548]
    | 5 => ![730001695201,93201720103,15316027577,690948081]
    | 7 => ![1077893088823,86975404314,16108504482,604999095]
    | 9 => ![739738195821,88253264704,17737657442,651675372]
    | 10 => ![1112690857711,86975404314,16108504482,604999095]
    | 12 => ![759521630107,115402925787,15406325382,680531059]
    | 13 => ![825490861578,90639655738,22805219842,581298395]
    | 15 => ![2583261525821,90514563523,19984452992,534754803]
    | 16 => ![2829723400902,180733449431,48307943082,288782275]
    | 17 => ![2033330521346,86975404314,16108504482,604999095]
    | 18 => ![1962407265578,86975404314,16108504482,604999095]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,89342305449,15315019489,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 50988067, 50988067, 133818937, 133818937, 100624369, 65045072, 65045072, 65045072, 100624369, 65045072, 65045072, 65045072, 100624369, 60721267, 41806058, 96444724, 97866858, 145831568, 177983010],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7957963, 7957963, 2911995, 2911995, 3937138, 6193588, 6193588, 6193588, 3937138, 6193588, 6193588, 6193588, 3937138, 6650887, 9747562, 4113937, 4053781, 2648028, 2140808]⟩,
⟨50956,89342305449,15315019489,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 133818937, 133818937, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60721267, 41690515, 96388836, 97866858, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2911995, 2911995, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6650887, 9775617, 4116301, 4053781, 2648334, 2140808]⟩,
⟨50956,89342305449,15315019489,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 133818937, 133818937, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60721267, 41690515, 96388836, 97866858, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2911995, 2911995, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6650887, 9775617, 4116301, 4053781, 2648334, 2140808]⟩,
⟨51339,93200939760,15315012232,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 63705676, 63705676, 133818937, 133818937, 113341978, 65045072, 65045072, 65045072, 113341978, 65045072, 65045072, 65045072, 113341978, 60721267, 46361376, 97866842, 97866858, 146381146, 177983010],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6331182, 6331182, 2911995, 2911995, 3469793, 6193588, 6193588, 6193588, 3469793, 6193588, 6193588, 6193588, 3469793, 6650887, 8770918, 4053781, 4053781, 2635951, 2140808]⟩,
⟨50434,86974466854,15943790658,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 87671741, 87671741, 138866559, 138866559, 119791445, 67498560, 67498560, 67498560, 126756064, 67498560, 67498560, 67498560, 126756064, 63011662, 54945776, 98688062, 98688077, 147416814, 178863540],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4542934, 4542934, 2801078, 2801078, 3276690, 5964615, 5964615, 5964615, 3081563, 5964615, 5964615, 5964615, 3081563, 6402478, 7368619, 4019044, 4019043, 2615698, 2130166]⟩,
⟨53259,88252270948,17736632872,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 64376412, 64376412, 149243329, 149243329, 114012714, 72542377, 72542377, 72542377, 114012714, 72542377, 72542377, 72542377, 114012714, 67720196, 46601627, 98764322, 100376319, 146410131, 178388362],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 6262278, 6262278, 2585261, 2585261, 3446456, 5536476, 5536476, 5536476, 3446456, 5536476, 5536476, 5536476, 3446456, 5944485, 8725384, 4015818, 3947630, 2635314, 2135909]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 90068941, 90068941, 138866559, 138866559, 119791445, 67498560, 67498560, 67498560, 126756064, 67498560, 67498560, 67498560, 126756064, 63011662, 55804429, 98688062, 98688077, 147520407, 178863540],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4421779, 4421779, 2801078, 2801078, 3276690, 5964615, 5964615, 5964615, 3081563, 5964615, 5964615, 5964615, 3081563, 6402478, 7252482, 4019044, 4019043, 2613972, 2130166]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 65739290, 65739290, 134394080, 134394080, 115375592, 65324631, 65324631, 65324631, 115375592, 65324631, 65324631, 65324631, 115173298, 60982242, 47089796, 97960415, 97960430, 146469026, 178083341],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 6124403, 6124403, 2899356, 2899356, 3400409, 6164869, 6164869, 6164869, 3400409, 6164869, 6164869, 6164869, 3406077, 6620780, 8632863, 4049823, 4049823, 2634020, 2139595]⟩,
⟨60565,90638875395,22804156228,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 70283876, 70283876, 181520798, 170456466, 119920179, 77712558, 77712558, 77712558, 119920179, 77712558, 77712558, 77712558, 119920179, 77712558, 48717621, 99787820, 105627679, 146665416, 178563011],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5716379, 5716379, 2098051, 2231772, 3273084, 5155440, 5155440, 5155440, 3273084, 5155440, 5155440, 5155440, 3273084, 5155440, 8337981, 3972524, 3738191, 2629705, 2133798]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116188594, 116188594, 163554130, 163554130, 141087866, 79498401, 79498401, 79498401, 149290649, 79498401, 79498401, 79498401, 149290649, 74213825, 92091515, 102704589, 102704604, 151898277, 182142992],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3377631, 3377631, 2346790, 2346790, 2752266, 5031827, 5031827, 5031827, 2584473, 5031827, 5031827, 5031827, 2584473, 5403334, 4319557, 3849144, 3849143, 2541020, 2090532]⟩,
⟨0,180732669088,0,0,0,0,0,[202924353, 307693854, 250671239, 307693854, 250671239, 307693854, 146945235, 208354456, 146945235, 129133695, 202924353, 167187225, 167187225, 167187225, 202924353, 167187225, 167187225, 167187225, 170456466, 156073624, 98173095, 123709243, 132055371, 152631992, 182644951],[1839373, 1153553, 1445925, 1153553, 1445925, 1153553, 2623556, 1794627, 2623556, 3014949, 1839373, 2286250, 2286250, 2286250, 1839373, 2286250, 2286250, 2286250, 2231772, 2471443, 4040827, 3166925, 2950747, 2528794, 2084465]⟩,
⟨46734,86974466854,13790073252,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654008, 93654008, 138866559, 138866559, 119791445, 67498560, 67498560, 67498560, 126756064, 67498560, 67498560, 67498560, 126756064, 63011662, 78521689, 98688062, 98688077, 150261140, 178863540],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240588, 4240588, 2801078, 2801078, 3276690, 5964615, 5964615, 5964615, 3081563, 5964615, 5964615, 5964615, 3081563, 6402478, 5099433, 4019044, 4019043, 2568301, 2130166]⟩,
⟨44896,86974466854,12619706989,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654008, 93654008, 129133695, 129133695, 119791445, 67498560, 67498560, 67498560, 126756064, 67498560, 67498560, 67498560, 126756064, 63011662, 76771621, 98688062, 98688077, 150050002, 178863540],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240588, 4240588, 3014949, 3014949, 3276690, 5964615, 5964615, 5964615, 3081563, 5964615, 5964615, 5964615, 3081563, 6402478, 5220570, 4019044, 4019043, 2571819, 2130166]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80585587, 80585587, 146945235, 170456466, 130221889, 84388434, 84388434, 84388434, 129133695, 84388434, 84388434, 84388434, 115173298, 84388434, 52407588, 101572643, 108219176, 147110594, 178867572],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4958336, 4958336, 2623556, 2231772, 2991037, 4732016, 4732016, 4732016, 3014949, 4732016, 4732016, 4732016, 3406077, 4732016, 7734155, 3897025, 3648027, 2620801, 2130117]⟩]
private theorem success : checkAll pk1_30_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_2_0 lg mn ≤ 97630360712063999 := by decide +kernel
theorem cert : Cert pk1_30_26_2_0 ![5000000000000,1490000000000,0,0] 97630360712063999 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_2_0 97630360712063999 ≤ 99976214914920553 := by decide +kernel
end pk1_30_26_2_0_v

namespace pk1_30_26_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,34168344712,0,206957936],
![0,0,0,0],
![158825730032,0,6861516507,0],
![0,0,0,0],
![0,0,0,0],
![0,46031354652,0,990455233],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6774705416,0,325060490],
![568272028864,493141748840,66241259434,2011701200],
![5790673600103,0,0,0],
![41616449437086,0,0,0],
![0,949495158325,74593090299,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001845,110919896237,28942583767,396754786]
  | some i => match i.val with
    | 1 => ![379918035609,101854764880,12515493673,451680289]
    | 3 => ![375235368837,101971631963,12489334689,457173670]
    | 4 => ![375235368837,101971631963,12489334689,457173670]
    | 5 => ![1059475219845,96882613815,16262973538,615301769]
    | 7 => ![1229270945606,97554212014,16962410888,573715837]
    | 9 => ![1068396928406,96834046465,16399923443,604392767]
    | 10 => ![1390513511819,97964581339,17282714128,562571435]
    | 12 => ![1083368437106,109493638151,16629737228,590828182]
    | 13 => ![1184513961296,99161309408,20981328493,531950637]
    | 15 => ![4407039337586,98153980982,17430553360,557427644]
    | 16 => ![5038837766781,189822679702,60714027683,227010939]
    | 17 => ![3579021542061,96932524446,16477160860,598240347]
    | 18 => ![3477245639863,96896323590,16246908218,616581172]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,101853969056,12514485642,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 98835275, 98835275, 69639514, 59990690, 59990690, 59990690, 69639514, 59990690, 59990690, 59990690, 69639514, 56002870, 38966569, 87962293, 88723523, 145831568, 177992547],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 4012817, 4012817, 5770160, 6735169, 6735169, 6735169, 5770160, 6735169, 6735169, 6735169, 5770160, 7226937, 10470719, 4528250, 4489777, 2648028, 2140693]⟩,
⟨50956,101970836877,12488326667,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55927266, 38851026, 87906405, 88696415, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7236669, 10503302, 4531074, 4491147, 2648334, 2140808]⟩,
⟨50956,101970836877,12488326667,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55927266, 38851026, 87906405, 88696415, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7236669, 10503302, 4531074, 4491147, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 137609297, 137609297, 96959761, 71592794, 71592794, 71592794, 96959761, 71592794, 71592794, 71592794, 96959761, 66833735, 48752403, 92606906, 92606922, 147012184, 178800247],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2828705, 2828705, 4092151, 5612116, 5612116, 5612116, 4092151, 5612116, 5612116, 5612116, 4092151, 6024999, 8331956, 4293509, 4293508, 2622440, 2130931]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 151744692, 151744692, 108656909, 73758235, 73758235, 73758235, 108656909, 73758235, 73758235, 73758235, 108656909, 68855231, 52942202, 93331712, 93331727, 147517664, 179146063],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2543579, 2543579, 3632797, 5439625, 5439625, 5439625, 3632797, 5439625, 5439625, 5439625, 3632797, 5841394, 7654793, 4256877, 4256876, 2614017, 2126752]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 138481591, 138481591, 97574381, 72016788, 72016788, 72016788, 97574381, 72016788, 72016788, 72016788, 97574381, 67229545, 48972554, 92748823, 92748839, 147038744, 178818417],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2809537, 2809537, 4066153, 5578342, 5578342, 5578342, 4066153, 5578342, 5578342, 5578342, 4066153, 5989049, 8293819, 4286336, 4286336, 2621998, 2130712]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 153784841, 153784841, 119764834, 74749886, 74749886, 74749886, 119764834, 74749886, 74749886, 74749886, 119764834, 69780963, 56920948, 93663632, 93663648, 147997681, 179474459],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2509583, 2509583, 3277436, 5360634, 5360634, 5360634, 3277436, 5360634, 5360634, 5360634, 3277436, 5757313, 7108751, 4240102, 4240101, 2606018, 2122783]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 139945371, 139945371, 98605763, 72728285, 72728285, 72728285, 98605763, 72728285, 72728285, 72728285, 98605763, 67893746, 49341984, 92980841, 92986988, 147083314, 178848909],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2777372, 2777372, 4022525, 5521667, 5521667, 5521667, 4022525, 5521667, 5521667, 5521667, 4022525, 5928722, 8229823, 4274610, 4274300, 2621255, 2130343]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 149834438, 149834438, 105573617, 86200704, 86200704, 86200704, 105573617, 86200704, 86200704, 86200704, 105573617, 80470599, 51837799, 94188057, 97496409, 147384423, 179054908],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2575411, 2575411, 3740072, 4624162, 4624162, 4624162, 3740072, 4624162, 4624162, 4624162, 3740072, 4965179, 7823991, 4213597, 4069451, 2616238, 2127853]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340340, 101340340, 154726492, 154726492, 133472829, 75207593, 75207593, 75207593, 141232878, 75207593, 75207593, 75207593, 141232878, 70208244, 131355278, 93816833, 93816849, 156977842, 183473253],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906852, 3906852, 2493892, 2493892, 2919600, 5328830, 5328830, 5328830, 2749080, 5328830, 5328830, 5328830, 2749080, 5722403, 2966131, 4232359, 4232358, 2456376, 2074454]⟩,
⟨0,189821885451,0,0,0,0,0,[320851216, 320851216, 320851216, 250671239, 250671239, 320851216, 202924353, 170456466, 250671239, 202924353, 250671239, 209212157, 209212157, 209212157, 250671239, 209212157, 209212157, 209212157, 146945235, 195304990, 146945235, 138670175, 138670190, 158858698, 186904855],[1086091, 1086091, 1086091, 1445925, 1445925, 1086091, 1839373, 2231772, 1445925, 1839373, 1445925, 1787560, 1787560, 1787560, 1445925, 1787560, 1787560, 1787560, 2623556, 1931459, 2623556, 2805393, 2805393, 2425034, 2032981]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 148653928, 148653928, 128234409, 72255913, 72255913, 72255913, 135689897, 72255913, 72255913, 72255913, 135689897, 67452774, 110923515, 92828862, 92828877, 154512843, 182413928],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2595083, 2595083, 3040144, 5559294, 5559294, 5559294, 2870882, 5559294, 5559294, 5559294, 2870882, 5968774, 3553937, 4282291, 4282291, 2497452, 2087257]⟩,
⟨44896,96895107979,10491634288,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 146945235, 146945235, 126969284, 71543057, 71543057, 71543057, 115173298, 71543057, 71543057, 71543057, 129133695, 66787304, 108412142, 92590258, 92590274, 154209857, 178795242],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2623556, 2623556, 3075589, 5616077, 5616077, 5616077, 3406077, 5616077, 5616077, 5616077, 3014949, 6029216, 3641313, 4294350, 4294350, 2502501, 2130992]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 120648180, 120648180, 146945235, 146945235, 131589605, 110848554, 110848554, 110848554, 131589605, 110848554, 110848554, 110848554, 131589605, 103480009, 61156460, 98695458, 105746414, 148508676, 179824049],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3252687, 3252687, 2623556, 2623556, 2960982, 3556545, 3556545, 3556545, 2960982, 3556545, 3556545, 3556545, 2960982, 3816344, 6600681, 4018731, 3734060, 2597503, 2118558]⟩]
private theorem success : checkAll pk1_30_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_8_0 lg mn ≤ 105414579412530613 := by decide +kernel
theorem cert : Cert pk1_30_26_8_0 ![5000000000000,1490000000000,0,0] 105414579412530613 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_8_0 105414579412530613 ≤ 107866488784523791 := by decide +kernel
end pk1_30_26_8_0_v

namespace pk1_30_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,36220614241,0,206957936],
![0,0,0,0],
![612881545067,0,9466335502,0],
![0,1223565861,0,0],
![424821048616,0,0,0],
![0,99574691365,0,797090532],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9904447882,0,242295400],
![0,0,0,0],
![0,160777925443,18006487231,593696181],
![7066471756426,278668414085,60330257348,1094977268],
![42016374987136,0,0,0],
![0,928309456451,64430979268,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001846,110919896237,28942584067,396754786]
  | some i => match i.val with
    | 1 => ![379917954010,99919367797,12948702101,451680044]
    | 3 => ![375235374034,99919367797,12948702101,457173542]
    | 4 => ![375235374034,99919367797,12948702101,457173542]
    | 5 => ![1059475219846,96882782457,16262973200,619125330]
    | 7 => ![1229270945606,97554212014,16962410566,573715624]
    | 9 => ![1068396928406,96833724107,16399923332,610357509]
    | 10 => ![1390513517242,97964581339,17282713960,562571674]
    | 12 => ![1083368437106,109493638151,16629737012,593513909]
    | 13 => ![1184513961296,99161330327,20981328112,531950155]
    | 15 => ![4407039337586,98153980982,17430553551,557428224]
    | 16 => ![5276120469626,169081941566,64259211371,288782275]
    | 17 => ![3579021547484,96932530353,16477160608,602856756]
    | 18 => ![3479113245470,96701022167,16246908025,620405089]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 130184903, 69396316, 69396316, 69396316, 130184903, 64783266, 46630904, 104405902, 104405902, 151744844, 183535855],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2991849, 5792249, 5792249, 5792249, 2991849, 6220483, 8719835, 3780700, 3780700, 2543577, 2073698]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 104405902, 104405902, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 104405902, 104405902, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 163880881, 163880881, 141369747, 79657217, 79657217, 79657217, 149588918, 79657217, 79657217, 79657217, 129133695, 74362084, 56416738, 107584157, 107584157, 152925460, 184353092],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2341346, 2341346, 2746072, 5020834, 5020834, 5020834, 2579503, 5020834, 5020834, 5020834, 3014949, 5391525, 7173659, 3670121, 3670121, 2523903, 2063821]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 168335896, 168335896, 145212809, 81822658, 81822658, 81822658, 153655415, 81822658, 81822658, 81822658, 153655415, 76383579, 60606537, 108565185, 108565185, 153430940, 184698908],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2267109, 2267109, 2661625, 4884714, 4884714, 4884714, 2511740, 4884714, 4884714, 4884714, 2511740, 5247430, 6664123, 3635988, 3635988, 2515480, 2059641]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 146945235, 146945235, 142122220, 80081211, 80081211, 80081211, 146945235, 80081211, 80081211, 80081211, 150385140, 74757894, 56636889, 107473850, 107473850, 152952020, 184371262],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2623556, 2623556, 2729537, 4991486, 4991486, 4991486, 2623556, 4991486, 4991486, 4991486, 2566235, 5359996, 7145318, 3673959, 3673959, 2523461, 2063601]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 170376045, 170376045, 146972718, 82814309, 82814309, 82814309, 146945235, 82814309, 82814309, 82814309, 155517644, 77309312, 64585283, 108897106, 108897106, 153910957, 185027304],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2233112, 2233112, 2623098, 4825698, 4825698, 4825698, 2623556, 4825698, 4825698, 4825698, 2480708, 5183352, 6240821, 3624440, 3624440, 2507481, 2055672]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 166216955, 166216955, 143384932, 80792708, 80792708, 80792708, 151721265, 80792708, 80792708, 80792708, 151721265, 75422095, 57006319, 108220446, 108220446, 152996590, 184401754],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2302418, 2302418, 2701791, 4946009, 4946009, 4946009, 2543970, 4946009, 4946009, 4946009, 2543970, 5313982, 7097761, 3647983, 3647983, 2522718, 2063233]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 193934097, 193934097, 166119006, 88771296, 88771296, 88771296, 166119006, 88771296, 88771296, 88771296, 166119006, 87998948, 59502134, 110544393, 112728637, 153297699, 184607753],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 1948027, 1948027, 2304050, 4487362, 4487362, 4487362, 2304050, 4487362, 4487362, 4487362, 2304050, 4526397, 6791531, 3567127, 3491132, 2517701, 2060743]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340340, 101340340, 171317696, 170456466, 147785022, 83272016, 83272016, 83272016, 156377174, 83272016, 83272016, 83272016, 156377174, 77736593, 139019613, 109050307, 109050307, 162891118, 188515690],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906852, 3906852, 2221363, 2231772, 2609562, 4798458, 4798458, 4798458, 2466385, 4798458, 4798458, 4798458, 2466385, 5153776, 2797714, 3619110, 3619110, 2357839, 2013513]⟩,
⟨0,169081138382,0,0,0,0,0,[250671239, 202924353, 202924353, 202924353, 250671239, 250671239, 146945235, 202924353, 170456466, 170456466, 170456466, 228252382, 228252382, 228252382, 202924353, 228252382, 228252382, 202924353, 250671239, 146945235, 160464643, 157577414, 157577414, 165478362, 192940964],[1445925, 1839373, 1839373, 1839373, 1445925, 1445925, 2623556, 1839373, 2231772, 2231772, 2231772, 1630663, 1630663, 1630663, 1839373, 1630663, 1630663, 1839373, 1445925, 2623556, 2398273, 2446385, 2446385, 2314726, 1960030]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 165245132, 165245132, 142546601, 80320336, 80320336, 80320336, 150834194, 80320336, 80320336, 80320336, 150834194, 74981123, 118587850, 107697236, 107697236, 160426119, 187456364],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2318612, 2318612, 2720212, 4974934, 4974934, 4974934, 2558752, 4974934, 4974934, 4974934, 2558752, 5344506, 3310411, 3666186, 3666186, 2398915, 2026315]⟩,
⟨44896,96700211445,10533441465,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 146945235, 129133695, 141281477, 79607480, 79607480, 79607480, 129133695, 79607480, 79607480, 79607480, 115173298, 74315653, 116122561, 107174570, 107174570, 160128693, 187200528],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2623556, 3014949, 2748012, 5024277, 5024277, 5024277, 3014949, 5024277, 5024277, 5024277, 3406077, 5395223, 3379481, 3684371, 3684371, 2403871, 2029407]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 120648180, 120648180, 146945235, 129133695, 192134994, 102673817, 102673817, 102673817, 192134994, 102673817, 102673817, 102673817, 115173298, 102673817, 68820795, 114949069, 120979873, 154421952, 185376894],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3252687, 3252687, 2623556, 3014949, 1969771, 3850446, 3850446, 3850446, 1969771, 3850446, 3850446, 3850446, 3406077, 3850446, 5844522, 3413878, 3243394, 2498966, 2051447]⟩]
private theorem success : checkAll pk1_30_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_0_0 lg mn ≤ 110151281033406405 := by decide +kernel
theorem cert : Cert pk1_30_2_0_0 ![5000000000000,1490000000000,0,0] 110151281033406405 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_0_0 110151281033406405 ≤ 112603190405399583 := by decide +kernel
end pk1_30_2_0_0_v

namespace pk1_30_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![194749918049,58272989397,0,474735119],
![0,0,0,0],
![449566720140,0,7008712602,0],
![0,0,0,0],
![700054552977,0,0,0],
![0,89725556899,0,737326861],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9904447882,0,273143625],
![0,0,0,0],
![0,160777925443,78336744579,435592744],
![7066471756426,276533215646,0,1097395087],
![445244259490,0,0,0],
![41571130727647,690207126512,49357342256,0],
![39148176997450,239634938641,15073637012,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572881,94188042413,25306014861,487250842]
  | some i => match i.val with
    | 1 => ![379917954009,88939692968,15406325025,451680044]
    | 3 => ![375235374034,88939692968,15406325025,457173548]
    | 4 => ![375235374034,88939692968,15406325025,457173548]
    | 5 => ![730001695201,92788554522,15406325025,667083061]
    | 7 => ![1091189657132,86906360055,16007704310,609262360]
    | 9 => ![739738195821,87613328540,17877519570,651675372]
    | 10 => ![1112530081368,86954510467,16112953651,605601150]
    | 12 => ![759521631052,115402925787,15406325025,667083061]
    | 13 => ![825490854821,90639655738,22805219594,581298395]
    | 15 => ![2583261525821,90514563523,19984452862,534754803]
    | 16 => ![3067227459821,170697287746,45448476247,227010939]
    | 17 => ![2033976434671,86906360055,16007704573,609262360]
    | 18 => ![1963069627946,86906360055,16007704324,609262360]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,88938892518,15405316958,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 50988067, 50988067, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 130184903, 69396316, 69396316, 69396316, 130184903, 64783266, 46630904, 104405902, 104405902, 151744844, 183535855],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7957963, 7957963, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2991849, 5792249, 5792249, 5792249, 2991849, 6220483, 8719835, 3780700, 3780700, 2543577, 2073698]⟩,
⟨50956,88938892518,15405316958,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 104405902, 104405902, 151730904, 183535855],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,88938892518,15405316958,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 104405902, 104405902, 151730904, 183535855],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,92787774179,15405309702,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 63705676, 63705676, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 130319900, 69396316, 69396316, 69396316, 129133695, 64783266, 51186222, 104405902, 104405902, 152294422, 183535855],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6331182, 6331182, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2988883, 5792249, 5792249, 5792249, 3014949, 6220483, 7926721, 3780700, 3780700, 2534419, 2073698]⟩,
⟨50434,86905341208,15958964837,0,0,0,0,[101959849, 101959849, 101959849, 101959849, 101959849, 101959849, 88587734, 88587734, 146601331, 146601331, 126463748, 71258171, 71258171, 71258171, 133816292, 71258171, 71258171, 71258171, 133816292, 66521356, 60098722, 105029093, 105029093, 153369674, 184204054],[3880647, 3880647, 3880647, 3880647, 3880647, 3880647, 4496640, 4496640, 2631113, 2631113, 3089752, 5638770, 5638770, 5638770, 2912053, 5638770, 5638770, 5638770, 2912053, 6053371, 6722706, 3759017, 3759017, 2516501, 2065622]⟩,
⟨53259,87612166142,17876495362,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 64376412, 64376412, 158510982, 158510982, 136737458, 76723209, 76723209, 76723209, 143573248, 76723209, 76723209, 76723209, 143573248, 71925447, 51426473, 106624722, 106624722, 152323407, 183941207],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 6262278, 6262278, 2430828, 2430828, 2847863, 5223921, 5223921, 5223921, 2697652, 5223921, 5223921, 5223921, 2697652, 5585618, 7888842, 3703502, 3703502, 2533936, 2068799]⟩,
⟨49792,86953654992,16111940130,0,0,0,0,[102511241, 102511241, 102511241, 102511241, 102511241, 102511241, 90057865, 90057865, 147271708, 147271708, 127042040, 71584020, 71584020, 71584020, 134428205, 71584020, 71584020, 71584020, 134428205, 66825545, 60625308, 105138159, 105138159, 153433204, 184320998],[3857323, 3857323, 3857323, 3857323, 3857323, 3857323, 4422339, 4422339, 2618116, 2618116, 3073551, 5612815, 5612815, 5612815, 2898607, 5612815, 5612815, 5612815, 2898607, 6025743, 6661957, 3755223, 3755223, 2515442, 2064209]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 65739290, 65739290, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 130319900, 69396316, 69396316, 69396316, 129133695, 64783266, 51914642, 104405902, 104405902, 152382302, 183535855],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 6124403, 6124403, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2988883, 5792249, 5792249, 5792249, 3014949, 6220483, 7811875, 3780700, 3780700, 2532954, 2073698]⟩,
⟨60565,90638875395,22804156228,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 70283876, 70283876, 189897607, 189897607, 149480712, 79880062, 79880062, 79880062, 149480712, 79880062, 79880062, 79880062, 149480712, 79880062, 53542466, 107727422, 112073150, 152578692, 184115856],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5716379, 5716379, 1996811, 1996811, 2581306, 5005409, 5005409, 5005409, 2581306, 5005409, 5005409, 5005409, 2581306, 5005409, 7569056, 3665136, 3513938, 2529682, 2066688]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116188594, 116188594, 171930939, 170456466, 148314015, 83570086, 83570086, 83570086, 156936923, 83570086, 83570086, 83570086, 156936923, 78014849, 96916361, 109150076, 109150076, 157811553, 187695837],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3377631, 3377631, 2213952, 2231772, 2600747, 4780719, 4780719, 4780719, 2457058, 4780719, 4780719, 4780719, 2457058, 5134516, 4093987, 3615639, 3615639, 2442483, 2023421]⟩,
⟨0,170696500431,0,0,0,0,0,[250671239, 250671239, 289104217, 289104217, 289104217, 289104217, 224715986, 202924353, 146945235, 146945235, 170456466, 162406071, 162406071, 162406071, 250671239, 162406071, 162406071, 162406071, 202924353, 151610292, 108858474, 133873781, 135537665, 159252314, 188681511],[1445925, 1445925, 1248868, 1248868, 1248868, 1248868, 1659804, 1839373, 2623556, 2623556, 2231772, 2365921, 2365921, 2365921, 1445925, 2365921, 2365921, 2365921, 1839373, 2545819, 3625784, 2910790, 2874227, 2418475, 2011509]⟩,
⟨46734,86905341208,13804973683,0,0,0,0,[101959849, 101959849, 101959849, 101959849, 101959849, 101959849, 93067963, 93067963, 146601331, 146601331, 126463748, 71258171, 71258171, 71258171, 133816292, 71258171, 71258171, 71258171, 133816292, 66521356, 83362470, 105029093, 105029093, 156176339, 184204054],[3880647, 3880647, 3880647, 3880647, 3880647, 3880647, 4270207, 4270207, 2631113, 2631113, 3089752, 5638770, 5638770, 5638770, 2912053, 5638770, 5638770, 5638770, 2912053, 6053371, 4793075, 3759017, 3759017, 2469732, 2065622]⟩,
⟨44896,86905341208,12634535103,0,0,0,0,[101959849, 101959849, 101959849, 101959849, 101959849, 101959849, 93067963, 93067963, 146601331, 129133695, 126463748, 71258171, 71258171, 71258171, 115173298, 71258171, 71258171, 71258171, 129133695, 66521356, 81612811, 105029093, 105029093, 155965250, 184204054],[3880647, 3880647, 3880647, 3880647, 3880647, 3880647, 4270207, 4270207, 2631113, 3014949, 3089752, 5638770, 5638770, 5638770, 3406077, 5638770, 5638770, 5638770, 3014949, 6053371, 4897202, 3759017, 3759017, 2473249, 2065622]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80585587, 80585587, 146945235, 129133695, 159782423, 85385129, 85385129, 85385129, 159782423, 85385129, 85385129, 85385129, 115173298, 85385129, 57232434, 109471568, 114664648, 153023870, 184420417],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4958336, 4958336, 2623556, 3014949, 2409641, 4672700, 4672700, 4672700, 2409641, 4672700, 4672700, 4672700, 3406077, 4672700, 7068653, 3604453, 3423774, 2522264, 2063007]⟩]
private theorem success : checkAll pk1_30_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_2_0 lg mn ≤ 100778271060044993 := by decide +kernel
theorem cert : Cert pk1_30_2_2_0 ![5000000000000,1490000000000,0,0] 100778271060044993 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_2_0 100778271060044993 ≤ 103124125262901547 := by decide +kernel
end pk1_30_2_2_0_v

namespace pk1_30_30_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![82761790547,11087964448,0,136551321],
![0,0,0,0],
![600893598062,12807114955,7695115806,0],
![16201817745,0,0,0],
![0,4042740504,0,0],
![0,86164984109,0,1031617584],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,588946508,0],
![0,6573897328,0,246467411],
![331480792216,218650693019,72843277712,759348139],
![6386292467792,238395265779,0,1009885266],
![40905757438182,0,0,0],
![0,951888651804,67169889412,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001845,112342668845,28652148763,396754800]
  | some i => match i.val with
    | 1 => ![379918035609,104446414513,11935395863,451680253]
    | 3 => ![375235368612,104658282031,11887971903,457173600]
    | 4 => ![375235368612,104658282031,11887971903,457173600]
    | 5 => ![1059475219845,96882613814,16262973257,603302260]
    | 7 => ![1229270945606,97554212014,16962410893,573716325]
    | 9 => ![1068396928406,96834046464,16399923533,629271894]
    | 10 => ![1390513511818,97964581339,17282714218,562571435]
    | 12 => ![1083368437106,109493638151,16629736850,587787955]
    | 13 => ![1184513961296,99161317493,20981328058,531950160]
    | 15 => ![4380034020882,98153980982,17430553196,557427644]
    | 16 => ![5142109511036,176785794859,63532213688,227010939]
    | 17 => ![3611576685750,96932531980,16477160694,594241875]
    | 18 => ![3509646176862,96852320798,16246908308,603981620]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,104445615236,11934387497,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 62335408, 62286880, 125035038, 125035038, 107859885, 60775506, 60775506, 60775506, 113923387, 60775506, 60775506, 60775506, 113923387, 58437674, 41806058, 96437980, 96437996, 145831568, 177992547],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6471949, 6476934, 3129781, 3129781, 3660527, 6644630, 6644630, 6644630, 3449564, 6644630, 6644630, 6644630, 3449564, 6914331, 9747562, 4114222, 4114222, 2648028, 2140693]⟩,
⟨50956,104657486795,11886963470,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 61943958, 61943958, 124732974, 124732974, 107599314, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58300610, 41690515, 96388836, 96388852, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6512162, 6512162, 3138244, 3138244, 3669593, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6931145, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨50956,104657486795,11886963470,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 61943958, 61943958, 124732974, 124732974, 107599314, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58300610, 41690515, 96388836, 96388852, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6512162, 6512162, 3138244, 3138244, 3669593, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6931145, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552099, 94552099, 152599226, 152599226, 131637785, 74173580, 74173580, 74173580, 139291144, 74173580, 74173580, 74173580, 129133695, 70945123, 51591892, 100922516, 100922532, 147012184, 178800247],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195198, 4195198, 2529340, 2529340, 2959924, 5406540, 5406540, 5406540, 2791748, 5406540, 5406540, 5406540, 3014949, 5663707, 7862761, 3924526, 3924525, 2622440, 2130931]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618595, 98618595, 157054241, 157054241, 135480847, 76339020, 76339020, 76339020, 143357640, 76339020, 76339020, 76339020, 146781748, 72966619, 55781691, 101647322, 101647338, 147517664, 179146063],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021982, 4021982, 2455103, 2455103, 2875476, 5250514, 5250514, 5250514, 2702390, 5250514, 5250514, 5250514, 2627149, 5502682, 7255409, 3893867, 3893866, 2614017, 2126752]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 89461967, 89461967, 153471520, 153471520, 132390258, 74597574, 74597574, 74597574, 129133695, 74597574, 74597574, 74597574, 143511474, 71340933, 51812043, 101064434, 101064449, 147038744, 178818417],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4452456, 4452456, 2514804, 2514804, 2943389, 5372767, 5372767, 5372767, 3014949, 5372767, 5372767, 5372767, 2699010, 5632178, 7828051, 3918523, 3918522, 2621998, 2130712]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480824, 100480824, 159094390, 159094390, 137240756, 77330672, 77330672, 77330672, 145219870, 77330672, 77330672, 77330672, 146945235, 73892351, 59760437, 101979243, 101979258, 147997681, 179474459],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2421106, 2421106, 2836803, 5181874, 5181874, 5181874, 2661469, 5181874, 5181874, 5181874, 2623556, 5428942, 6761732, 3879826, 3879826, 2606018, 2122783]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684445, 96684445, 154935300, 154935300, 133652969, 75309071, 75309071, 75309071, 141423491, 75309071, 75309071, 75309071, 144847598, 72005134, 52181473, 101302582, 101302598, 147083314, 178848909],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103797, 4103797, 2490412, 2490412, 2915642, 5321806, 5321806, 5321806, 2744891, 5321806, 5321806, 5321806, 2669650, 5579270, 7769806, 3908449, 3908448, 2621255, 2130343]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 105941781, 105941781, 182652442, 182652442, 157529761, 84123705, 84123705, 84123705, 157529761, 84123705, 84123705, 84123705, 129133695, 84123705, 54677288, 102670488, 105812019, 147384423, 179054908],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3727263, 3727263, 2084374, 2084374, 2447179, 4747771, 4747771, 4747771, 2447179, 4747771, 4747771, 4747771, 3014949, 4747771, 7406968, 3850586, 3731777, 2616238, 2127853]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340355, 101340355, 160036042, 160036042, 138053059, 77788378, 77788378, 77788378, 146079400, 77788378, 77788378, 77788378, 149503508, 74319632, 133528401, 102132444, 102132459, 156897447, 184141434],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906851, 3906851, 2405415, 2405415, 2818954, 5150192, 5150192, 5150192, 2642582, 5150192, 5150192, 5150192, 2580926, 5394906, 2918379, 3873346, 3873345, 2457715, 2066379]⟩,
⟨0,176785004619,0,0,0,0,0,[250671239, 295012998, 295012998, 295012998, 295012998, 295012998, 180223557, 202924353, 165421187, 202924353, 202924353, 220517977, 220517977, 220517977, 146945235, 202924353, 220517977, 202924353, 146945235, 207561425, 146945235, 149906185, 149906201, 159166137, 187115184],[1445925, 1218572, 1218572, 1218572, 1218572, 1218572, 2113729, 1839373, 2315678, 1839373, 1839373, 1694396, 1694396, 1694396, 2623556, 1839373, 1694396, 1839373, 2623556, 1801162, 2623556, 2574216, 2574215, 2419911, 2030439]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95319519, 95319519, 153963477, 153963477, 132814638, 74836699, 74836699, 74836699, 140536420, 74836699, 74836699, 74836699, 143960527, 71564162, 114566319, 101144472, 101144488, 154609759, 183082109],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4161534, 4161534, 2506606, 2506606, 2934063, 5354502, 5354502, 5354502, 2764384, 5354502, 5354502, 5354502, 2689142, 5614396, 3427195, 3915137, 3915136, 2495837, 2079182]⟩,
⟨44896,96851508104,10500986880,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 92371274, 92371274, 115173298, 115173298, 131549514, 74123842, 74123842, 74123842, 115173298, 74123842, 74123842, 74123842, 115173298, 70898692, 112051131, 100905869, 100905884, 154306313, 182826273],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4305418, 4305418, 3406077, 3406077, 2961863, 5410502, 5410502, 5410502, 3406077, 5410502, 5410502, 5410502, 3406077, 5667405, 3514704, 3925230, 3925229, 2500893, 2082274]⟩,
⟨73618,112341888502,28651007721,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 137512428, 137512428, 146945235, 170456466, 132988208, 100982994, 100982994, 100982994, 189100408, 100982994, 100982994, 100982994, 115173298, 100982994, 63995949, 107177889, 113761056, 148508676, 179824049],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 2830834, 2830834, 2623556, 2231772, 2930249, 3921968, 3921968, 3921968, 2006446, 3921968, 3921968, 3921968, 3406077, 3921968, 6301363, 3684256, 3455212, 2597503, 2118558]⟩]
private theorem success : checkAll pk1_30_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_0_0 lg mn ≤ 106456145370404637 := by decide +kernel
theorem cert : Cert pk1_30_30_0_0 ![5000000000000,1490000000000,0,0] 106456145370404637 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_0_0 106456145370404637 ≤ 108908054742397815 := by decide +kernel
end pk1_30_30_0_0_v

namespace pk1_30_30_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![102783945950,0,0,568210044],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![121686773011,36781935480,0,366540491],
![0,0,0,0],
![327066712991,0,3041863133,0],
![0,0,0,0],
![4236332242,58853509824,0,0],
![1700522066,0,0,1230068586],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7033779865,0,0],
![0,0,0,328090156],
![641767065332,488310312313,6301789106,442485109],
![5790673600102,0,62772270673,1228740389],
![41616449437086,0,0,0],
![0,947492359733,56958008528,0],
![38408058643611,0,16088556970,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030627559,94188042413,25306015197,487251350]
  | some i => match i.val with
    | 1 => ![379917954010,90653507331,15022712717,451680044]
    | 3 => ![375235370931,90653507331,15022712717,457173630]
    | 4 => ![375235370931,90653507331,15022712717,457173630]
    | 5 => ![730001689362,94543813725,15022712717,762114799]
    | 7 => ![1070378940840,86975312055,16108504245,604998720]
    | 9 => ![739738216500,88786368320,17621186552,651675372]
    | 10 => ![1112690840608,86975312055,16108504245,604998720]
    | 12 => ![759521635950,115402925787,15406325307,705268383]
    | 13 => ![825491000850,90639655738,22805219627,581298395]
    | 15 => ![2583261356559,90514563523,19984453217,534754803]
    | 16 => ![2567523990600,190715603830,51464735327,227010939]
    | 17 => ![2033330649690,86975312055,16108504450,604998720]
    | 18 => ![1962407284110,86975312055,16108504245,604998720]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,90652719354,15021704498,127574842,3058623,88188923,4516796,[62364576, 62364576, 62364576, 62364576, 62364576, 62364576, 50525714, 50525714, 115060941, 115060941, 78222006, 55750693, 55750693, 55472204, 78364166, 55750693, 55750693, 55750693, 78364166, 52209707, 38966569, 87962293, 90299032, 145831568, 177983010],[6468952, 6468952, 6468952, 6468952, 6468952, 6468952, 8030859, 8030859, 3409986, 3409986, 5120177, 7259400, 7259400, 7295250, 5110337, 7259400, 7259400, 7259400, 5110337, 7765354, 10470719, 4528250, 4410150, 2648028, 2140808]⟩,
⟨50956,90652719354,15021704498,126002473,3102676,87101988,4571730,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 50134265, 50134265, 115060941, 115060941, 77830557, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 52209707, 38851026, 87906405, 90299032, 145817628, 177983010],[6531101, 6531101, 6531101, 6531101, 6531101, 6531101, 8092577, 8092577, 3409986, 3409986, 5147272, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7765354, 10503302, 4531074, 4410150, 2648334, 2140808]⟩,
⟨50956,90652719354,15021704498,126002473,3102676,87101988,4571730,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 50134265, 50134265, 115060941, 115060941, 77830557, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 52209707, 38851026, 87906405, 90299032, 145817628, 177983010],[6531101, 6531101, 6531101, 6531101, 6531101, 6531101, 8092577, 8092577, 3409986, 3409986, 5147272, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7765354, 10503302, 4531074, 4410150, 2648334, 2140808]⟩,
⟨51339,94543033382,15021697242,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 71199502, 71199502, 115060941, 115060941, 98895794, 55927426, 55927426, 55927426, 99037955, 55927426, 55927426, 55927426, 99037955, 52209707, 45068821, 90299016, 90299032, 146567776, 177983010],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 5643444, 5643444, 3409986, 3409986, 4010257, 7236649, 7236649, 7236649, 4004243, 7236649, 7236649, 7236649, 4004243, 7765354, 9028712, 4410151, 4410150, 2631850, 2140808]⟩,
⟨50434,86974466854,15943790658,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 121976811, 121976811, 105221731, 59289010, 59289010, 59289010, 111339274, 59289010, 59289010, 59289010, 111339274, 55347833, 53467806, 91424189, 91424204, 147581075, 179189445],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 3215463, 3215463, 3752315, 6816118, 6816118, 6816118, 3539471, 6816118, 6816118, 6816118, 3539471, 7311261, 7579720, 4353284, 4353283, 2612961, 2126227]⟩,
⟨53259,88785319803,17620162040,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 72013447, 72013447, 131611728, 131611728, 99709739, 63972236, 63972236, 63972236, 99851899, 63972236, 63972236, 63972236, 99851899, 59719746, 45309072, 91030137, 92991751, 146596762, 178516042],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5578608, 5578608, 2960496, 2960496, 3975827, 6303799, 6303799, 6303799, 3969813, 6303799, 6303799, 6303799, 3969813, 6766426, 8979086, 4373200, 4274059, 2631213, 2134366]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 121976811, 121976811, 105221731, 59289010, 59289010, 59289010, 111339274, 59289010, 59289010, 59289010, 111339274, 55347833, 54511874, 91424189, 91424204, 147707037, 179189445],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 3215463, 3215463, 3752315, 6816118, 6816118, 6816118, 3539471, 6816118, 6816118, 6816118, 3539471, 7311261, 7430594, 4353284, 4353283, 2610862, 2126227]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 73667312, 73667312, 117504332, 117504332, 101363604, 57115080, 57115080, 57115080, 101505764, 57115080, 57115080, 57115080, 101505764, 53318413, 45797241, 90696542, 90696558, 146655657, 178409246],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5446868, 5446868, 3340768, 3340768, 3905868, 7083760, 7083760, 7083760, 3899854, 7083760, 7083760, 7083760, 3899854, 7601058, 8878252, 4390060, 4390059, 2629919, 2135657]⟩,
⟨60565,90638875395,22804156228,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 79182211, 79182211, 164631050, 164631050, 106878503, 76137812, 76137812, 76137812, 107020663, 76137812, 76137812, 76137812, 107020663, 74702501, 47425066, 92053635, 98363806, 146852047, 178690691],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5053713, 5053713, 2328845, 2328845, 3694672, 5264441, 5264441, 5264441, 3689726, 5264441, 5264441, 5264441, 3689726, 5364408, 8569320, 4321472, 4032760, 2625604, 2132255]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116188608, 116188608, 146664382, 146664382, 126518153, 71288851, 71288851, 71288851, 133873859, 71288851, 71288851, 71288851, 133873859, 66549996, 90798960, 95440716, 95440732, 152084908, 182270672],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3377631, 3377631, 2629728, 2629728, 3088228, 5636327, 5636327, 5636327, 2910788, 5636327, 5636327, 5636327, 2910788, 6050770, 4384883, 4156407, 4156406, 2537910, 2088988]⟩,
⟨0,190714818325,0,0,0,0,0,[327800809, 327800809, 327800809, 327800809, 327800809, 250671239, 170456466, 202924353, 146945235, 146945235, 202924353, 146945235, 168751024, 168751024, 250671239, 168751024, 168751024, 168751024, 170456466, 157533471, 90410633, 112845590, 128062786, 152038058, 182238620],[1050459, 1050459, 1050459, 1050459, 1050459, 1445925, 2231772, 1839373, 2623556, 2623556, 1839373, 2623556, 2260191, 2260191, 1445925, 2260191, 2260191, 2260191, 2231772, 2447117, 4404510, 3487063, 3044952, 2538691, 2089376]⟩,
⟨46734,86974466854,13790073252,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 121976811, 121976811, 105221731, 59289010, 59289010, 59289010, 111339274, 59289010, 59289010, 59289010, 111339274, 55347833, 77229134, 91424189, 91424204, 150447771, 179189445],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 3215463, 3215463, 3752315, 6816118, 6816118, 6816118, 3539471, 6816118, 6816118, 6816118, 3539471, 7311261, 5188902, 4353284, 4353283, 2565191, 2126227]⟩,
⟨44896,86974466854,12619706989,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 121976811, 121976811, 105221731, 59289010, 59289010, 59289010, 111339274, 59289010, 59289010, 59289010, 111339274, 55347833, 75479066, 91424189, 91424204, 150236633, 179189445],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 3215463, 3215463, 3752315, 6816118, 6816118, 6816118, 3539471, 6816118, 6816118, 6816118, 3539471, 7311261, 5310039, 4353284, 4353283, 2568709, 2126227]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 91683433, 91683433, 170456466, 129133695, 119379726, 85031569, 85031569, 85031569, 119521886, 85031569, 85031569, 85031569, 119521886, 81930234, 51115033, 93838458, 100955304, 147297224, 178995253],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4340182, 4340182, 2231772, 3014949, 3288225, 4693741, 4693741, 4693741, 3284242, 4693741, 4693741, 4693741, 3284242, 4878312, 7937945, 4231266, 3923139, 2617691, 2128574]⟩]
private theorem success : checkAll pk1_30_30_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_10_0 lg mn ≤ 95721314168533046 := by decide +kernel
theorem cert : Cert pk1_30_30_10_0 ![5000000000000,1490000000000,0,0] 95721314168533046 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_10_0 95721314168533046 ≤ 98067168371389600 := by decide +kernel
end pk1_30_30_10_0_v

namespace pk1_30_30_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,115661311],
![0,0,0,0],
![186496672009,7072518976,3278319253,0],
![0,86424095444,0,0],
![0,0,0,0],
![0,0,0,1509397853],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1106560808,0],
![0,2977738146,0,193665666],
![729768195346,273825213866,68749431413,1715450029],
![5790673600103,210690403643,0,0],
![41616449437086,0,0,0],
![0,948621341870,74102187374,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001845,110919900571,28942583985,396754786]
  | some i => match i.val with
    | 1 => ![379918035609,99763747169,12983544709,451680044]
    | 3 => ![375235373555,99919378389,12948702213,457173642]
    | 4 => ![375235373555,99919378389,12948702213,457173642]
    | 5 => ![1059475219845,96882613815,16262973241,607471537]
    | 7 => ![1229270945606,97554212014,16962410590,576120204]
    | 9 => ![1068396928406,96834046465,16399923670,600550557]
    | 10 => ![1390513511819,97964581339,17282714355,562571435]
    | 12 => ![1083368437106,109493638151,16629736930,590828182]
    | 13 => ![1184513961296,99161312194,20981328195,531950637]
    | 15 => ![4407039337586,98153980982,17430553552,557427644]
    | 16 => ![5188139594246,170184841202,63869857675,290521996]
    | 17 => ![3579021542061,96932524446,16477160780,596647132]
    | 18 => ![3479387722645,96672351097,16246908115,608284067]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99762904992,12982536564,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 73917747, 73917747, 83045662, 83045662, 89350850, 50346275, 50346275, 50346275, 94545667, 50346275, 50346275, 50346275, 94713540, 50197709, 38966569, 87962293, 89241229, 145831568, 177992547],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 5426919, 5426919, 4811929, 4811929, 4458071, 8059150, 8059150, 8059150, 4195523, 8059150, 8059150, 8059150, 4187167, 8082574, 10470719, 4528250, 4463612, 2648028, 2140693]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 73395611, 73395611, 82587849, 82587849, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50097009, 38851026, 87906405, 89205123, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 5468510, 5468510, 4839175, 4839175, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8099031, 10503302, 4531074, 4465437, 2648334, 2140808]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 73395611, 73395611, 82587849, 82587849, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50097009, 38851026, 87906405, 89205123, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 5468510, 5468510, 4839175, 4839175, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8099031, 10503302, 4531074, 4465437, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552116, 94552116, 115173298, 121819684, 107369688, 60499304, 60499304, 60499304, 113612112, 60499304, 60499304, 60499304, 120045605, 59675827, 48752403, 92639585, 92639601, 147012184, 178800247],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195197, 4195197, 3406077, 3219865, 3677583, 6676493, 6676493, 6676493, 3460394, 6676493, 6676493, 6676493, 3269569, 6771493, 8331956, 4291857, 4291857, 2622440, 2130931]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618612, 98618612, 128921779, 128921779, 111212751, 62664745, 62664745, 62664745, 117678608, 62664745, 62664745, 62664745, 124112101, 61697322, 52942202, 93364391, 93364406, 147517664, 179146063],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021981, 4021981, 3020886, 3020886, 3543873, 6438116, 6438116, 6438116, 3335886, 6438116, 6438116, 6438116, 3155639, 6538285, 7654793, 4255225, 4255225, 2614017, 2126752]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 95348338, 95348338, 115173298, 122691978, 108122162, 60923298, 60923298, 60923298, 114408334, 60923298, 60923298, 60923298, 120841827, 60071636, 48972554, 92781503, 92781518, 147038744, 178818417],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4160314, 4160314, 3406077, 3195426, 3651402, 6627580, 6627580, 6627580, 3432692, 6627580, 6627580, 6627580, 3247262, 6725831, 8293819, 4284685, 4284684, 2621998, 2130712]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480842, 100480842, 130961928, 130961928, 112972659, 63656396, 63656396, 63656396, 119540837, 63656396, 63656396, 63656396, 115173298, 62623054, 56920948, 93696312, 93696327, 147997681, 179474459],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943209, 3943209, 2974775, 2974775, 3482642, 6336245, 6336245, 6336245, 3283712, 6336245, 6336245, 6336245, 3406077, 6442399, 7108751, 4238450, 4238449, 2606018, 2122783]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684463, 96684463, 124155758, 124155758, 109384873, 61634795, 61634795, 61634795, 115744459, 61634795, 61634795, 61634795, 122177952, 60735837, 49341984, 92980841, 93019667, 147083314, 178848909],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103796, 4103796, 3154415, 3154415, 3607470, 6545499, 6545499, 6545499, 3390075, 6545499, 6545499, 6545499, 3209828, 6649206, 8229823, 4274610, 4272648, 2621255, 2130343]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 109302485, 109302485, 134044825, 134044825, 133294715, 75107214, 75107214, 75107214, 129133695, 75107214, 75107214, 75107214, 146945235, 73312691, 51837799, 94188057, 97529088, 147384423, 179054908],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3610336, 3610336, 2907031, 2907031, 2923514, 5335778, 5335778, 5335778, 3014949, 5335778, 5335778, 5335778, 2623556, 5475115, 7823991, 4213597, 4068068, 2616238, 2127853]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340372, 101340372, 131903579, 131903579, 113784963, 64114103, 64114103, 64114103, 120400368, 64114103, 64114103, 64114103, 126833861, 63050335, 131355278, 93849513, 93849528, 156977842, 182962845],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906851, 3906851, 2954083, 2954083, 3454380, 6289225, 6289225, 6289225, 3259630, 6289225, 6289225, 6289225, 3079383, 6398505, 2966131, 4230707, 4230706, 2456376, 2080623]⟩,
⟨0,170184048542,0,0,0,0,0,[250671239, 202924353, 250671239, 202924353, 202924353, 250671239, 250671239, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 115173298, 202924353, 146945235, 202924353, 146945235, 194731339, 150629333, 141973144, 141973160, 159303168, 187208932],[1445925, 1839373, 1445925, 1839373, 1839373, 1445925, 1445925, 1839373, 1839373, 1839373, 2231772, 1839373, 1839373, 1839373, 3406077, 1839373, 2623556, 1839373, 2623556, 1938392, 2562165, 2732813, 2732813, 2417627, 2029306]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797392, 95797392, 125831015, 125831015, 108546542, 61162423, 61162423, 61162423, 114857388, 61162423, 61162423, 61162423, 121290881, 60294865, 110923515, 92861541, 92861557, 154512843, 181903519],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141319, 4141319, 3107480, 3107480, 3636637, 6599993, 6599993, 6599993, 3417068, 6599993, 6599993, 6599993, 3234681, 6700078, 3553937, 4280640, 4280639, 2497452, 2093426]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458714, 94458714, 124364438, 124364438, 107281418, 60449567, 60449567, 60449567, 113518710, 60449567, 60449567, 60449567, 119952203, 59629396, 108464999, 92622937, 92622953, 154216234, 181647683],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199918, 4199918, 3148569, 3148569, 3680654, 6682231, 6682231, 6682231, 3463644, 6682231, 6682231, 6682231, 3272186, 6776850, 3639474, 4292699, 4292698, 2502394, 2096518]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 141167312, 141167312, 170967790, 170967790, 170456466, 99755064, 99755064, 99755064, 115173298, 99755064, 99755064, 99755064, 129133695, 96322100, 61156460, 98695458, 105779094, 148508676, 179824049],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 2750521, 2750521, 2225592, 2225592, 2231772, 3973909, 3973909, 3973909, 3406077, 3973909, 3973909, 3973909, 3014949, 4119124, 6600681, 4018731, 3732923, 2597503, 2118558]⟩]
private theorem success : checkAll pk1_30_30_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_12_0 lg mn ≤ 104449975107857453 := by decide +kernel
theorem cert : Cert pk1_30_30_12_0 ![5000000000000,1490000000000,0,0] 104449975107857453 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_12_0 104449975107857453 ≤ 106901884479850631 := by decide +kernel
end pk1_30_30_12_0_v
end
end Band78A1.Early80
