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

section Prof_pk2_29_1_1_0
def pk2_29_1_1_0 : Profile := ⟨HS308, ML623, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_1_1_0_seedTab (i : ℕ) : Mass := ML565.getD i (fun _ => 0)
private theorem pk2_29_1_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_1_0.cutWeight 0) i k = pk2_29_1_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_1_1_0.cutWeight 0) pk2_29_1_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_1_1_0_seedLimit_eq : pk2_29_1_1_0.seedLimit = (8530703262537301825509516609943846403824183281953 / 7141602873798295014810189561717612018600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 0) pk2_29_1_1_0.history pk2_29_1_1_0_seedTab pk2_29_1_1_0_seedRun]; decide +kernel
private def pk2_29_1_1_0_pointTab (i : ℕ) : Mass := ML566.getD i (fun _ => 0)
private theorem pk2_29_1_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_1_0.cutWeight 2) i k = pk2_29_1_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_1_0.cutWeight 2) pk2_29_1_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_1_0_pointLimit_eq : pk2_29_1_1_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 2) (fun _ => pk2_29_1_1_0.initialMass) pk2_29_1_1_0_pointTab pk2_29_1_1_0_pointRun]; decide +kernel
theorem pk2_29_1_1_0_valid : pk2_29_1_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_1_1_0 W194 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_1_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_1_1_0

section Prof_pk2_29_21_0_0
def pk2_29_21_0_0 : Profile := ⟨HS309, ML624, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_21_0_0_seedTab (i : ℕ) : Mass := ML625.getD i (fun _ => 0)
private theorem pk2_29_21_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 0) i k = pk2_29_21_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_seedLimit_eq : pk2_29_21_0_0.seedLimit = (290366313276381523175526018012272198017131435881821 / 260412743820909018866623982193828091633425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0.history pk2_29_21_0_0_seedTab pk2_29_21_0_0_seedRun]; decide +kernel
private def pk2_29_21_0_0_pointTab (i : ℕ) : Mass := ML626.getD i (fun _ => 0)
private theorem pk2_29_21_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 2) i k = pk2_29_21_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 2) pk2_29_21_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_pointLimit_eq : pk2_29_21_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 2) (fun _ => pk2_29_21_0_0.initialMass) pk2_29_21_0_0_pointTab pk2_29_21_0_0_pointRun]; decide +kernel
theorem pk2_29_21_0_0_valid : pk2_29_21_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_21_0_0 W200 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_21_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_21_0_0

section Prof_pk2_29_21_5_0
def pk2_29_21_5_0 : Profile := ⟨HS310, ML627, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_21_5_0_seedTab (i : ℕ) : Mass := ML580.getD i (fun _ => 0)
private theorem pk2_29_21_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 0) i k = pk2_29_21_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_seedLimit_eq : pk2_29_21_5_0.seedLimit = (1029096430883610821794634233672150824514064221399 / 1003412829136623398846190181976207714775 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0.history pk2_29_21_5_0_seedTab pk2_29_21_5_0_seedRun]; decide +kernel
private def pk2_29_21_5_0_pointTab (i : ℕ) : Mass := ML581.getD i (fun _ => 0)
private theorem pk2_29_21_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 2) i k = pk2_29_21_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 2) pk2_29_21_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_pointLimit_eq : pk2_29_21_5_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 2) (fun _ => pk2_29_21_5_0.initialMass) pk2_29_21_5_0_pointTab pk2_29_21_5_0_pointRun]; decide +kernel
theorem pk2_29_21_5_0_valid : pk2_29_21_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_21_5_0 W185 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_21_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_21_5_0

section Prof_pk2_29_24_0_0
def pk2_29_24_0_0 : Profile := ⟨HS311, ML628, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_24_0_0_seedTab (i : ℕ) : Mass := ML583.getD i (fun _ => 0)
private theorem pk2_29_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 0) i k = pk2_29_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_seedLimit_eq : pk2_29_24_0_0.seedLimit = (7140688016974000003563829558439700259034504539 / 6072458146909636813199829890931871800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0.history pk2_29_24_0_0_seedTab pk2_29_24_0_0_seedRun]; decide +kernel
private def pk2_29_24_0_0_pointTab (i : ℕ) : Mass := ML584.getD i (fun _ => 0)
private theorem pk2_29_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 2) i k = pk2_29_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 2) pk2_29_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_pointLimit_eq : pk2_29_24_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 2) (fun _ => pk2_29_24_0_0.initialMass) pk2_29_24_0_0_pointTab pk2_29_24_0_0_pointRun]; decide +kernel
theorem pk2_29_24_0_0_valid : pk2_29_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_0_0 W201 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_0_0

section Prof_pk2_29_24_16_0
def pk2_29_24_16_0 : Profile := ⟨HS312, ML629, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_29_24_16_0_seedTab (i : ℕ) : Mass := ML630.getD i (fun _ => 0)
private theorem pk2_29_24_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 0) i k = pk2_29_24_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_seedLimit_eq : pk2_29_24_16_0.seedLimit = (7116841140064107093559033894917247305513864139 / 6072458146909636813199829890931871800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0.history pk2_29_24_16_0_seedTab pk2_29_24_16_0_seedRun]; decide +kernel
private def pk2_29_24_16_0_pointTab (i : ℕ) : Mass := ML631.getD i (fun _ => 0)
private theorem pk2_29_24_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 2) i k = pk2_29_24_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 2) pk2_29_24_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_pointLimit_eq : pk2_29_24_16_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 2) (fun _ => pk2_29_24_16_0.initialMass) pk2_29_24_16_0_pointTab pk2_29_24_16_0_pointRun]; decide +kernel
theorem pk2_29_24_16_0_valid : pk2_29_24_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_16_0 W202 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_16_0

section Prof_pk2_29_24_24_0
def pk2_29_24_24_0 : Profile := ⟨HS313, ML632, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_29_24_24_0_seedTab (i : ℕ) : Mass := ML586.getD i (fun _ => 0)
private theorem pk2_29_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 0) i k = pk2_29_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_seedLimit_eq : pk2_29_24_24_0.seedLimit = (5815321536543590748874294193279055217389748448137 / 5081080200171869395464555935136793559400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0.history pk2_29_24_24_0_seedTab pk2_29_24_24_0_seedRun]; decide +kernel
private def pk2_29_24_24_0_pointTab (i : ℕ) : Mass := ML587.getD i (fun _ => 0)
private theorem pk2_29_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 2) i k = pk2_29_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 2) pk2_29_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_pointLimit_eq : pk2_29_24_24_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 2) (fun _ => pk2_29_24_24_0.initialMass) pk2_29_24_24_0_pointTab pk2_29_24_24_0_pointRun]; decide +kernel
theorem pk2_29_24_24_0_valid : pk2_29_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_24_0 W203 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_24_0

section Prof_pk2_29_24_8_0
def pk2_29_24_8_0 : Profile := ⟨HS314, ML633, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_24_8_0_seedTab (i : ℕ) : Mass := ML589.getD i (fun _ => 0)
private theorem pk2_29_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 0) i k = pk2_29_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_seedLimit_eq : pk2_29_24_8_0.seedLimit = (5835275217766483445031672159077560750810281201337 / 5081080200171869395464555935136793559400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0.history pk2_29_24_8_0_seedTab pk2_29_24_8_0_seedRun]; decide +kernel
private def pk2_29_24_8_0_pointTab (i : ℕ) : Mass := ML590.getD i (fun _ => 0)
private theorem pk2_29_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 2) i k = pk2_29_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 2) pk2_29_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_pointLimit_eq : pk2_29_24_8_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 2) (fun _ => pk2_29_24_8_0.initialMass) pk2_29_24_8_0_pointTab pk2_29_24_8_0_pointRun]; decide +kernel
theorem pk2_29_24_8_0_valid : pk2_29_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_8_0 W204 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_8_0

section Prof_pk2_29_25_0_0
def pk2_29_25_0_0 : Profile := ⟨HS315, ML634, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_25_0_0_seedTab (i : ℕ) : Mass := ML583.getD i (fun _ => 0)
private theorem pk2_29_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 0) i k = pk2_29_25_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_seedLimit_eq : pk2_29_25_0_0.seedLimit = (7088307333056413703352829364990995825072525339 / 6072458146909636813199829890931871800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0.history pk2_29_25_0_0_seedTab pk2_29_25_0_0_seedRun]; decide +kernel
private def pk2_29_25_0_0_pointTab (i : ℕ) : Mass := ML584.getD i (fun _ => 0)
private theorem pk2_29_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 2) i k = pk2_29_25_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 2) pk2_29_25_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_pointLimit_eq : pk2_29_25_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 2) (fun _ => pk2_29_25_0_0.initialMass) pk2_29_25_0_0_pointTab pk2_29_25_0_0_pointRun]; decide +kernel
theorem pk2_29_25_0_0_valid : pk2_29_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_0_0 W201 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_0_0

section Prof_pk2_29_25_16_0
def pk2_29_25_16_0 : Profile := ⟨HS316, ML635, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_29_25_16_0_seedTab (i : ℕ) : Mass := ML630.getD i (fun _ => 0)
private theorem pk2_29_25_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 0) i k = pk2_29_25_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_seedLimit_eq : pk2_29_25_16_0.seedLimit = (7064460456146520793348033701468542871551884939 / 6072458146909636813199829890931871800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0.history pk2_29_25_16_0_seedTab pk2_29_25_16_0_seedRun]; decide +kernel
private def pk2_29_25_16_0_pointTab (i : ℕ) : Mass := ML631.getD i (fun _ => 0)
private theorem pk2_29_25_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 2) i k = pk2_29_25_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 2) pk2_29_25_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_pointLimit_eq : pk2_29_25_16_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 2) (fun _ => pk2_29_25_16_0.initialMass) pk2_29_25_16_0_pointTab pk2_29_25_16_0_pointRun]; decide +kernel
theorem pk2_29_25_16_0_valid : pk2_29_25_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_16_0 W202 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_16_0

section Prof_pk2_29_25_1_0
def pk2_29_25_1_0 : Profile := ⟨HS317, ML634, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_25_1_0_seedTab (i : ℕ) : Mass := ML583.getD i (fun _ => 0)
private theorem pk2_29_25_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 0) i k = pk2_29_25_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_seedLimit_eq : pk2_29_25_1_0.seedLimit = (7088307333056413703352829364990995825072525339 / 6072458146909636813199829890931871800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0.history pk2_29_25_1_0_seedTab pk2_29_25_1_0_seedRun]; decide +kernel
private def pk2_29_25_1_0_pointTab (i : ℕ) : Mass := ML584.getD i (fun _ => 0)
private theorem pk2_29_25_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 2) i k = pk2_29_25_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 2) pk2_29_25_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_pointLimit_eq : pk2_29_25_1_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 2) (fun _ => pk2_29_25_1_0.initialMass) pk2_29_25_1_0_pointTab pk2_29_25_1_0_pointRun]; decide +kernel
theorem pk2_29_25_1_0_valid : pk2_29_25_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_1_0 W201 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_1_0

section Prof_pk2_29_25_24_0
def pk2_29_25_24_0 : Profile := ⟨HS318, ML636, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_29_25_24_0_seedTab (i : ℕ) : Mass := ML586.getD i (fun _ => 0)
private theorem pk2_29_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 0) i k = pk2_29_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_seedLimit_eq : pk2_29_25_24_0.seedLimit = (5771492423277399413093703079797697603806803374537 / 5081080200171869395464555935136793559400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0.history pk2_29_25_24_0_seedTab pk2_29_25_24_0_seedRun]; decide +kernel
private def pk2_29_25_24_0_pointTab (i : ℕ) : Mass := ML587.getD i (fun _ => 0)
private theorem pk2_29_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 2) i k = pk2_29_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 2) pk2_29_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_pointLimit_eq : pk2_29_25_24_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 2) (fun _ => pk2_29_25_24_0.initialMass) pk2_29_25_24_0_pointTab pk2_29_25_24_0_pointRun]; decide +kernel
theorem pk2_29_25_24_0_valid : pk2_29_25_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_24_0 W203 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_24_0

section Prof_pk2_29_25_25_0
def pk2_29_25_25_0 : Profile := ⟨HS319, ML636, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_29_25_25_0_seedTab (i : ℕ) : Mass := ML586.getD i (fun _ => 0)
private theorem pk2_29_25_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 0) i k = pk2_29_25_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_seedLimit_eq : pk2_29_25_25_0.seedLimit = (5771492423277399413093703079797697603806803374537 / 5081080200171869395464555935136793559400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0.history pk2_29_25_25_0_seedTab pk2_29_25_25_0_seedRun]; decide +kernel
private def pk2_29_25_25_0_pointTab (i : ℕ) : Mass := ML587.getD i (fun _ => 0)
private theorem pk2_29_25_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 2) i k = pk2_29_25_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 2) pk2_29_25_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_pointLimit_eq : pk2_29_25_25_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 2) (fun _ => pk2_29_25_25_0.initialMass) pk2_29_25_25_0_pointTab pk2_29_25_25_0_pointRun]; decide +kernel
theorem pk2_29_25_25_0_valid : pk2_29_25_25_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_25_0 W203 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_25_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_25_0

section Prof_pk2_29_25_8_0
def pk2_29_25_8_0 : Profile := ⟨HS320, ML637, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_25_8_0_seedTab (i : ℕ) : Mass := ML589.getD i (fun _ => 0)
private theorem pk2_29_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 0) i k = pk2_29_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_seedLimit_eq : pk2_29_25_8_0.seedLimit = (5791446104500292109251081045596203137227336127737 / 5081080200171869395464555935136793559400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0.history pk2_29_25_8_0_seedTab pk2_29_25_8_0_seedRun]; decide +kernel
private def pk2_29_25_8_0_pointTab (i : ℕ) : Mass := ML590.getD i (fun _ => 0)
private theorem pk2_29_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 2) i k = pk2_29_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 2) pk2_29_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_pointLimit_eq : pk2_29_25_8_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 2) (fun _ => pk2_29_25_8_0.initialMass) pk2_29_25_8_0_pointTab pk2_29_25_8_0_pointRun]; decide +kernel
theorem pk2_29_25_8_0_valid : pk2_29_25_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_8_0 W204 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_8_0

section Prof_pk2_29_28_12_0
def pk2_29_28_12_0 : Profile := ⟨HS321, ML638, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_28_12_0_seedTab (i : ℕ) : Mass := ML592.getD i (fun _ => 0)
private theorem pk2_29_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 0) i k = pk2_29_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_seedLimit_eq : pk2_29_28_12_0.seedLimit = (701900085693806714747354447796514464342525111221 / 713904308153292347431943287358672070975 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0.history pk2_29_28_12_0_seedTab pk2_29_28_12_0_seedRun]; decide +kernel
private def pk2_29_28_12_0_pointTab (i : ℕ) : Mass := ML593.getD i (fun _ => 0)
private theorem pk2_29_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 2) i k = pk2_29_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 2) pk2_29_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_pointLimit_eq : pk2_29_28_12_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 2) (fun _ => pk2_29_28_12_0.initialMass) pk2_29_28_12_0_pointTab pk2_29_28_12_0_pointRun]; decide +kernel
theorem pk2_29_28_12_0_valid : pk2_29_28_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_12_0 W189 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_12_0

section Prof_pk2_29_28_4_0
def pk2_29_28_4_0 : Profile := ⟨HS322, ML639, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_28_4_0_seedTab (i : ℕ) : Mass := ML640.getD i (fun _ => 0)
private theorem pk2_29_28_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 0) i k = pk2_29_28_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_seedLimit_eq : pk2_29_28_4_0.seedLimit = (862296389862782279056681633537703905209539537 / 853195356375738726101448233029643325 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0.history pk2_29_28_4_0_seedTab pk2_29_28_4_0_seedRun]; decide +kernel
private def pk2_29_28_4_0_pointTab (i : ℕ) : Mass := ML641.getD i (fun _ => 0)
private theorem pk2_29_28_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 2) i k = pk2_29_28_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 2) pk2_29_28_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_pointLimit_eq : pk2_29_28_4_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 2) (fun _ => pk2_29_28_4_0.initialMass) pk2_29_28_4_0_pointTab pk2_29_28_4_0_pointRun]; decide +kernel
theorem pk2_29_28_4_0_valid : pk2_29_28_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_4_0 W205 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_4_0

section Prof_pk2_29_28_8_0
def pk2_29_28_8_0 : Profile := ⟨HS323, ML642, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_28_8_0_seedTab (i : ℕ) : Mass := ML643.getD i (fun _ => 0)
private theorem pk2_29_28_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 0) i k = pk2_29_28_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_seedLimit_eq : pk2_29_28_8_0.seedLimit = (198730882456569024973620233921605377060658085406959 / 185277459399966844168808297838187136766825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0.history pk2_29_28_8_0_seedTab pk2_29_28_8_0_seedRun]; decide +kernel
private def pk2_29_28_8_0_pointTab (i : ℕ) : Mass := ML644.getD i (fun _ => 0)
private theorem pk2_29_28_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 2) i k = pk2_29_28_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 2) pk2_29_28_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_pointLimit_eq : pk2_29_28_8_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 2) (fun _ => pk2_29_28_8_0.initialMass) pk2_29_28_8_0_pointTab pk2_29_28_8_0_pointRun]; decide +kernel
theorem pk2_29_28_8_0_valid : pk2_29_28_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_8_0 W206 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_8_0

section Prof_pk2_29_29_0_0
def pk2_29_29_0_0 : Profile := ⟨HS324, ML645, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_29_0_0_seedTab (i : ℕ) : Mass := ML646.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 0) i k = pk2_29_29_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_seedLimit_eq : pk2_29_29_0_0.seedLimit = (241680812971206803835863745104182883523294153923 / 221427250397266227969395612891763193275 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0.history pk2_29_29_0_0_seedTab pk2_29_29_0_0_seedRun]; decide +kernel
private def pk2_29_29_0_0_pointTab (i : ℕ) : Mass := ML647.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 2) i k = pk2_29_29_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 2) pk2_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_pointLimit_eq : pk2_29_29_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 2) (fun _ => pk2_29_29_0_0.initialMass) pk2_29_29_0_0_pointTab pk2_29_29_0_0_pointRun]; decide +kernel
theorem pk2_29_29_0_0_valid : pk2_29_29_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_0_0 W207 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_0_0

section Prof_pk2_29_29_12_0
def pk2_29_29_12_0 : Profile := ⟨HS325, ML648, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_29_12_0_seedTab (i : ℕ) : Mass := ML592.getD i (fun _ => 0)
private theorem pk2_29_29_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 0) i k = pk2_29_29_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_seedLimit_eq : pk2_29_29_12_0.seedLimit = (695741987110317671542777961188582651143930735821 / 713904308153292347431943287358672070975 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0.history pk2_29_29_12_0_seedTab pk2_29_29_12_0_seedRun]; decide +kernel
private def pk2_29_29_12_0_pointTab (i : ℕ) : Mass := ML593.getD i (fun _ => 0)
private theorem pk2_29_29_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 2) i k = pk2_29_29_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 2) pk2_29_29_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_pointLimit_eq : pk2_29_29_12_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 2) (fun _ => pk2_29_29_12_0.initialMass) pk2_29_29_12_0_pointTab pk2_29_29_12_0_pointRun]; decide +kernel
theorem pk2_29_29_12_0_valid : pk2_29_29_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_12_0 W189 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_12_0

section Prof_pk2_29_29_13_0
def pk2_29_29_13_0 : Profile := ⟨HS326, ML648, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_29_13_0_seedTab (i : ℕ) : Mass := ML592.getD i (fun _ => 0)
private theorem pk2_29_29_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 0) i k = pk2_29_29_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_seedLimit_eq : pk2_29_29_13_0.seedLimit = (695741987110317671542777961188582651143930735821 / 713904308153292347431943287358672070975 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0.history pk2_29_29_13_0_seedTab pk2_29_29_13_0_seedRun]; decide +kernel
private def pk2_29_29_13_0_pointTab (i : ℕ) : Mass := ML593.getD i (fun _ => 0)
private theorem pk2_29_29_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 2) i k = pk2_29_29_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 2) pk2_29_29_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_pointLimit_eq : pk2_29_29_13_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 2) (fun _ => pk2_29_29_13_0.initialMass) pk2_29_29_13_0_pointTab pk2_29_29_13_0_pointRun]; decide +kernel
theorem pk2_29_29_13_0_valid : pk2_29_29_13_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_13_0 W189 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_13_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_13_0

section Prof_pk2_29_29_16_0
def pk2_29_29_16_0 : Profile := ⟨HS327, ML649, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_29_29_16_0_seedTab (i : ℕ) : Mass := ML650.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 0) i k = pk2_29_29_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_seedLimit_eq : pk2_29_29_16_0.seedLimit = (240811255988355157409229618577160910012981108473 / 221427250397266227969395612891763193275 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0.history pk2_29_29_16_0_seedTab pk2_29_29_16_0_seedRun]; decide +kernel
private def pk2_29_29_16_0_pointTab (i : ℕ) : Mass := ML651.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 2) i k = pk2_29_29_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 2) pk2_29_29_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_pointLimit_eq : pk2_29_29_16_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 2) (fun _ => pk2_29_29_16_0.initialMass) pk2_29_29_16_0_pointTab pk2_29_29_16_0_pointRun]; decide +kernel
theorem pk2_29_29_16_0_valid : pk2_29_29_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_16_0 W208 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_16_0

section Prof_pk2_29_29_17_0
def pk2_29_29_17_0 : Profile := ⟨HS328, ML649, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_29_29_17_0_seedTab (i : ℕ) : Mass := ML650.getD i (fun _ => 0)
private theorem pk2_29_29_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 0) i k = pk2_29_29_17_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_seedLimit_eq : pk2_29_29_17_0.seedLimit = (240811255988355157409229618577160910012981108473 / 221427250397266227969395612891763193275 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0.history pk2_29_29_17_0_seedTab pk2_29_29_17_0_seedRun]; decide +kernel
private def pk2_29_29_17_0_pointTab (i : ℕ) : Mass := ML651.getD i (fun _ => 0)
private theorem pk2_29_29_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 2) i k = pk2_29_29_17_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 2) pk2_29_29_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_pointLimit_eq : pk2_29_29_17_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 2) (fun _ => pk2_29_29_17_0.initialMass) pk2_29_29_17_0_pointTab pk2_29_29_17_0_pointRun]; decide +kernel
theorem pk2_29_29_17_0_valid : pk2_29_29_17_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_17_0 W208 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_17_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_17_0

section Prof_pk2_29_29_1_0
def pk2_29_29_1_0 : Profile := ⟨HS329, ML645, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_29_1_0_seedTab (i : ℕ) : Mass := ML646.getD i (fun _ => 0)
private theorem pk2_29_29_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 0) i k = pk2_29_29_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_seedLimit_eq : pk2_29_29_1_0.seedLimit = (241680812971206803835863745104182883523294153923 / 221427250397266227969395612891763193275 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0.history pk2_29_29_1_0_seedTab pk2_29_29_1_0_seedRun]; decide +kernel
private def pk2_29_29_1_0_pointTab (i : ℕ) : Mass := ML647.getD i (fun _ => 0)
private theorem pk2_29_29_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 2) i k = pk2_29_29_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 2) pk2_29_29_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_pointLimit_eq : pk2_29_29_1_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 2) (fun _ => pk2_29_29_1_0.initialMass) pk2_29_29_1_0_pointTab pk2_29_29_1_0_pointRun]; decide +kernel
theorem pk2_29_29_1_0_valid : pk2_29_29_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_1_0 W207 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_1_0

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

section Prof_pk2_29_29_20_0
def pk2_29_29_20_0 : Profile := ⟨HS330, ML652, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_29_29_20_0_seedTab (i : ℕ) : Mass := ML653.getD i (fun _ => 0)
private theorem pk2_29_29_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_20_0.cutWeight 0) i k = pk2_29_29_20_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_20_0.cutWeight 0) pk2_29_29_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_20_0_seedLimit_eq : pk2_29_29_20_0.seedLimit = (851586229438053339353225815052157886954226387 / 853195356375738726101448233029643325 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 0) pk2_29_29_20_0.history pk2_29_29_20_0_seedTab pk2_29_29_20_0_seedRun]; decide +kernel
private def pk2_29_29_20_0_pointTab (i : ℕ) : Mass := ML654.getD i (fun _ => 0)
private theorem pk2_29_29_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_20_0.cutWeight 2) i k = pk2_29_29_20_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_20_0.cutWeight 2) pk2_29_29_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_20_0_pointLimit_eq : pk2_29_29_20_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 2) (fun _ => pk2_29_29_20_0.initialMass) pk2_29_29_20_0_pointTab pk2_29_29_20_0_pointRun]; decide +kernel
theorem pk2_29_29_20_0_valid : pk2_29_29_20_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_20_0 W209 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_20_0

section Prof_pk2_29_29_21_0
def pk2_29_29_21_0 : Profile := ⟨HS331, ML652, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_29_29_21_0_seedTab (i : ℕ) : Mass := ML653.getD i (fun _ => 0)
private theorem pk2_29_29_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 0) i k = pk2_29_29_21_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_seedLimit_eq : pk2_29_29_21_0.seedLimit = (851586229438053339353225815052157886954226387 / 853195356375738726101448233029643325 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0.history pk2_29_29_21_0_seedTab pk2_29_29_21_0_seedRun]; decide +kernel
private def pk2_29_29_21_0_pointTab (i : ℕ) : Mass := ML654.getD i (fun _ => 0)
private theorem pk2_29_29_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 2) i k = pk2_29_29_21_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 2) pk2_29_29_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_pointLimit_eq : pk2_29_29_21_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 2) (fun _ => pk2_29_29_21_0.initialMass) pk2_29_29_21_0_pointTab pk2_29_29_21_0_pointRun]; decide +kernel
theorem pk2_29_29_21_0_valid : pk2_29_29_21_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_21_0 W209 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_21_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_21_0

section Prof_pk2_29_29_24_0
def pk2_29_29_24_0 : Profile := ⟨HS332, ML655, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_29_29_24_0_seedTab (i : ℕ) : Mass := ML595.getD i (fun _ => 0)
private theorem pk2_29_29_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 0) i k = pk2_29_29_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_seedLimit_eq : pk2_29_29_24_0.seedLimit = (196405094700656814817319048877315261919615344576809 / 185277459399966844168808297838187136766825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0.history pk2_29_29_24_0_seedTab pk2_29_29_24_0_seedRun]; decide +kernel
private def pk2_29_29_24_0_pointTab (i : ℕ) : Mass := ML596.getD i (fun _ => 0)
private theorem pk2_29_29_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 2) i k = pk2_29_29_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 2) pk2_29_29_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_pointLimit_eq : pk2_29_29_24_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 2) (fun _ => pk2_29_29_24_0.initialMass) pk2_29_29_24_0_pointTab pk2_29_29_24_0_pointRun]; decide +kernel
theorem pk2_29_29_24_0_valid : pk2_29_29_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_24_0 W210 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_24_0

section Prof_pk2_29_29_25_0
def pk2_29_29_25_0 : Profile := ⟨HS333, ML655, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_29_29_25_0_seedTab (i : ℕ) : Mass := ML595.getD i (fun _ => 0)
private theorem pk2_29_29_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 0) i k = pk2_29_29_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_seedLimit_eq : pk2_29_29_25_0.seedLimit = (196405094700656814817319048877315261919615344576809 / 185277459399966844168808297838187136766825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0.history pk2_29_29_25_0_seedTab pk2_29_29_25_0_seedRun]; decide +kernel
private def pk2_29_29_25_0_pointTab (i : ℕ) : Mass := ML596.getD i (fun _ => 0)
private theorem pk2_29_29_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 2) i k = pk2_29_29_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 2) pk2_29_29_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_pointLimit_eq : pk2_29_29_25_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 2) (fun _ => pk2_29_29_25_0.initialMass) pk2_29_29_25_0_pointTab pk2_29_29_25_0_pointRun]; decide +kernel
theorem pk2_29_29_25_0_valid : pk2_29_29_25_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_25_0 W210 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_25_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_25_0

section Prof_pk2_29_29_28_0
def pk2_29_29_28_0 : Profile := ⟨HS334, ML656, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_29_29_28_0_seedTab (i : ℕ) : Mass := ML598.getD i (fun _ => 0)
private theorem pk2_29_29_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 0) i k = pk2_29_29_28_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_seedLimit_eq : pk2_29_29_28_0.seedLimit = (692938445653117545540506971630103150667837269771 / 713904308153292347431943287358672070975 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0.history pk2_29_29_28_0_seedTab pk2_29_29_28_0_seedRun]; decide +kernel
private def pk2_29_29_28_0_pointTab (i : ℕ) : Mass := ML599.getD i (fun _ => 0)
private theorem pk2_29_29_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 2) i k = pk2_29_29_28_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 2) pk2_29_29_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_pointLimit_eq : pk2_29_29_28_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 2) (fun _ => pk2_29_29_28_0.initialMass) pk2_29_29_28_0_pointTab pk2_29_29_28_0_pointRun]; decide +kernel
theorem pk2_29_29_28_0_valid : pk2_29_29_28_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_28_0 W191 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_28_0

section Prof_pk2_29_29_29_0
def pk2_29_29_29_0 : Profile := ⟨HS335, ML656, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_29_29_29_0_seedTab (i : ℕ) : Mass := ML598.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 0) i k = pk2_29_29_29_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_seedLimit_eq : pk2_29_29_29_0.seedLimit = (692938445653117545540506971630103150667837269771 / 713904308153292347431943287358672070975 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0.history pk2_29_29_29_0_seedTab pk2_29_29_29_0_seedRun]; decide +kernel
private def pk2_29_29_29_0_pointTab (i : ℕ) : Mass := ML599.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 2) i k = pk2_29_29_29_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 2) pk2_29_29_29_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_pointLimit_eq : pk2_29_29_29_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 2) (fun _ => pk2_29_29_29_0.initialMass) pk2_29_29_29_0_pointTab pk2_29_29_29_0_pointRun]; decide +kernel
theorem pk2_29_29_29_0_valid : pk2_29_29_29_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_29_0 W191 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_29_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_29_0

section Prof_pk2_29_29_4_0
def pk2_29_29_4_0 : Profile := ⟨HS336, ML657, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_29_4_0_seedTab (i : ℕ) : Mass := ML640.getD i (fun _ => 0)
private theorem pk2_29_29_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 0) i k = pk2_29_29_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_seedLimit_eq : pk2_29_29_4_0.seedLimit = (854936774497625113846699202760691251548115737 / 853195356375738726101448233029643325 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0.history pk2_29_29_4_0_seedTab pk2_29_29_4_0_seedRun]; decide +kernel
private def pk2_29_29_4_0_pointTab (i : ℕ) : Mass := ML641.getD i (fun _ => 0)
private theorem pk2_29_29_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 2) i k = pk2_29_29_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 2) pk2_29_29_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_pointLimit_eq : pk2_29_29_4_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 2) (fun _ => pk2_29_29_4_0.initialMass) pk2_29_29_4_0_pointTab pk2_29_29_4_0_pointRun]; decide +kernel
theorem pk2_29_29_4_0_valid : pk2_29_29_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_4_0 W205 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_4_0

section Prof_pk2_29_29_5_0
def pk2_29_29_5_0 : Profile := ⟨HS337, ML657, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_29_5_0_seedTab (i : ℕ) : Mass := ML640.getD i (fun _ => 0)
private theorem pk2_29_29_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 0) i k = pk2_29_29_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_seedLimit_eq : pk2_29_29_5_0.seedLimit = (854936774497625113846699202760691251548115737 / 853195356375738726101448233029643325 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0.history pk2_29_29_5_0_seedTab pk2_29_29_5_0_seedRun]; decide +kernel
private def pk2_29_29_5_0_pointTab (i : ℕ) : Mass := ML641.getD i (fun _ => 0)
private theorem pk2_29_29_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 2) i k = pk2_29_29_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 2) pk2_29_29_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_pointLimit_eq : pk2_29_29_5_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 2) (fun _ => pk2_29_29_5_0.initialMass) pk2_29_29_5_0_pointTab pk2_29_29_5_0_pointRun]; decide +kernel
theorem pk2_29_29_5_0_valid : pk2_29_29_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_5_0 W205 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_5_0

section Prof_pk2_29_29_8_0
def pk2_29_29_8_0 : Profile := ⟨HS338, ML658, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_29_8_0_seedTab (i : ℕ) : Mass := ML643.getD i (fun _ => 0)
private theorem pk2_29_29_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 0) i k = pk2_29_29_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_seedLimit_eq : pk2_29_29_8_0.seedLimit = (197132689467322637373963366997717853757387111899159 / 185277459399966844168808297838187136766825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0.history pk2_29_29_8_0_seedTab pk2_29_29_8_0_seedRun]; decide +kernel
private def pk2_29_29_8_0_pointTab (i : ℕ) : Mass := ML644.getD i (fun _ => 0)
private theorem pk2_29_29_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 2) i k = pk2_29_29_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 2) pk2_29_29_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_pointLimit_eq : pk2_29_29_8_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 2) (fun _ => pk2_29_29_8_0.initialMass) pk2_29_29_8_0_pointTab pk2_29_29_8_0_pointRun]; decide +kernel
theorem pk2_29_29_8_0_valid : pk2_29_29_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_8_0 W211 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_8_0

section Prof_pk2_29_29_9_0
def pk2_29_29_9_0 : Profile := ⟨HS339, ML658, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_29_29_9_0_seedTab (i : ℕ) : Mass := ML643.getD i (fun _ => 0)
private theorem pk2_29_29_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 0) i k = pk2_29_29_9_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_seedLimit_eq : pk2_29_29_9_0.seedLimit = (197132689467322637373963366997717853757387111899159 / 185277459399966844168808297838187136766825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0.history pk2_29_29_9_0_seedTab pk2_29_29_9_0_seedRun]; decide +kernel
private def pk2_29_29_9_0_pointTab (i : ℕ) : Mass := ML644.getD i (fun _ => 0)
private theorem pk2_29_29_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 2) i k = pk2_29_29_9_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 2) pk2_29_29_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_pointLimit_eq : pk2_29_29_9_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 2) (fun _ => pk2_29_29_9_0.initialMass) pk2_29_29_9_0_pointTab pk2_29_29_9_0_pointRun]; decide +kernel
theorem pk2_29_29_9_0_valid : pk2_29_29_9_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_9_0 W211 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_9_0

section Prof_pk2_29_4_0_0
def pk2_29_4_0_0 : Profile := ⟨HS340, ML659, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_4_0_0_seedTab (i : ℕ) : Mass := ML660.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 0) i k = pk2_29_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_seedLimit_eq : pk2_29_4_0_0.seedLimit = (293567044627229641879771107764096987076609769500871 / 260412743820909018866623982193828091633425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0.history pk2_29_4_0_0_seedTab pk2_29_4_0_0_seedRun]; decide +kernel
private def pk2_29_4_0_0_pointTab (i : ℕ) : Mass := ML661.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 2) i k = pk2_29_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 2) pk2_29_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_pointLimit_eq : pk2_29_4_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 2) (fun _ => pk2_29_4_0_0.initialMass) pk2_29_4_0_0_pointTab pk2_29_4_0_0_pointRun]; decide +kernel
theorem pk2_29_4_0_0_valid : pk2_29_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_4_0_0 W212 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_4_0_0

section Prof_pk2_29_4_4_0
def pk2_29_4_4_0 : Profile := ⟨HS341, ML662, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_4_4_0_seedTab (i : ℕ) : Mass := ML663.getD i (fun _ => 0)
private theorem pk2_29_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 0) i k = pk2_29_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_seedLimit_eq : pk2_29_4_4_0.seedLimit = (1041429371479903281145050922316590492859809255549 / 1003412829136623398846190181976207714775 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0.history pk2_29_4_4_0_seedTab pk2_29_4_4_0_seedRun]; decide +kernel
private def pk2_29_4_4_0_pointTab (i : ℕ) : Mass := ML664.getD i (fun _ => 0)
private theorem pk2_29_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 2) i k = pk2_29_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 2) pk2_29_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_pointLimit_eq : pk2_29_4_4_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 2) (fun _ => pk2_29_4_4_0.initialMass) pk2_29_4_4_0_pointTab pk2_29_4_4_0_pointRun]; decide +kernel
theorem pk2_29_4_4_0_valid : pk2_29_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_4_4_0 W213 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_4_4_0

section Prof_pk2_29_5_0_0
def pk2_29_5_0_0 : Profile := ⟨HS342, ML665, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_5_0_0_seedTab (i : ℕ) : Mass := ML660.getD i (fun _ => 0)
private theorem pk2_29_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 0) i k = pk2_29_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_seedLimit_eq : pk2_29_5_0_0.seedLimit = (291320738882144134653932665824636028812552976922671 / 260412743820909018866623982193828091633425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0.history pk2_29_5_0_0_seedTab pk2_29_5_0_0_seedRun]; decide +kernel
private def pk2_29_5_0_0_pointTab (i : ℕ) : Mass := ML661.getD i (fun _ => 0)
private theorem pk2_29_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 2) i k = pk2_29_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 2) pk2_29_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_pointLimit_eq : pk2_29_5_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 2) (fun _ => pk2_29_5_0_0.initialMass) pk2_29_5_0_0_pointTab pk2_29_5_0_0_pointRun]; decide +kernel
theorem pk2_29_5_0_0_valid : pk2_29_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_5_0_0 W214 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_5_0_0

section Prof_pk2_29_5_4_0
def pk2_29_5_4_0 : Profile := ⟨HS343, ML666, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_5_4_0_seedTab (i : ℕ) : Mass := ML663.getD i (fun _ => 0)
private theorem pk2_29_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 0) i k = pk2_29_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_seedLimit_eq : pk2_29_5_4_0.seedLimit = (1032773988606889199357514021193513915779792132949 / 1003412829136623398846190181976207714775 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0.history pk2_29_5_4_0_seedTab pk2_29_5_4_0_seedRun]; decide +kernel
private def pk2_29_5_4_0_pointTab (i : ℕ) : Mass := ML664.getD i (fun _ => 0)
private theorem pk2_29_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 2) i k = pk2_29_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 2) pk2_29_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_pointLimit_eq : pk2_29_5_4_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 2) (fun _ => pk2_29_5_4_0.initialMass) pk2_29_5_4_0_pointTab pk2_29_5_4_0_pointRun]; decide +kernel
theorem pk2_29_5_4_0_valid : pk2_29_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_5_4_0 W213 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_5_4_0

section Prof_pk2_29_8_0_0
def pk2_29_8_0_0 : Profile := ⟨HS344, ML667, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_8_0_0_seedTab (i : ℕ) : Mass := ML601.getD i (fun _ => 0)
private theorem pk2_29_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 0) i k = pk2_29_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_seedLimit_eq : pk2_29_8_0_0.seedLimit = (7162943876884289797476705572937094697765592139 / 6072458146909636813199829890931871800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0.history pk2_29_8_0_0_seedTab pk2_29_8_0_0_seedRun]; decide +kernel
private def pk2_29_8_0_0_pointTab (i : ℕ) : Mass := ML602.getD i (fun _ => 0)
private theorem pk2_29_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 2) i k = pk2_29_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 2) pk2_29_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_pointLimit_eq : pk2_29_8_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 2) (fun _ => pk2_29_8_0_0.initialMass) pk2_29_8_0_0_pointTab pk2_29_8_0_0_pointRun]; decide +kernel
theorem pk2_29_8_0_0_valid : pk2_29_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_8_0_0 W215 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_8_0_0

section Prof_pk2_29_8_8_0
def pk2_29_8_8_0 : Profile := ⟨HS345, ML668, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_8_8_0_seedTab (i : ℕ) : Mass := ML604.getD i (fun _ => 0)
private theorem pk2_29_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 0) i k = pk2_29_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_seedLimit_eq : pk2_29_8_8_0.seedLimit = (5853897628393639823466780935481164340682113872137 / 5081080200171869395464555935136793559400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0.history pk2_29_8_8_0_seedTab pk2_29_8_8_0_seedRun]; decide +kernel
private def pk2_29_8_8_0_pointTab (i : ℕ) : Mass := ML605.getD i (fun _ => 0)
private theorem pk2_29_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 2) i k = pk2_29_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 2) pk2_29_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_pointLimit_eq : pk2_29_8_8_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 2) (fun _ => pk2_29_8_8_0.initialMass) pk2_29_8_8_0_pointTab pk2_29_8_8_0_pointRun]; decide +kernel
theorem pk2_29_8_8_0_valid : pk2_29_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_8_8_0 W216 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_8_8_0

section Prof_pk2_29_9_0_0
def pk2_29_9_0_0 : Profile := ⟨HS346, ML669, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_9_0_0_seedTab (i : ℕ) : Mass := ML601.getD i (fun _ => 0)
private theorem pk2_29_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 0) i k = pk2_29_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_seedLimit_eq : pk2_29_9_0_0.seedLimit = (7110563192966703497265705379488390263803612939 / 6072458146909636813199829890931871800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0.history pk2_29_9_0_0_seedTab pk2_29_9_0_0_seedRun]; decide +kernel
private def pk2_29_9_0_0_pointTab (i : ℕ) : Mass := ML602.getD i (fun _ => 0)
private theorem pk2_29_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 2) i k = pk2_29_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 2) pk2_29_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_pointLimit_eq : pk2_29_9_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 2) (fun _ => pk2_29_9_0_0.initialMass) pk2_29_9_0_0_pointTab pk2_29_9_0_0_pointRun]; decide +kernel
theorem pk2_29_9_0_0_valid : pk2_29_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_0_0 W215 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_0_0

section Prof_pk2_29_9_1_0
def pk2_29_9_1_0 : Profile := ⟨HS347, ML669, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_9_1_0_seedTab (i : ℕ) : Mass := ML601.getD i (fun _ => 0)
private theorem pk2_29_9_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 0) i k = pk2_29_9_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_seedLimit_eq : pk2_29_9_1_0.seedLimit = (7110563192966703497265705379488390263803612939 / 6072458146909636813199829890931871800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0.history pk2_29_9_1_0_seedTab pk2_29_9_1_0_seedRun]; decide +kernel
private def pk2_29_9_1_0_pointTab (i : ℕ) : Mass := ML602.getD i (fun _ => 0)
private theorem pk2_29_9_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 2) i k = pk2_29_9_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 2) pk2_29_9_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_pointLimit_eq : pk2_29_9_1_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 2) (fun _ => pk2_29_9_1_0.initialMass) pk2_29_9_1_0_pointTab pk2_29_9_1_0_pointRun]; decide +kernel
theorem pk2_29_9_1_0_valid : pk2_29_9_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_1_0 W215 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_1_0

section Prof_pk2_29_9_8_0
def pk2_29_9_8_0 : Profile := ⟨HS348, ML670, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_29_9_8_0_seedTab (i : ℕ) : Mass := ML604.getD i (fun _ => 0)
private theorem pk2_29_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 0) i k = pk2_29_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_seedLimit_eq : pk2_29_9_8_0.seedLimit = (5810068515127448487686189821999806727099168798537 / 5081080200171869395464555935136793559400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0.history pk2_29_9_8_0_seedTab pk2_29_9_8_0_seedRun]; decide +kernel
private def pk2_29_9_8_0_pointTab (i : ℕ) : Mass := ML605.getD i (fun _ => 0)
private theorem pk2_29_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 2) i k = pk2_29_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 2) pk2_29_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_pointLimit_eq : pk2_29_9_8_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 2) (fun _ => pk2_29_9_8_0.initialMass) pk2_29_9_8_0_pointTab pk2_29_9_8_0_pointRun]; decide +kernel
theorem pk2_29_9_8_0_valid : pk2_29_9_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_8_0 W216 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_8_0

section Prof_pk2_4_0_0_0
def pk2_4_0_0_0 : Profile := ⟨HS349, ML671, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_4_0_0_0_seedTab (i : ℕ) : Mass := ML672.getD i (fun _ => 0)
private theorem pk2_4_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 0) i k = pk2_4_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_seedLimit_eq : pk2_4_0_0_0.seedLimit = (7255059277678624349449489155403405559694900437 / 5796001568612271671922677433999179400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0.history pk2_4_0_0_0_seedTab pk2_4_0_0_0_seedRun]; decide +kernel
private def pk2_4_0_0_0_pointTab (i : ℕ) : Mass := ML673.getD i (fun _ => 0)
private theorem pk2_4_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 2) i k = pk2_4_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 2) pk2_4_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_pointLimit_eq : pk2_4_0_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 2) (fun _ => pk2_4_0_0_0.initialMass) pk2_4_0_0_0_pointTab pk2_4_0_0_0_pointRun]; decide +kernel
theorem pk2_4_0_0_0_valid : pk2_4_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_4_0_0_0 W217 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_4_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_4_0_0_0

section Prof_pk2_4_4_0_0
def pk2_4_4_0_0 : Profile := ⟨HS350, ML674, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_4_4_0_0_seedTab (i : ℕ) : Mass := ML675.getD i (fun _ => 0)
private theorem pk2_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 0) i k = pk2_4_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_seedLimit_eq : pk2_4_4_0_0.seedLimit = (248525607831485411196312093945540493874983647784 / 211346485984295291187718147643159339325 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0.history pk2_4_4_0_0_seedTab pk2_4_4_0_0_seedRun]; decide +kernel
private def pk2_4_4_0_0_pointTab (i : ℕ) : Mass := ML676.getD i (fun _ => 0)
private theorem pk2_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 2) i k = pk2_4_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 2) pk2_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_pointLimit_eq : pk2_4_4_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 2) (fun _ => pk2_4_4_0_0.initialMass) pk2_4_4_0_0_pointTab pk2_4_4_0_0_pointRun]; decide +kernel
theorem pk2_4_4_0_0_valid : pk2_4_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_4_4_0_0 W218 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_4_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_4_4_0_0

section Prof_pk2_5_0_0_0
def pk2_5_0_0_0 : Profile := ⟨HS351, ML677, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_5_0_0_0_seedTab (i : ℕ) : Mass := ML672.getD i (fun _ => 0)
private theorem pk2_5_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 0) i k = pk2_5_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_seedLimit_eq : pk2_5_0_0_0.seedLimit = (7187738626723167716183760506244666146977030037 / 5796001568612271671922677433999179400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0.history pk2_5_0_0_0_seedTab pk2_5_0_0_0_seedRun]; decide +kernel
private def pk2_5_0_0_0_pointTab (i : ℕ) : Mass := ML673.getD i (fun _ => 0)
private theorem pk2_5_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 2) i k = pk2_5_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 2) pk2_5_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_pointLimit_eq : pk2_5_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 2) (fun _ => pk2_5_0_0_0.initialMass) pk2_5_0_0_0_pointTab pk2_5_0_0_0_pointRun]; decide +kernel
theorem pk2_5_0_0_0_valid : pk2_5_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_0_0_0 W219 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_0_0_0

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

namespace pk2_29_1_1_0_v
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
![0,160790070147,78334099320,668991932],
![7066471756426,278959007519,0,879270625],
![133462400471,0,0,0],
![41882912586666,687837981923,45668877102,0],
![39148176997450,239442976496,18762102166,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1775204488374,121268085146,21034402348,570325467]
  | some i => match i.val with
    | 1 => ![379918035610,113882774037,9823265946,451680206]
    | 3 => ![375235374035,114009576172,9794834088,457173444]
    | 4 => ![375235374035,114009576172,9794834088,457173444]
    | 5 => ![1826965633568,121996596998,21647719678,550055642]
    | 7 => ![1962443050779,123679672425,22808244369,505448239]
    | 9 => ![1833410278389,122087294478,21724081426,547532167]
    | 10 => ![2088561803919,124512055795,23298508750,494675191]
    | 12 => ![1835623589379,122118443129,21750306898,546665597]
    | 13 => ![2019322792240,125579039946,23926958968,480865483]
    | 15 => ![2669679232419,119584662059,19438252783,613922237]
    | 16 => ![3519647859419,217832003441,41827546193,383865567]
    | 17 => ![2027980230618,122784770365,22281150503,517030719]
    | 18 => ![1973976579850,122469146819,22045552021,523208377]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 130184903, 130184903, 123330220, 69492530, 69492530, 69492530, 130184903, 69492530, 69492530, 69492530, 130184903, 64873084, 46630904, 104435365, 104435365, 151744844, 183545392],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2991849, 2991849, 3177544, 5783510, 5783510, 5783510, 2991849, 5783510, 5783510, 5783510, 2991849, 6211256, 8719835, 3779674, 3779674, 2543577, 2073582]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 104405902, 104405902, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 104405902, 104405902, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 176372332, 176372332, 166979878, 94087693, 94087693, 94087693, 176372332, 94087693, 94087693, 94087693, 176372332, 87833309, 63174770, 112280348, 112667736, 153740785, 184910884],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2160274, 2160274, 2289705, 4218669, 4218669, 4218669, 2160274, 4218669, 4218669, 4218669, 2160274, 4534769, 6385722, 3506729, 3493251, 2510317, 2057079]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 170456466, 170456466, 173356388, 97680649, 97680649, 97680649, 170456466, 97680649, 97680649, 97680649, 170456466, 91187427, 66517743, 113860479, 113870352, 154144100, 185186805],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2231772, 2231772, 2196724, 4061657, 4061657, 4061657, 2231772, 4061657, 4061657, 4061657, 2231772, 4365250, 6053699, 3451753, 3451409, 2503596, 2053745]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 176816296, 176816296, 167399448, 94324108, 94324108, 94324108, 129133695, 94324108, 94324108, 94324108, 176816296, 88054008, 63333794, 112355514, 112746867, 153759971, 184924009],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2154909, 2154909, 2282713, 4206721, 4206721, 4206721, 3014949, 4206721, 4206721, 4206721, 2154909, 4523614, 6369385, 3504114, 3490498, 2509997, 2056921]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 186285621, 186285621, 176050148, 99198496, 99198496, 99198496, 170456466, 99198496, 99198496, 99198496, 170456466, 92604376, 69629789, 114378398, 114378398, 154519554, 185443666],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2040465, 2040465, 2164168, 3997452, 3997452, 3997452, 2231772, 3997452, 3997452, 3997452, 2231772, 4293637, 5771044, 3433733, 3433733, 2497340, 2050640]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 176968769, 170456466, 167543544, 94405301, 94405301, 94405301, 176968769, 94405301, 94405301, 94405301, 146945235, 88129804, 63388408, 112381328, 112774044, 153766560, 184928517],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2153066, 2231772, 2280312, 4202617, 4202617, 4202617, 2153066, 4202617, 4202617, 4202617, 2623556, 4519784, 6363775, 3503216, 3489552, 2509888, 2056866]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 189623722, 189623722, 179503169, 101144161, 101144161, 101144161, 170456466, 101144161, 101144161, 101144161, 189623722, 94420705, 67921283, 114523894, 115029642, 154313430, 185302650],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2000121, 2000121, 2122436, 3915150, 3915150, 3915150, 2231772, 3915150, 3915150, 3915150, 2000121, 4201839, 5926221, 3428671, 3411075, 2500775, 2052345]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 163842271, 163842271, 154839949, 87247238, 87247238, 87247238, 163842271, 87247238, 87247238, 87247238, 163842271, 81447566, 83969161, 110378133, 110378133, 156249533, 186627205],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2341989, 2341989, 2492001, 4564389, 4564389, 4564389, 2341989, 4564389, 4564389, 4564389, 2341989, 4907037, 4756969, 3572912, 3572912, 2468512, 2036336]⟩,
⟨0,217831223098,0,0,0,0,0,[242466769, 202924353, 242466769, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 156563937, 156563937, 156563937, 250671239, 156563937, 156563937, 156563937, 250671239, 146156507, 104942574, 132022843, 133579473, 158779879, 188358302],[1513532, 1839373, 1513532, 1839373, 1839373, 1839373, 1839373, 2231772, 1839373, 1839373, 1839373, 2463273, 2463273, 2463273, 1445925, 2463273, 2463273, 2463273, 1445925, 2640888, 3762027, 2951462, 2917257, 2426347, 2015415]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 180370747, 180370747, 170460267, 96048779, 96048779, 96048779, 180370747, 96048779, 96048779, 96048779, 180370747, 89664034, 68134910, 113324141, 113324141, 154339203, 185320282],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2111950, 2111950, 2231726, 4130686, 4130686, 4130686, 2111950, 4130686, 4130686, 4130686, 2111950, 4442243, 5906818, 3470413, 3470413, 2500345, 2052132]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 179000989, 179000989, 169165770, 95319373, 95319373, 95319373, 179000989, 95319373, 95319373, 95319373, 146945235, 88983114, 66802342, 113079997, 113079997, 154178435, 185210295],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2128505, 2128505, 2253280, 4161540, 4161540, 4161540, 2128505, 4161540, 4161540, 4161540, 2623556, 4476657, 6027850, 3478908, 3478908, 2503024, 2053461]⟩,
⟨45487,121267292951,7307507225,0,0,0,0,[122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 172806532, 172806532, 163610001, 92188877, 92188877, 92188877, 170456466, 92188877, 92188877, 92188877, 103936881, 86060715, 61897537, 111676635, 112032174, 153586693, 184805464],[3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 2203370, 2203370, 2345859, 4314636, 4314636, 4314636, 2231772, 4314636, 4314636, 4314636, 3797018, 4632494, 6516931, 3527734, 3515364, 2512885, 2058354]⟩]
private theorem success : checkAll pk2_29_1_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_1_0 lg mn ≤ 107020159223690055 := by decide +kernel
theorem cert : Cert pk2_29_1_1_0 ![5000000000000,1490000000000,0,0] 107020159223690055 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_1_0 107020159223690055 ≤ 109295802296224798 := by decide +kernel
end pk2_29_1_1_0_v

namespace pk2_29_21_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![592945973884,132331151379,8488514127,0],
![305648641667,0,0,0],
![0,0,0,0],
![0,0,0,1051198860],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8763970945,365664708,258574456],
![0,0,0,0],
![21413560372,172843972364,0,717807352],
![6894626443232,251813245979,78632458163,855200959],
![40299213726966,0,0,0],
![0,952496485612,60183893501,0],
![38408058643610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1470188864859,113247230306,21139659421,550295184]
  | some i => match i.val with
    | 1 => ![379918035611,110417254981,10598993238,451680282]
    | 3 => ![375235368612,110550753870,10569041043,457173641]
    | 4 => ![375235368612,110550753870,10569041043,457173641]
    | 5 => ![1391689655269,111436994749,20010929887,586045539]
    | 7 => ![1581402726269,112900858553,20923696330,554638519]
    | 9 => ![1401735781419,111668598236,20155381616,577726274]
    | 10 => ![1761091541269,113556114083,21332253156,543191919]
    | 12 => ![1416971394231,112019964097,20374454139,571620719]
    | 13 => ![1551577506489,115165749346,22309937116,517680114]
    | 15 => ![2374985404269,110371915525,17807612939,656030234]
    | 16 => ![3054937088037,156770996680,38521921676,477487995]
    | 17 => ![1799878589989,111986456737,20353552086,570612331]
    | 18 => ![1753062709269,111557900749,20086325251,578099729]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 122285609, 122285609, 115566620, 65117986, 65117986, 65117986, 122285609, 65117986, 65117986, 65117986, 124411567, 61846168, 44229434, 103659249, 103659264, 145831568, 177992547],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 3206811, 3206811, 3395057, 6186097, 6186097, 6186097, 3206811, 6186097, 6186097, 6186097, 3147248, 6522208, 9202093, 3808762, 3808761, 2648028, 2140693]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 122111467, 122111467, 115402046, 65025254, 65025254, 65025254, 122111467, 65025254, 65025254, 65025254, 124237425, 61759600, 44113891, 103628210, 103628226, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3211690, 3211690, 3399668, 6195624, 6195624, 6195624, 3211690, 6195624, 6195624, 6195624, 3152127, 6531101, 9225959, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 122111467, 122111467, 115402046, 65025254, 65025254, 65025254, 122111467, 65025254, 65025254, 65025254, 124237425, 61759600, 44113891, 103628210, 103628226, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3211690, 3211690, 3399668, 6195624, 6195624, 6195624, 3211690, 6195624, 6195624, 6195624, 3152127, 6531101, 9225959, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 165694371, 165694371, 156590285, 84313213, 84313213, 84313213, 115173298, 84313213, 84313213, 84313213, 167820329, 83425090, 57042335, 109753775, 111396370, 147377385, 179050094],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2311126, 2311126, 2462834, 4736493, 4736493, 4736493, 3406077, 4736493, 4736493, 4736493, 2275700, 4789348, 7093125, 3594635, 3537485, 2616355, 2127912]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 171001152, 171001152, 161605485, 91059390, 91059390, 91059390, 171001152, 91059390, 91059390, 91059390, 173127110, 86063143, 61723603, 112145960, 112342242, 147942159, 179436475],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2225189, 2225189, 2379262, 4371721, 4371721, 4371721, 2225189, 4371721, 4371721, 4371721, 2199495, 4632349, 6535253, 3511405, 3504576, 2606944, 2123242]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 166534205, 166534205, 157383974, 84683044, 84683044, 84683044, 166534205, 84683044, 84683044, 84683044, 168660163, 83842580, 57290228, 110001554, 111546061, 147407293, 179070554],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2297131, 2297131, 2449608, 4714483, 4714483, 4714483, 2297131, 4714483, 4714483, 4714483, 2261705, 4764502, 7061213, 3586014, 3532277, 2615856, 2127664]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 173376482, 173376482, 163850302, 92324271, 92324271, 92324271, 170456466, 92324271, 92324271, 92324271, 146945235, 87243943, 66157518, 112765601, 112765617, 148477090, 179802440],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2196481, 2196481, 2341855, 4307794, 4307794, 4307794, 2231772, 4307794, 4307794, 4307794, 2623556, 4564555, 6086417, 3489846, 3489846, 2598030, 2118819]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 167807884, 167807884, 158587671, 85243925, 85243925, 85243925, 167807884, 85243925, 85243925, 85243925, 169933842, 84475738, 57666178, 110183399, 111773079, 147452649, 179101584],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2275907, 2275907, 2429550, 4681103, 4681103, 4681103, 2275907, 4681103, 4681103, 4681103, 2240481, 4726821, 7012816, 3579687, 3524378, 2615101, 2127289]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 170456466, 179060691, 169222192, 90199236, 90199236, 90199236, 179060691, 90199236, 90199236, 90199236, 181186649, 90069619, 60987652, 111789984, 113778761, 147853370, 179375731],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2231772, 2127783, 2252340, 4415194, 4415194, 4415194, 2127783, 4415194, 4415194, 4415194, 2102090, 4421745, 6620156, 3523790, 3454596, 2608423, 2123976]⟩,
⟨42118,110371066377,5359452151,0,0,0,0,[103532562, 103532562, 103532562, 103532562, 103532562, 103532562, 103532562, 103532562, 152884388, 152884388, 144484147, 81412073, 81412073, 81412073, 152884388, 81412073, 81412073, 81412073, 146945235, 77057122, 81305663, 107669319, 109113140, 150304645, 181052733],[3814121, 3814121, 3814121, 3814121, 3814121, 3814121, 3814121, 3814121, 2524588, 2524588, 2677636, 4909149, 4909149, 4909149, 2524588, 4909149, 4909149, 4909149, 2623556, 5200808, 4915482, 3667158, 3616924, 2567576, 2103708]⟩,
⟨0,156770214316,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 223964589, 223964589, 202924353, 202924353, 146945235, 146945235, 146945235, 145543059, 145543059, 145543059, 146945235, 145543059, 145543059, 145543059, 202924353, 136925066, 98083828, 129733262, 130578745, 152328853, 182437563],[1839373, 1839373, 1839373, 1839373, 1665995, 1665995, 1839373, 1839373, 2623556, 2623556, 2623556, 2654368, 2654368, 2654368, 2623556, 2654368, 2654368, 2654368, 1839373, 2843740, 4044603, 3001774, 2983195, 2533845, 2086971]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 167686360, 167686360, 158472824, 89294237, 89294237, 89294237, 167686360, 89294237, 89294237, 89294237, 169812318, 84415327, 67114611, 110829225, 111751419, 148592559, 179881436],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2277932, 2277932, 2431464, 4460933, 4460933, 4460933, 2277932, 4460933, 4460933, 4460933, 2242506, 4730416, 5999488, 3557217, 3525132, 2596106, 2117864]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 166132714, 116780888, 146945235, 88466909, 88466909, 88466909, 146945235, 88466909, 88466909, 88466909, 129133695, 83642995, 65959404, 109990431, 111474500, 146945235, 179786088],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2303822, 3361037, 2623556, 4502746, 4502746, 4502746, 2623556, 4502746, 4502746, 4502746, 3014949, 4776380, 6104411, 3586401, 3534767, 2623556, 2119016]⟩,
⟨52591,113246443560,13966007059,0,0,0,0,[122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 129133695, 129133695, 162792095, 87203038, 87203038, 87203038, 172256751, 87203038, 87203038, 87203038, 174382709, 86687314, 58979343, 110818572, 112566038, 147611077, 179209970],[3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3014949, 3014949, 2359489, 4566623, 4566623, 4566623, 2210014, 4566623, 4566623, 4566623, 2184320, 4595203, 6851842, 3557588, 3496789, 2612461, 2125979]⟩]
private theorem success : checkAll pk2_29_21_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_0_0 lg mn ≤ 100461178877698357 := by decide +kernel
theorem cert : Cert pk2_29_21_0_0 ![5000000000000,1490000000000,0,0] 100461178877698357 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_0_0 100461178877698357 ≤ 102736821950233100 := by decide +kernel
end pk2_29_21_0_0_v

namespace pk2_29_21_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1045171157856,12472940617,5360462846,0],
![0,144250235132,0,0],
![0,0,0,0],
![0,0,0,1169987484],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6023769043,885288204,0],
![0,0,0,1714856315],
![163584530736,416070460112,79803352390,0],
![6894626443232,0,0,0],
![40299213726966,0,0,0],
![0,954437870043,60183893501,0],
![38408058643610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![905069142600,96986424690,17358602335,675023397]
  | some i => match i.val with
    | 1 => ![379917954012,95436323748,13952204399,451680044]
    | 3 => ![375235368612,95436323748,13952204399,457173446]
    | 4 => ![375235368612,95436323748,13952204399,457173446]
    | 5 => ![943316144518,97930827258,18092156249,645607427]
    | 7 => ![1184147856840,99012589393,18714480889,623955597]
    | 9 => ![955009734600,98320670314,18316427658,638970032]
    | 10 => ![1413858824830,99556272475,19027253284,613073292]
    | 12 => ![978219304600,99196513529,18761571434,629669362]
    | 13 => ![1064393732600,102180959517,20414336800,595136837]
    | 15 => ![1704390777178,97704405625,17961898094,650139907]
    | 16 => ![2128634323810,133105098500,32378451000,653087879]
    | 17 => ![1308888293470,97933801533,18093869564,645548437]
    | 18 => ![1273886247600,97439130651,17789565059,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44229434, 103628210, 103628226, 145831568, 177983010],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9202093, 3810075, 3810074, 2648028, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44113891, 103628210, 103628226, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9225959, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44113891, 103628210, 103628226, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9225959, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 136352383, 136352383, 128860493, 72608642, 72608642, 72608642, 136352383, 72608642, 72608642, 72608642, 141499407, 70340693, 53103484, 107918316, 107918331, 146902181, 178724990],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 2856324, 2856324, 3022603, 5531197, 5531197, 5531197, 2856324, 5531197, 5531197, 5531197, 2743223, 5711853, 7631757, 3658494, 3658494, 2624502, 2131841]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 139970548, 139970548, 132279858, 74535343, 74535343, 74535343, 139970548, 74535343, 74535343, 74535343, 145117572, 72139318, 59046131, 108563212, 108563227, 147619134, 179215482],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2776819, 2776819, 2945815, 5377724, 5377724, 5377724, 2776819, 5377724, 5377724, 5377724, 2663717, 5568582, 6844137, 3636057, 3636057, 2612326, 2125913]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 137656287, 137656287, 130092754, 73302981, 73302981, 73302981, 115173298, 73302981, 73302981, 73302981, 142803311, 70988876, 53392025, 108116008, 108150737, 146936992, 178748806],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 2827672, 2827672, 2993874, 5475889, 5475889, 5475889, 3406077, 5475889, 5475889, 5475889, 2714571, 5660221, 7590544, 3651616, 3650408, 2623737, 2131553]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 141788994, 141788994, 133998390, 75503680, 75503680, 75503680, 141788994, 75503680, 75503680, 75503680, 146936018, 73043285, 64714366, 108887328, 108887344, 148302981, 179683325],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2736860, 2736860, 2908051, 5308335, 5308335, 5308335, 2736860, 5308335, 5308335, 5308335, 2623759, 5496575, 6227561, 3624780, 3624780, 2600931, 2120258]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 140244332, 140244332, 132538599, 74487935, 74487935, 74487935, 129133695, 74487935, 74487935, 74487935, 145391356, 72275419, 53964733, 108393025, 108612026, 147006087, 178796076],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2770802, 2770802, 2940129, 5381500, 5381500, 5381500, 3014949, 5381500, 5381500, 5381500, 2657701, 5557740, 7508743, 3641978, 3634359, 2622542, 2130982]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 149853433, 149853433, 141619728, 77660311, 77660311, 77660311, 115173298, 77660311, 77660311, 77660311, 115173298, 77052197, 56091132, 109421555, 110324736, 147262627, 178971584],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2575095, 2575095, 2740579, 5159057, 5159057, 5159057, 3406077, 5159057, 5159057, 5159057, 3406077, 5201149, 7215574, 3606193, 3574770, 2618267, 2128860]⟩,
⟨42118,97703616416,8107328425,0,0,0,0,[104429586, 104429586, 104429586, 104429586, 104429586, 104429586, 104429586, 104429586, 135595067, 135595067, 128144789, 72205366, 72205366, 72205366, 135595067, 72205366, 72205366, 72205366, 140742092, 69964224, 71883394, 107783333, 107783349, 149167891, 180275040],[3779876, 3779876, 3779876, 3779876, 3779876, 3779876, 3779876, 3779876, 2872966, 2872966, 3042655, 5563321, 5563321, 5563321, 2872966, 5563321, 5563321, 5563321, 2759865, 5741841, 5588968, 3663191, 3663190, 2586518, 2113107]⟩,
⟨0,133104312833,0,0,0,0,0,[188246755, 188246755, 188246755, 188246755, 188246755, 188246755, 188246755, 170456466, 129133695, 103936881, 146945235, 116838657, 116838657, 116838657, 146945235, 116838657, 116838657, 116838657, 129133695, 111630562, 82351819, 122123749, 122722782, 150430859, 181139080],[2016763, 2016763, 2016763, 2016763, 2016763, 2016763, 2016763, 2231772, 3014949, 3797018, 2623556, 3359418, 3359418, 3359418, 2623556, 3359418, 3359418, 3359418, 3014949, 3529337, 4853222, 3211346, 3194563, 2565473, 2102665]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 136362344, 136362344, 128869907, 72613947, 72613947, 72613947, 115173298, 72613947, 72613947, 72613947, 141509368, 70345644, 62124163, 107920091, 107920107, 147990485, 179469536],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 2856106, 2856106, 3022339, 5530775, 5530775, 5530775, 3406077, 5530775, 5530775, 5530775, 2743004, 5711459, 6493649, 3658433, 3658432, 2606138, 2122842]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 134593130, 134593130, 127197903, 71671826, 71671826, 71671826, 134593130, 71671826, 71671826, 71671826, 129133695, 69466151, 61260467, 107604750, 107604765, 147886284, 179398249],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 2894982, 2894982, 3069184, 5605820, 5605820, 5605820, 2894982, 5605820, 5605820, 5605820, 3014949, 5785906, 6588683, 3669404, 3669404, 2607875, 2123704]⟩,
⟨45487,96985569686,12231069593,0,0,0,0,[100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 132087535, 132087535, 124829978, 70337578, 70337578, 70337578, 115173298, 70337578, 70337578, 70337578, 137234559, 68220595, 52159715, 107042200, 107158172, 146788320, 178647094],[3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 2950041, 2950041, 3135526, 5712101, 5712101, 5712101, 3406077, 5712101, 5712101, 5712101, 2836939, 5899036, 7773236, 3688977, 3684942, 2627004, 2132782]⟩]
private theorem success : checkAll pk2_29_21_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_5_0 lg mn ≤ 93921772644260636 := by decide +kernel
theorem cert : Cert pk2_29_21_5_0 ![5000000000000,1490000000000,0,0] 93921772644260636 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_5_0 93921772644260636 ≤ 96197415716795379 := by decide +kernel
end pk2_29_21_5_0_v

namespace pk2_29_24_0_0_v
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
![0,0,0,0],
![0,8625497443,0,300729966],
![233569003416,454463559010,5335869470,1668271667],
![6386292467792,0,66727896066,0],
![0,0,0,0],
![40905757438182,712687851472,67124540584,0],
![38408058643610,239531111227,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2060310425420,126403600726,24412618299,470193571]
  | some i => match i.val with
    | 1 => ![379918035611,113882893146,9823266167,451680280]
    | 3 => ![375235368612,113920994007,9814682870,457173444]
    | 4 => ![375235368612,113920994007,9814682870,457173444]
    | 5 => ![1826965646332,121996596998,21647719599,543145890]
    | 7 => ![1962443050780,123679672425,22808244564,505448239]
    | 9 => ![1833410278390,122087294478,21724081381,540563550]
    | 10 => ![2088561803920,124512055795,23298508954,494675191]
    | 12 => ![1835623589380,122118443129,21750306819,539676715]
    | 13 => ![2019322818412,125579039640,23926958889,480865483]
    | 15 => ![3491641414330,119584604545,19438252704,621877345]
    | 16 => ![4100729665420,284740682719,56176147209,383865567]
    | 17 => ![2723486940420,122784773103,22281150424,517030719]
    | 18 => ![2658945121704,122469146819,22045552057,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 100624369, 100624369, 100624369, 65032369, 65032369, 65032369, 100624369, 65032369, 65032369, 65032369, 100624369, 60709408, 41806058, 96444724, 96444739, 145831568, 177992547],[5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 3937138, 3937138, 3937138, 6194893, 6194893, 6194893, 3937138, 6194893, 6194893, 6194893, 3937138, 6652255, 9747562, 4113937, 4113937, 2648028, 2140693]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 96388836, 96435845, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4116301, 4114313, 2648334, 2140808]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 96388836, 96435845, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4116301, 4114313, 2648334, 2140808]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 146811798, 146811798, 146811798, 89747451, 89747451, 89747451, 146811798, 89747451, 89747451, 89747451, 146811798, 83781580, 58349925, 104446929, 104717249, 147827509, 179358039],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2626488, 2626488, 2626488, 4438027, 4438027, 4438027, 2626488, 4438027, 4438027, 4438027, 2626488, 4768132, 6924796, 3779272, 3769867, 2608854, 2124190]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 156144761, 156144761, 156144761, 93340407, 93340407, 93340407, 156144761, 93340407, 93340407, 93340407, 146945235, 87135698, 61692897, 105919850, 105919865, 148230824, 179633960],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2470258, 2470258, 2470258, 4256438, 4256438, 4256438, 2470258, 4256438, 4256438, 4256438, 2623556, 4570026, 6538796, 3728026, 3728025, 2602133, 2120855]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 147255762, 147255762, 147255762, 89983865, 89983865, 89983865, 147255762, 89983865, 89983865, 89983865, 146945235, 84002279, 58508948, 104523848, 104796380, 147846695, 179371164],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2618382, 2618382, 2618382, 4426079, 4426079, 4426079, 2618382, 4426079, 4426079, 4426079, 2623556, 4754998, 6906109, 3776596, 3767114, 2608534, 2124031]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 164833023, 164833023, 164833023, 94858253, 94858253, 94858253, 164833023, 94858253, 94858253, 94858253, 164833023, 88552647, 64804944, 106427896, 106427911, 148606278, 179890821],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2325479, 2325479, 2325479, 4181045, 4181045, 4181045, 2325479, 4181045, 4181045, 4181045, 2325479, 4498413, 6218256, 3710350, 3710349, 2595877, 2117751]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 147408235, 147408235, 147408235, 90065058, 90065058, 90065058, 147408235, 90065058, 90065058, 90065058, 146945235, 84078075, 58563562, 104550264, 104823557, 147853284, 179375672],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2615841, 2615841, 2615841, 4421975, 4421975, 4421975, 2615841, 4421975, 4421975, 4421975, 2623556, 4750487, 6899808, 3775677, 3766168, 2608425, 2123977]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 160063188, 160063188, 160063188, 96803919, 96803919, 96803919, 160063188, 96803919, 96803919, 96803919, 160063188, 90368976, 63096437, 106742799, 107079155, 148400154, 179749805],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2404962, 2404962, 2404962, 4098743, 4098743, 4098743, 2404962, 4098743, 4098743, 4098743, 2404962, 4406615, 6393769, 3699393, 3687691, 2599312, 2119455]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 155691672, 155691672, 147137185, 82906996, 82906996, 82906996, 155691672, 82906996, 82906996, 82906996, 155691672, 77395837, 99426659, 102427630, 102427646, 152783229, 182748417],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2477808, 2477808, 2620357, 4820181, 4820181, 4820181, 2477808, 4820181, 4820181, 4820181, 2477808, 5177363, 3987801, 3860859, 3860859, 2526273, 2083214]⟩,
⟨0,284739902376,0,0,0,0,0,[170456466, 250671239, 202924353, 202924353, 250671239, 202924353, 170456466, 250671239, 170456466, 170456466, 202924353, 196646607, 196646607, 196646607, 202924353, 196646607, 196646607, 196646607, 202924353, 183574722, 114456225, 131585331, 140498003, 154596477, 183988923],[2231772, 1445925, 1839373, 1839373, 1445925, 1839373, 2231772, 1445925, 2231772, 2231772, 1839373, 1915244, 1915244, 1915244, 1839373, 1915244, 1915244, 1915244, 1839373, 2073228, 3431025, 2961076, 2765228, 2496058, 2068222]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 172220148, 172220148, 162757503, 91708537, 91708537, 91708537, 172220148, 91708537, 91708537, 91708537, 170456466, 85612305, 80472048, 105373638, 105373654, 150496442, 181183948],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2210457, 2210457, 2360065, 4338913, 4338913, 4338913, 2210457, 4338913, 4338913, 4338913, 2231772, 4659180, 4965093, 3747030, 3747029, 2564380, 2102122]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 170850390, 170456466, 161463006, 90979130, 90979130, 90979130, 146945235, 90979130, 90979130, 90979130, 170456466, 84931385, 78879449, 105129495, 105129510, 150304302, 181052498],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2227011, 2231772, 2381636, 4375778, 4375778, 4375778, 2623556, 4375778, 4375778, 4375778, 2231772, 4699704, 5074670, 3755524, 3755524, 2567582, 2103711]⟩,
⟨58839,126402814896,15723780925,0,0,0,0,[141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 162886790, 162886790, 162886790, 98307509, 98307509, 98307509, 162886790, 98307509, 98307509, 98307509, 146945235, 91772616, 64107823, 107232002, 107582429, 148522173, 179833283],[2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2357911, 2357911, 2357911, 4035141, 4035141, 4035141, 2357911, 4035141, 4035141, 4035141, 2623556, 4335674, 6289870, 3682373, 3670181, 2597278, 2118446]⟩]
private theorem success : checkAll pk2_29_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_0_0 lg mn ≤ 107247452649366342 := by decide +kernel
theorem cert : Cert pk2_29_24_0_0 ![5000000000000,1490000000000,0,0] 107247452649366342 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_0_0 107247452649366342 ≤ 109585586428474353 := by decide +kernel
end pk2_29_24_0_0_v

namespace pk2_29_24_16_0_v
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
![233569003416,454469107783,5335869470,1670189929],
![6386292467792,0,66682547238,0],
![38778190834782,0,0,0],
![0,968207350821,61816981911,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2060310425420,126403600726,24412618231,470193571]
  | some i => match i.val with
    | 1 => ![379918035611,113882812876,9823266187,451680438]
    | 3 => ![375235368612,113920904753,9814682870,457173444]
    | 4 => ![375235368612,113920904753,9814682870,457173444]
    | 5 => ![1826965646332,121996596998,21647719527,541227628]
    | 7 => ![1962443050780,123679672425,22808244355,505448239]
    | 9 => ![1833410278390,122087294478,21724081766,538645288]
    | 10 => ![2088561803920,124512055795,23298508709,494675191]
    | 12 => ![1835623589380,122118443129,21750306797,537758453]
    | 13 => ![2019322818412,125579039640,23926958676,480865483]
    | 15 => ![3491641414330,119584620346,19438252847,621877503]
    | 16 => ![4100729665420,191226109047,56176146996,383865567]
    | 17 => ![2723486940420,122784773103,22281150567,517030719]
    | 18 => ![2658945121704,122469146819,22045552216,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 100624369, 100624369, 100624369, 65032369, 65032369, 65032369, 100624369, 65032369, 65032369, 65032369, 100624369, 60709408, 41806058, 96397730, 96397765, 139497828, 172044872],[5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 3937138, 3937138, 3937138, 6194893, 6194893, 6194893, 3937138, 6194893, 6194893, 6194893, 3937138, 6652255, 9747562, 4115925, 4115924, 2787206, 2212575]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 96388836, 96388870, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 96388836, 96388870, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 146811798, 146811798, 146811798, 89747451, 89747451, 89747451, 146811798, 89747451, 89747451, 89747451, 115173298, 83781580, 58349925, 104446929, 104670274, 141493769, 173410364],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2626488, 2626488, 2626488, 4438027, 4438027, 4438027, 2626488, 4438027, 4438027, 4438027, 3406077, 4768132, 6924796, 3779272, 3771501, 2743347, 2196072]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 156144761, 156144761, 156144761, 93340407, 93340407, 93340407, 156144761, 93340407, 93340407, 93340407, 156144761, 87135698, 61692897, 105872856, 105872890, 141897084, 173686285],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2470258, 2470258, 2470258, 4256438, 4256438, 4256438, 2470258, 4256438, 4256438, 4256438, 2470258, 4570026, 6538796, 3729661, 3729660, 2734485, 2192737]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 147255762, 147255762, 147255762, 89983865, 89983865, 89983865, 147255762, 89983865, 89983865, 89983865, 146945235, 84002279, 58508948, 104523848, 104749406, 141512955, 173423489],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2618382, 2618382, 2618382, 4426079, 4426079, 4426079, 2618382, 4426079, 4426079, 4426079, 2623556, 4754998, 6906109, 3776596, 3768748, 2742926, 2195913]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 164833023, 164833023, 164833023, 94858253, 94858253, 94858253, 164833023, 94858253, 94858253, 94858253, 164833023, 88552647, 64804944, 106380902, 106380936, 142272538, 173943146],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2325479, 2325479, 2325479, 4181045, 4181045, 4181045, 2325479, 4181045, 4181045, 4181045, 2325479, 4498413, 6218256, 3711985, 3711984, 2726234, 2189633]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 147408235, 147408235, 147408235, 90065058, 90065058, 90065058, 147408235, 90065058, 90065058, 90065058, 147408235, 84078075, 58563562, 104550264, 104776582, 141519544, 173427997],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2615841, 2615841, 2615841, 4421975, 4421975, 4421975, 2615841, 4421975, 4421975, 4421975, 2615841, 4750487, 6899808, 3775677, 3767803, 2742781, 2195859]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 160063188, 160063188, 160063188, 96803919, 96803919, 96803919, 160063188, 96803919, 96803919, 96803919, 160063188, 90368976, 63096437, 106742799, 107032180, 142066414, 173802130],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2404962, 2404962, 2404962, 4098743, 4098743, 4098743, 2404962, 4098743, 4098743, 4098743, 2404962, 4406615, 6393769, 3699393, 3689325, 2730764, 2191337]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 155691672, 155691672, 147137185, 82906996, 82906996, 82906996, 155691672, 82906996, 82906996, 82906996, 155691672, 77395837, 99426659, 102380637, 102380671, 146449489, 176800742],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2477808, 2477808, 2620357, 4820181, 4820181, 4820181, 2477808, 4820181, 4820181, 4820181, 2477808, 5177363, 3987801, 3862847, 3862846, 2634450, 2155097]⟩,
⟨0,191225316521,0,0,0,0,0,[282497212, 250671239, 282497212, 282497212, 250671239, 282497212, 202924353, 170456466, 303450261, 250671239, 250671239, 196646607, 196646607, 196646607, 202924353, 196646607, 196646607, 196646607, 170456466, 183574722, 114456225, 131585331, 140451028, 148262737, 178041248],[1282744, 1445925, 1282744, 1282744, 1445925, 1282744, 1839373, 2231772, 1175311, 1445925, 1445925, 1915244, 1915244, 1915244, 1839373, 1915244, 1915244, 1915244, 2231772, 2073228, 3431025, 2961076, 2766260, 2601602, 2140104]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 172220148, 172220148, 162757503, 91708537, 91708537, 91708537, 172220148, 91708537, 91708537, 91708537, 172220148, 85612305, 80472048, 105326645, 105326679, 144162702, 175236273],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2210457, 2210457, 2360065, 4338913, 4338913, 4338913, 2210457, 4338913, 4338913, 4338913, 2210457, 4659180, 4965093, 3748665, 3748664, 2684700, 2174004]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 170850390, 170456466, 161463006, 90979130, 90979130, 90979130, 115173298, 90979130, 90979130, 90979130, 129133695, 84931385, 78879449, 105082501, 105082536, 143970562, 175104823],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2227011, 2231772, 2381636, 4375778, 4375778, 4375778, 3406077, 4375778, 4375778, 4375778, 3014949, 4699704, 5074670, 3757159, 3757158, 2688922, 2175593]⟩,
⟨58839,126402814896,15723780925,0,0,0,0,[141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 162886790, 162886790, 162886790, 98307509, 98307509, 98307509, 162886790, 98307509, 98307509, 98307509, 146945235, 91772616, 64107823, 107232002, 107535454, 142188433, 173885608],[2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2357911, 2357911, 2357911, 4035141, 4035141, 4035141, 2357911, 4035141, 4035141, 4035141, 2623556, 4335674, 6289870, 3682373, 3671815, 2728082, 2190328]⟩]
private theorem success : checkAll pk2_29_24_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_16_0 lg mn ≤ 105321639220175989 := by decide +kernel
theorem cert : Cert pk2_29_24_16_0 ![5000000000000,1490000000000,0,0] 105321639220175989 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_16_0 105321639220175989 ≤ 107659772999284000 := by decide +kernel
end pk2_29_24_16_0_v

namespace pk2_29_24_24_0_v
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
![0,6587587198,0,317422821],
![0,0,0,0],
![422650337782,493559072369,5459075023,1942795305],
![5790673600103,0,59476254344,0],
![0,0,0,0],
![39488882833686,963886475285,69948595980,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2060310425419,126403600726,24412618246,470193571]
  | some i => match i.val with
    | 1 => ![379917954010,113882685133,9823265960,451680682]
    | 3 => ![375235368612,113882685133,9823265889,457173444]
    | 4 => ![375235368612,113882685133,9823265889,457173444]
    | 5 => ![1826965646331,121996596998,21647719565,534353699]
    | 7 => ![1962443050779,123679672425,22808244467,505448239]
    | 9 => ![1833410278389,122087294478,21724081442,532214191]
    | 10 => ![2088561803919,124512055795,23298508857,494675191]
    | 12 => ![1835623589379,122118443129,21750306835,531479407]
    | 13 => ![2019322818411,125579039640,23926958676,480865483]
    | 15 => ![3491641414329,119584600529,19438252547,598773719]
    | 16 => ![3845899683419,295508996399,59244213813,451252415]
    | 17 => ![2723486940419,122784771582,22281150415,517030719]
    | 18 => ![2658945121704,122469146819,22045552248,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79671320, 79671320, 79671320, 61759600, 61759600, 61759600, 79671320, 61759600, 61759600, 61759600, 79671320, 57654193, 38966569, 87962293, 87962327, 139497828, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5019858, 5019858, 5019858, 6531101, 6531101, 6531101, 5019858, 6531101, 6531101, 6531101, 5019858, 7014359, 10470719, 4528250, 4528248, 2787206, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 87906405, 87962327, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4531074, 4528248, 2787512, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 87906405, 87962327, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4531074, 4528248, 2787512, 2212690]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 86526538, 86526538, 86526538, 125858749, 86526538, 86526538, 86526538, 115173298, 80774774, 55510436, 95964498, 96252193, 141493769, 173410364],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 4604771, 4604771, 4604771, 3106703, 4604771, 4604771, 4604771, 3406077, 4947077, 7290328, 4134251, 4122081, 2743347, 2196072]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 135191712, 135191712, 135191712, 90119494, 90119494, 90119494, 135191712, 90119494, 90119494, 90119494, 135191712, 84128892, 58853408, 97454775, 97454810, 141897084, 173686285],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2881829, 2881829, 2881829, 4419224, 4419224, 4419224, 2881829, 4419224, 4419224, 4419224, 2881829, 4747462, 6866371, 4071212, 4071210, 2734485, 2192737]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 86762952, 86762952, 86762952, 126302713, 86762952, 86762952, 86762952, 103936881, 80995473, 55669459, 96041417, 96331325, 141512955, 173423489],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 4590701, 4590701, 4590701, 3094264, 4590701, 4590701, 4590701, 3797018, 4933942, 7269857, 4130997, 4118734, 2742926, 2195913]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 143879974, 143879974, 143879974, 91637340, 91637340, 91637340, 143879974, 91637340, 91637340, 91637340, 143879974, 85545841, 61965455, 97962821, 97962856, 142272538, 173943146],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2690912, 2690912, 2690912, 4342511, 4342511, 4342511, 2690912, 4342511, 4342511, 4342511, 2690912, 4663135, 6509953, 4049721, 4049720, 2726234, 2189633]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 86844145, 86844145, 86844145, 126455186, 86844145, 86844145, 86844145, 126455186, 81071269, 55724073, 96067833, 96358501, 141519544, 173427997],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 4585869, 4585869, 4585869, 3089992, 4585869, 4585869, 4585869, 3089992, 4929431, 7262827, 4129880, 4117584, 2742781, 2195859]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 93583006, 93583006, 93583006, 139110139, 93583006, 93583006, 93583006, 139110139, 87362170, 60256948, 98260368, 98614099, 142066414, 173802130],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 4244177, 4244177, 4244177, 2795725, 4244177, 4244177, 4244177, 2795725, 4558580, 6704453, 4037135, 4022172, 2730764, 2191337]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 149643065, 149643065, 141420918, 79686083, 79686083, 79686083, 149643065, 79686083, 79686083, 79686083, 149643065, 74389031, 96587170, 93962556, 93962590, 146449489, 176800742],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2578600, 2578600, 2744948, 5018836, 5018836, 5018836, 2578600, 5018836, 5018836, 5018836, 2578600, 5389378, 4107912, 4224994, 4224992, 2634450, 2155097]⟩,
⟨0,295508216056,0,0,0,0,0,[202924353, 202924353, 146945235, 170456466, 202924353, 202924353, 250671239, 170456466, 250671239, 170456466, 250671239, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 189435162, 105328673, 120061388, 135212291, 147504111, 177522246],[1839373, 1839373, 2623556, 2231772, 1839373, 1839373, 1445925, 2231772, 1445925, 2231772, 1445925, 1839373, 2231772, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 2002400, 3748594, 3269127, 2881377, 2614243, 2146377]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 166171541, 166171541, 157041236, 88487624, 88487624, 88487624, 166171541, 88487624, 88487624, 88487624, 146945235, 82605499, 77632559, 96908564, 96908598, 144162702, 175236273],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2303175, 2303175, 2455319, 4501699, 4501699, 4501699, 2303175, 4501699, 4501699, 4501699, 2623556, 4838124, 5160977, 4094317, 4094315, 2684700, 2174004]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 164801783, 164801783, 155746740, 87758217, 87758217, 87758217, 129133695, 87758217, 87758217, 87758217, 129133695, 81924578, 76039960, 96664421, 96664455, 143970562, 175104823],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2326000, 2326000, 2476890, 4538564, 4538564, 4538564, 3014949, 4538564, 4538564, 4538564, 3014949, 4878648, 5271215, 4104644, 4104643, 2688922, 2175593]⟩,
⟨58839,126402814896,15723780925,0,0,0,0,[141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 95086596, 95086596, 95086596, 141933741, 95086596, 95086596, 95086596, 141933741, 88765810, 61268334, 98749571, 99117373, 142188433, 173885608],[2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 4171386, 4171386, 4171386, 2733679, 4171386, 4171386, 4171386, 2733679, 4487640, 6587775, 4016442, 4000884, 2728082, 2190328]⟩]
private theorem success : checkAll pk2_29_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_24_0 lg mn ≤ 103823740704735267 := by decide +kernel
theorem cert : Cert pk2_29_24_24_0 ![5000000000000,1490000000000,0,0] 103823740704735267 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_24_0 103823740704735267 ≤ 106161874483843278 := by decide +kernel
end pk2_29_24_24_0_v

namespace pk2_29_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7791901190,3824732767,415576691],fun i => ([![0,0,0,0],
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
![0,6587587198,0,0],
![0,0,0,317422821],
![422650337782,282979146860,5459075023,960104731],
![5790673600103,210579925510,59476254344,982690574],
![41616449437086,0,0,0],
![0,708374127478,56762201540,0],
![38408058643611,239518410913,18539301940,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2060310425418,126403600726,24412618558,470193571]
  | some i => match i.val with
    | 1 => ![379917954010,113882765401,9823265961,451680682]
    | 3 => ![375235368612,113882765401,9823265889,457173631]
    | 4 => ![375235368612,113882765401,9823265889,457173631]
    | 5 => ![1826965646331,121996596998,21647719858,534353699]
    | 7 => ![1962443050779,123679672425,22808244393,505448239]
    | 9 => ![1833410278389,122087294478,21724081419,532214191]
    | 10 => ![2088561803919,124512055795,23298508747,494675191]
    | 12 => ![1835623589379,122118443129,21750307078,531479407]
    | 13 => ![2019322818411,125579039640,23926958676,480865483]
    | 15 => ![3491641414329,119584600529,19438252554,598773719]
    | 16 => ![3845899683418,295508996399,59244213757,383865567]
    | 17 => ![2723486940418,122784771582,22281150683,517030719]
    | 18 => ![2658945121704,122469146819,22045552248,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79671320, 79671320, 79671320, 61759600, 61759600, 61759600, 79671320, 61759600, 61759600, 61759600, 79671320, 57654193, 38966569, 87962293, 87962308, 145831568, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5019858, 5019858, 5019858, 6531101, 6531101, 6531101, 5019858, 6531101, 6531101, 6531101, 5019858, 7014359, 10470719, 4528250, 4528249, 2648028, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 87906405, 87962308, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4531074, 4528249, 2648334, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 87906405, 87962308, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4531074, 4528249, 2648334, 2140808]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 86526538, 86526538, 86526538, 125858749, 86526538, 86526538, 86526538, 125858749, 80774774, 55510436, 95964498, 96252175, 147827509, 179358039],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 4604771, 4604771, 4604771, 3106703, 4604771, 4604771, 4604771, 3106703, 4947077, 7290328, 4134251, 4122082, 2608854, 2124190]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 135191712, 135191712, 135191712, 90119494, 90119494, 90119494, 135191712, 90119494, 90119494, 90119494, 135191712, 84128892, 58853408, 97454775, 97454791, 148230824, 179633960],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2881829, 2881829, 2881829, 4419224, 4419224, 4419224, 2881829, 4419224, 4419224, 4419224, 2881829, 4747462, 6866371, 4071212, 4071211, 2602133, 2120855]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 86762952, 86762952, 86762952, 126302713, 86762952, 86762952, 86762952, 126302713, 80995473, 55669459, 96041417, 96331306, 147846695, 179371164],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 4590701, 4590701, 4590701, 3094264, 4590701, 4590701, 4590701, 3094264, 4933942, 7269857, 4130997, 4118735, 2608534, 2124031]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 143879974, 143879974, 143879974, 91637340, 91637340, 91637340, 143879974, 91637340, 91637340, 91637340, 143879974, 85545841, 61965455, 97962821, 97962837, 148606278, 179890821],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2690912, 2690912, 2690912, 4342511, 4342511, 4342511, 2690912, 4342511, 4342511, 4342511, 2690912, 4663135, 6509953, 4049721, 4049721, 2595877, 2117751]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 86844145, 86844145, 86844145, 126455186, 86844145, 86844145, 86844145, 126455186, 81071269, 55724073, 96067833, 96358483, 147853284, 179375672],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 4585869, 4585869, 4585869, 3089992, 4585869, 4585869, 4585869, 3089992, 4929431, 7262827, 4129880, 4117585, 2608425, 2123977]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 93583006, 93583006, 93583006, 139110139, 93583006, 93583006, 93583006, 103936881, 87362170, 60256948, 98260368, 98614080, 148400154, 179749805],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 4244177, 4244177, 4244177, 2795725, 4244177, 4244177, 4244177, 3797018, 4558580, 6704453, 4037135, 4022173, 2599312, 2119455]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 149643065, 149643065, 141420918, 79686083, 79686083, 79686083, 149643065, 79686083, 79686083, 79686083, 149643065, 74389031, 96587170, 93962556, 93962571, 152783229, 182748417],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2578600, 2578600, 2744948, 5018836, 5018836, 5018836, 2578600, 5018836, 5018836, 5018836, 2578600, 5389378, 4107912, 4224994, 4224993, 2526273, 2083214]⟩,
⟨0,295508216056,0,0,0,0,0,[202924353, 250671239, 170456466, 170456466, 202924353, 202924353, 170456466, 250671239, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 105328673, 120061388, 135212272, 153837851, 183469921],[1839373, 1445925, 2231772, 2231772, 1839373, 1839373, 2231772, 1445925, 2231772, 1839373, 1839373, 2231772, 1839373, 1839373, 2231772, 1839373, 1839373, 1839373, 2231772, 2231772, 3748594, 3269127, 2881377, 2508700, 2074495]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 166171541, 166171541, 157041236, 88487624, 88487624, 88487624, 166171541, 88487624, 88487624, 88487624, 129133695, 82605499, 77632559, 96908564, 96908580, 150496442, 181183948],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2303175, 2303175, 2455319, 4501699, 4501699, 4501699, 2303175, 4501699, 4501699, 4501699, 3014949, 4838124, 5160977, 4094317, 4094316, 2564380, 2102122]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 164801783, 164801783, 155746740, 87758217, 87758217, 87758217, 164801783, 87758217, 87758217, 87758217, 129133695, 81924578, 76039960, 96664421, 96664436, 150304302, 181052498],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2326000, 2326000, 2476890, 4538564, 4538564, 4538564, 2326000, 4538564, 4538564, 4538564, 3014949, 4878648, 5271215, 4104644, 4104643, 2567582, 2103711]⟩,
⟨58839,126402814896,15723780925,0,0,0,0,[141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 95086596, 95086596, 95086596, 129133695, 95086596, 95086596, 95086596, 141933741, 88765810, 61268334, 98749571, 99117355, 148522173, 179833283],[2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 4171386, 4171386, 4171386, 3014949, 4171386, 4171386, 4171386, 2733679, 4487640, 6587775, 4016442, 4000885, 2597278, 2118446]⟩]
private theorem success : checkAll pk2_29_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_8_0 lg mn ≤ 105775942089861828 := by decide +kernel
theorem cert : Cert pk2_29_24_8_0 ![5000000000000,1490000000000,0,0] 105775942089861828 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_8_0 105775942089861828 ≤ 108114075868969839 := by decide +kernel
end pk2_29_24_8_0_v

namespace pk2_29_25_0_0_v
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
![233569003416,221964104873,654118552,1668271667],
![6386292467792,232499454138,71409646984,0],
![40905757438182,0,0,0],
![0,712687851472,67124540584,0],
![38408058643610,239531111227,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1926896429944,123719668398,22831799164,504930691]
  | some i => match i.val with
    | 1 => ![379918035611,113882893145,9823266167,451680280]
    | 3 => ![375235368612,113920994006,9814682870,457173444]
    | 4 => ![375235368612,113920994006,9814682870,457173444]
    | 5 => ![1826965646332,121996596998,21647719599,543145890]
    | 7 => ![1962443050780,123679672425,22808244564,505448239]
    | 9 => ![1833410278390,122087294478,21724081381,540563550]
    | 10 => ![2088561803920,124512055795,23298508954,494675191]
    | 12 => ![1835623589380,122118443129,21750306819,539676715]
    | 13 => ![2019322818412,125579039640,23926958889,480865483]
    | 15 => ![2904233917780,119584604544,19438252704,621877345]
    | 16 => ![3524231504740,245330703244,47863250602,383865567]
    | 17 => ![2226449623404,122784773103,22281150424,517030719]
    | 18 => ![2169438862384,122469146819,22045552057,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 100624369, 100624369, 100624369, 65032369, 65032369, 65032369, 100624369, 65032369, 65032369, 65032369, 100624369, 60709408, 41806058, 96444724, 96444739, 145831568, 177992547],[5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 3937138, 3937138, 3937138, 6194893, 6194893, 6194893, 3937138, 6194893, 6194893, 6194893, 3937138, 6652255, 9747562, 4113937, 4113937, 2648028, 2140693]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 96388836, 96435845, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4116301, 4114313, 2648334, 2140808]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 96388836, 96435845, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4116301, 4114313, 2648334, 2140808]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 146811798, 146811798, 146811798, 89747451, 89747451, 89747451, 146811798, 89747451, 89747451, 89747451, 146811798, 83781580, 58349925, 104446929, 104717249, 147827509, 179358039],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2626488, 2626488, 2626488, 4438027, 4438027, 4438027, 2626488, 4438027, 4438027, 4438027, 2626488, 4768132, 6924796, 3779272, 3769867, 2608854, 2124190]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 156144761, 156144761, 156144761, 93340407, 93340407, 93340407, 146945235, 93340407, 93340407, 93340407, 156144761, 87135698, 61692897, 105919850, 105919865, 148230824, 179633960],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2470258, 2470258, 2470258, 4256438, 4256438, 4256438, 2623556, 4256438, 4256438, 4256438, 2470258, 4570026, 6538796, 3728026, 3728025, 2602133, 2120855]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 147255762, 147255762, 147255762, 89983865, 89983865, 89983865, 147255762, 89983865, 89983865, 89983865, 147255762, 84002279, 58508948, 104523848, 104796380, 147846695, 179371164],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2618382, 2618382, 2618382, 4426079, 4426079, 4426079, 2618382, 4426079, 4426079, 4426079, 2618382, 4754998, 6906109, 3776596, 3767114, 2608534, 2124031]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 164833023, 164833023, 164833023, 94858253, 94858253, 94858253, 164833023, 94858253, 94858253, 94858253, 164833023, 88552647, 64804944, 106427896, 106427911, 148606278, 179890821],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2325479, 2325479, 2325479, 4181045, 4181045, 4181045, 2325479, 4181045, 4181045, 4181045, 2325479, 4498413, 6218256, 3710350, 3710349, 2595877, 2117751]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 147408235, 147408235, 147408235, 90065058, 90065058, 90065058, 147408235, 90065058, 90065058, 90065058, 129133695, 84078075, 58563562, 104550264, 104823557, 147853284, 179375672],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2615841, 2615841, 2615841, 4421975, 4421975, 4421975, 2615841, 4421975, 4421975, 4421975, 3014949, 4750487, 6899808, 3775677, 3766168, 2608425, 2123977]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 160063188, 160063188, 160063188, 96803919, 96803919, 96803919, 160063188, 96803919, 96803919, 96803919, 160063188, 90368976, 63096437, 106742799, 107079155, 148400154, 179749805],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2404962, 2404962, 2404962, 4098743, 4098743, 4098743, 2404962, 4098743, 4098743, 4098743, 2404962, 4406615, 6393769, 3699393, 3687691, 2599312, 2119455]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 155691672, 155691672, 147137185, 82906996, 82906996, 82906996, 155691672, 82906996, 82906996, 82906996, 155691672, 77395837, 84932074, 102427630, 102427646, 151034524, 181552068],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2477808, 2477808, 2620357, 4820181, 4820181, 4820181, 2477808, 4820181, 4820181, 4820181, 2477808, 5177363, 4699663, 3860859, 3860859, 2555413, 2097673]⟩,
⟨0,245329922901,0,0,0,0,0,[202924353, 242782547, 202924353, 170456466, 242782547, 170456466, 202924353, 202924353, 170456466, 202924353, 250671239, 170910086, 170910086, 170910086, 202924353, 170910086, 170910086, 170910086, 170456466, 159549010, 100230837, 124704566, 131883602, 152880249, 182814792],[1839373, 1510930, 1839373, 2231772, 1510930, 2231772, 1839373, 1839373, 2231772, 1839373, 1445925, 2226290, 2226290, 2226290, 1839373, 2226290, 2226290, 2226290, 2231772, 2413531, 3953784, 3139039, 2954522, 2524657, 2082412]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 172220148, 172220148, 162757503, 91708537, 91708537, 91708537, 172220148, 91708537, 91708537, 91708537, 170456466, 85612305, 68207399, 105373638, 105373654, 149016768, 180171652],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2210457, 2210457, 2360065, 4338913, 4338913, 4338913, 2210457, 4338913, 4338913, 4338913, 2231772, 4659180, 5900234, 3747030, 3747029, 2589037, 2114357]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 170404609, 170404609, 161463006, 90979130, 90979130, 90979130, 170404609, 90979130, 90979130, 90979130, 146945235, 84931385, 66800629, 105129495, 105129510, 148847048, 180055540],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2232636, 2232636, 2381636, 4375778, 4375778, 4375778, 2232636, 4375778, 4375778, 4375778, 2623556, 4699704, 6028006, 3755524, 3755524, 2591865, 2115760]⟩,
⟨52591,123718879039,11846492515,0,0,0,0,[132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 153695982, 153695982, 153695982, 93413332, 93413332, 93413332, 153695982, 93413332, 93413332, 93413332, 153695982, 87203775, 60815769, 105639648, 105944274, 148125002, 179561564],[2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2511064, 2511064, 2511064, 4252752, 4252752, 4252752, 2511064, 4252752, 4252752, 4252752, 2511064, 4566586, 6639985, 3737775, 3727176, 2603897, 2121730]⟩]
private theorem success : checkAll pk2_29_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_0_0 lg mn ≤ 104859795565843184 := by decide +kernel
theorem cert : Cert pk2_29_25_0_0 ![5000000000000,1490000000000,0,0] 104859795565843184 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_0_0 104859795565843184 ≤ 107135438638377927 := by decide +kernel
end pk2_29_25_0_0_v

namespace pk2_29_25_16_0_v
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
![0,0,0,0],
![0,8625497443,0,300729966],
![233569003416,221964104873,72018416708,850350607],
![6386292467792,232505002911,0,819839322],
![38778190834782,0,0,0],
![0,968207350821,61816981911,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1926896429944,123719668398,22831799476,504930691]
  | some i => match i.val with
    | 1 => ![379918035611,113882812875,9823266187,451680438]
    | 3 => ![375235368612,113920905116,9814682870,457173505]
    | 4 => ![375235368612,113920905116,9814682870,457173505]
    | 5 => ![1826965646332,121996596998,21647719527,541227628]
    | 7 => ![1962443050780,123679672425,22808244355,505448239]
    | 9 => ![1833410278390,122087294478,21724081766,538645288]
    | 10 => ![2088561803920,124512055795,23298508709,494675191]
    | 12 => ![1835623589380,122118443129,21750306797,537758453]
    | 13 => ![2019322818412,125579039640,23926958676,480865483]
    | 15 => ![2904233917780,119584620345,19438252847,621877503]
    | 16 => ![3536401270420,170684761806,47716731417,316372939]
    | 17 => ![2226449623404,122784773103,22281150567,517030719]
    | 18 => ![2169438862384,122469146819,22045552216,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 100624369, 100624369, 100624369, 65032369, 65032369, 65032369, 100624369, 65032369, 65032369, 65032369, 100624369, 60709408, 41806058, 96397730, 96397765, 139497828, 172044872],[5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 3937138, 3937138, 3937138, 6194893, 6194893, 6194893, 3937138, 6194893, 6194893, 6194893, 3937138, 6652255, 9747562, 4115925, 4115924, 2787206, 2212575]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 96388836, 96388870, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 96388836, 96388870, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 146811798, 146811798, 146811798, 89747451, 89747451, 89747451, 146811798, 89747451, 89747451, 89747451, 146811798, 83781580, 58349925, 104446929, 104670274, 141493769, 173410364],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2626488, 2626488, 2626488, 4438027, 4438027, 4438027, 2626488, 4438027, 4438027, 4438027, 2626488, 4768132, 6924796, 3779272, 3771501, 2743347, 2196072]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 156144761, 156144761, 156144761, 93340407, 93340407, 93340407, 156144761, 93340407, 93340407, 93340407, 156144761, 87135698, 61692897, 105872856, 105872890, 141897084, 173686285],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2470258, 2470258, 2470258, 4256438, 4256438, 4256438, 2470258, 4256438, 4256438, 4256438, 2470258, 4570026, 6538796, 3729661, 3729660, 2734485, 2192737]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 146945235, 147255762, 147255762, 89983865, 89983865, 89983865, 147255762, 89983865, 89983865, 89983865, 146945235, 84002279, 58508948, 104523848, 104749406, 141512955, 173423489],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2623556, 2618382, 2618382, 4426079, 4426079, 4426079, 2618382, 4426079, 4426079, 4426079, 2623556, 4754998, 6906109, 3776596, 3768748, 2742926, 2195913]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 164833023, 164833023, 164833023, 94858253, 94858253, 94858253, 164833023, 94858253, 94858253, 94858253, 164833023, 88552647, 64804944, 106380902, 106380936, 142272538, 173943146],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2325479, 2325479, 2325479, 4181045, 4181045, 4181045, 2325479, 4181045, 4181045, 4181045, 2325479, 4498413, 6218256, 3711985, 3711984, 2726234, 2189633]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 147408235, 147408235, 147408235, 90065058, 90065058, 90065058, 147408235, 90065058, 90065058, 90065058, 147408235, 84078075, 58563562, 104550264, 104776582, 141519544, 173427997],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2615841, 2615841, 2615841, 4421975, 4421975, 4421975, 2615841, 4421975, 4421975, 4421975, 2615841, 4750487, 6899808, 3775677, 3767803, 2742781, 2195859]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 160063188, 160063188, 160063188, 96803919, 96803919, 96803919, 160063188, 96803919, 96803919, 96803919, 160063188, 90368976, 63096437, 106742799, 107032180, 142066414, 173802130],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2404962, 2404962, 2404962, 4098743, 4098743, 4098743, 2404962, 4098743, 4098743, 4098743, 2404962, 4406615, 6393769, 3699393, 3689325, 2730764, 2191337]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 155691672, 155691672, 147137185, 82906996, 82906996, 82906996, 155691672, 82906996, 82906996, 82906996, 155691672, 77395837, 84932074, 102380637, 102380671, 144700784, 175604393],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2477808, 2477808, 2620357, 4820181, 4820181, 4820181, 2477808, 4820181, 4820181, 4820181, 2477808, 5177363, 4699663, 3862847, 3862846, 2672876, 2169555]⟩,
⟨0,170683966836,0,0,0,0,0,[243620913, 243620913, 243620913, 243620913, 243620913, 243620913, 202924353, 202924353, 250671239, 250671239, 250671239, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159125545, 100531131, 124849817, 131684794, 146582738, 176891903],[1504022, 1504022, 1504022, 1504022, 1504022, 1504022, 1839373, 1839373, 1445925, 1445925, 1445925, 2231772, 2231772, 2231772, 1839373, 2231772, 2231772, 2231772, 1839373, 2420587, 3941082, 3134970, 2958891, 2631522, 2153995]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 172220148, 170456466, 162757503, 91708537, 91708537, 91708537, 172220148, 91708537, 91708537, 91708537, 170456466, 85612305, 68207399, 105326645, 105326679, 142683028, 174223977],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2210457, 2231772, 2360065, 4338913, 4338913, 4338913, 2210457, 4338913, 4338913, 4338913, 2231772, 4659180, 5900234, 3748665, 3748664, 2717214, 2186239]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 170404609, 170404609, 161463006, 90979130, 90979130, 90979130, 146945235, 90979130, 90979130, 90979130, 170404609, 84931385, 66800629, 105082501, 105082536, 142513308, 174107865],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2232636, 2232636, 2381636, 4375778, 4375778, 4375778, 2623556, 4375778, 4375778, 4375778, 2232636, 4699704, 6028006, 3757159, 3757158, 2720944, 2187642]⟩,
⟨52591,123718879039,11846492515,0,0,0,0,[132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 153695982, 153695982, 153695982, 93413332, 93413332, 93413332, 153695982, 93413332, 93413332, 93413332, 129133695, 87203775, 60815769, 105639648, 105897300, 141791262, 173613889],[2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2511064, 2511064, 2511064, 4252752, 4252752, 4252752, 2511064, 4252752, 4252752, 4252752, 3014949, 4566586, 6639985, 3737775, 3728810, 2736810, 2193612]⟩]
private theorem success : checkAll pk2_29_25_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_16_0 lg mn ≤ 102933982247539167 := by decide +kernel
theorem cert : Cert pk2_29_25_16_0 ![5000000000000,1490000000000,0,0] 102933982247539167 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_16_0 102933982247539167 ≤ 105209625320073910 := by decide +kernel
end pk2_29_25_16_0_v

namespace pk2_29_25_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7753555698,3841482014,414417335],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![304154465580,11751011881,7340729899,0],
![0,0,0,0],
![0,0,0,0],
![0,79970601383,0,1134854348],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8625497443,0,300729966],
![233569003416,221964104873,72018416708,1670189929],
![6386292467792,232505002911,0,0],
![0,0,0,0],
![40905757438182,952213413926,47703905282,0],
![38408058643610,0,19465984130,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1784231927420,121268085146,21034402003,558352518]
  | some i => match i.val with
    | 1 => ![379918035611,113882893145,9823266167,451680438]
    | 3 => ![375235368612,113920905116,9814683308,457173444]
    | 4 => ![375235368612,113920905116,9814683308,457173444]
    | 5 => ![1826965646332,121996596998,21647719527,541227628]
    | 7 => ![1962443050780,123679672425,22808244622,505448239]
    | 9 => ![1833410278390,122087294478,21724081597,538645288]
    | 10 => ![2088561803920,124512055795,23298509012,494675191]
    | 12 => ![1835623589380,122118443129,21750306797,537758453]
    | 13 => ![2019322818412,125579039640,23926958661,480865483]
    | 15 => ![2669679232420,119584620345,19438252847,621877503]
    | 16 => ![3294032971350,227365767979,44543870042,383865567]
    | 17 => ![2027980229956,122784770365,22281150567,517030719]
    | 18 => ![1973976574426,122469146819,22045552057,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 100624369, 100624369, 100624369, 65032369, 65032369, 65032369, 100624369, 65032369, 65032369, 65032369, 100624369, 60709408, 41806058, 96397730, 96397746, 145831568, 177992547],[5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 3937138, 3937138, 3937138, 6194893, 6194893, 6194893, 3937138, 6194893, 6194893, 6194893, 3937138, 6652255, 9747562, 4115925, 4115924, 2648028, 2140693]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 96388836, 96388852, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 96388836, 96388852, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 146811798, 146811798, 146811798, 89747451, 89747451, 89747451, 146811798, 89747451, 89747451, 89747451, 146811798, 83781580, 58349925, 104446929, 104670255, 147827509, 179358039],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2626488, 2626488, 2626488, 4438027, 4438027, 4438027, 2626488, 4438027, 4438027, 4438027, 2626488, 4768132, 6924796, 3779272, 3771502, 2608854, 2124190]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 156144761, 156144761, 156144761, 93340407, 93340407, 93340407, 156144761, 93340407, 93340407, 93340407, 129133695, 87135698, 61692897, 105872856, 105872872, 148230824, 179633960],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2470258, 2470258, 2470258, 4256438, 4256438, 4256438, 2470258, 4256438, 4256438, 4256438, 3014949, 4570026, 6538796, 3729661, 3729660, 2602133, 2120855]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 147255762, 147255762, 147255762, 89983865, 89983865, 89983865, 147255762, 89983865, 89983865, 89983865, 115173298, 84002279, 58508948, 104523848, 104749387, 147846695, 179371164],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2618382, 2618382, 2618382, 4426079, 4426079, 4426079, 2618382, 4426079, 4426079, 4426079, 3406077, 4754998, 6906109, 3776596, 3768749, 2608534, 2124031]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 164833023, 164833023, 164833023, 94858253, 94858253, 94858253, 164833023, 94858253, 94858253, 94858253, 164833023, 88552647, 64804944, 106380902, 106380918, 148606278, 179890821],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2325479, 2325479, 2325479, 4181045, 4181045, 4181045, 2325479, 4181045, 4181045, 4181045, 2325479, 4498413, 6218256, 3711985, 3711984, 2595877, 2117751]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 147408235, 147408235, 147408235, 90065058, 90065058, 90065058, 147408235, 90065058, 90065058, 90065058, 129133695, 84078075, 58563562, 104550264, 104776563, 147853284, 179375672],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2615841, 2615841, 2615841, 4421975, 4421975, 4421975, 2615841, 4421975, 4421975, 4421975, 3014949, 4750487, 6899808, 3775677, 3767803, 2608425, 2123977]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 160063188, 160063188, 160063188, 96803919, 96803919, 96803919, 160063188, 96803919, 96803919, 96803919, 160063188, 90368976, 63096437, 106742799, 107032161, 148400154, 179749805],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2404962, 2404962, 2404962, 4098743, 4098743, 4098743, 2404962, 4098743, 4098743, 4098743, 2404962, 4406615, 6393769, 3699393, 3689326, 2599312, 2119455]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 155691672, 155691672, 147137185, 82906996, 82906996, 82906996, 155691672, 82906996, 82906996, 82906996, 155691672, 77395837, 79144315, 102380637, 102380652, 150336257, 181074360],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2477808, 2477808, 2620357, 4820181, 4820181, 4820181, 2477808, 4820181, 4820181, 4820181, 2477808, 5177363, 5056336, 3862847, 3862847, 2567049, 2103447]⟩,
⟨0,227364987636,0,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 226924286, 202924353, 170456466, 226924286, 202924353, 202924353, 202924353, 160633366, 160633366, 160633366, 202924353, 160633366, 160633366, 160633366, 247877336, 149955425, 94550570, 121957042, 128396836, 152194951, 182345956],[2231772, 1839373, 2231772, 1839373, 1641607, 1839373, 2231772, 1641607, 1839373, 1839373, 1839373, 2395461, 2395461, 2395461, 1839373, 2395461, 2395461, 2395461, 1468947, 2573395, 4195275, 3216017, 3035593, 2536076, 2088079]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 160659595, 160659595, 160659595, 91708537, 91708537, 91708537, 160659595, 91708537, 91708537, 91708537, 160659595, 85612305, 63310064, 105326645, 105326660, 148425927, 179767437],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2395024, 2395024, 2395024, 4338913, 4338913, 4338913, 2395024, 4338913, 4338913, 4338913, 2395024, 4659180, 6371823, 3748665, 3748664, 2598882, 2119242]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 156939310, 156939310, 156939310, 90979130, 90979130, 90979130, 156939310, 90979130, 90979130, 90979130, 146945235, 84931385, 61977496, 105082501, 105082517, 148265159, 179657450],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2457018, 2457018, 2457018, 4375778, 4375778, 4375778, 2457018, 4375778, 4375778, 4375778, 2623556, 4699704, 6508716, 3757159, 3757159, 2601561, 2120571]⟩,
⟨45487,121267292951,7307507225,0,0,0,0,[122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 143867886, 143867886, 143867886, 87848635, 87848635, 87848635, 143867886, 87848635, 87848635, 87848635, 129133695, 82008986, 57295445, 103936881, 104034693, 147700291, 179271005],[3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 2691178, 2691178, 2691178, 4533994, 4533994, 4533994, 2691178, 4533994, 4533994, 4533994, 3014949, 4873625, 7060541, 3797018, 3793615, 2610974, 2125242]⟩]
private theorem success : checkAll pk2_29_25_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_1_0 lg mn ≤ 103858663095722385 := by decide +kernel
theorem cert : Cert pk2_29_25_1_0 ![5000000000000,1490000000000,0,0] 103858663095722385 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_1_0 103858663095722385 ≤ 106134306168257128 := by decide +kernel
end pk2_29_25_1_0_v

namespace pk2_29_25_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7791901190,3824732767,415576691],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9278269957,6300369399,0],
![0,0,0,0],
![0,0,0,46358142],
![0,49699464188,0,1195932000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,317422821],
![0,6587587198,0,0],
![422650337782,282979146860,777324105,960104731],
![5790673600103,210579925510,64158005263,982690574],
![39488882833686,0,0,0],
![0,963886475285,69948595980,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1926896429944,123719668398,22831799164,504930691]
  | some i => match i.val with
    | 1 => ![379917954010,113882685132,9823265960,451680682]
    | 3 => ![375235368612,113882685132,9823265889,457173631]
    | 4 => ![375235368612,113882685132,9823265889,457173631]
    | 5 => ![1826965646331,121996596998,21647719565,534353699]
    | 7 => ![1962443050779,123679672425,22808244466,505448239]
    | 9 => ![1833410278389,122087294478,21724081441,532214191]
    | 10 => ![2088561803919,124512055795,23298508856,494675191]
    | 12 => ![1835623589379,122118443129,21750306835,531479407]
    | 13 => ![2019322818411,125579039640,23926958676,480865483]
    | 15 => ![2904233917779,119584600969,19438252547,598773719]
    | 16 => ![3436355784964,174540513840,48921243955,383865567]
    | 17 => ![2226449623404,122784770365,22281150415,517030719]
    | 18 => ![2169438862384,122469146819,22045552247,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79671320, 79671320, 79671320, 61759600, 61759600, 61759600, 79671320, 61759600, 61759600, 61759600, 79671320, 57654193, 38966569, 87962293, 87962327, 139497828, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5019858, 5019858, 5019858, 6531101, 6531101, 6531101, 5019858, 6531101, 6531101, 6531101, 5019858, 7014359, 10470719, 4528250, 4528248, 2787206, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 87906405, 87962327, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4531074, 4528248, 2787512, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 87906405, 87962327, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4531074, 4528248, 2787512, 2212690]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 86526538, 86526538, 86526538, 115173298, 86526538, 86526538, 86526538, 125858749, 80774774, 55510436, 95964498, 96252193, 141493769, 173410364],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 4604771, 4604771, 4604771, 3406077, 4604771, 4604771, 4604771, 3106703, 4947077, 7290328, 4134251, 4122081, 2743347, 2196072]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 135191712, 135191712, 135191712, 90119494, 90119494, 90119494, 135191712, 90119494, 90119494, 90119494, 135191712, 84128892, 58853408, 97454775, 97454810, 141897084, 173686285],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2881829, 2881829, 2881829, 4419224, 4419224, 4419224, 2881829, 4419224, 4419224, 4419224, 2881829, 4747462, 6866371, 4071212, 4071210, 2734485, 2192737]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 86762952, 86762952, 86762952, 126302713, 86762952, 86762952, 86762952, 126302713, 80995473, 55669459, 96041417, 96331325, 141512955, 173423489],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 4590701, 4590701, 4590701, 3094264, 4590701, 4590701, 4590701, 3094264, 4933942, 7269857, 4130997, 4118734, 2742926, 2195913]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 143879974, 143879974, 143879974, 91637340, 91637340, 91637340, 143879974, 91637340, 91637340, 91637340, 143879974, 85545841, 61965455, 97962821, 97962856, 142272538, 173943146],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2690912, 2690912, 2690912, 4342511, 4342511, 4342511, 2690912, 4342511, 4342511, 4342511, 2690912, 4663135, 6509953, 4049721, 4049720, 2726234, 2189633]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 86844145, 86844145, 86844145, 126455186, 86844145, 86844145, 86844145, 115173298, 81071269, 55724073, 96067833, 96358501, 141519544, 173427997],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 4585869, 4585869, 4585869, 3089992, 4585869, 4585869, 4585869, 3406077, 4929431, 7262827, 4129880, 4117584, 2742781, 2195859]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 93583006, 93583006, 93583006, 139110139, 93583006, 93583006, 93583006, 139110139, 87362170, 60256948, 98260368, 98614099, 142066414, 173802130],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 4244177, 4244177, 4244177, 2795725, 4244177, 4244177, 4244177, 2795725, 4558580, 6704453, 4037135, 4022172, 2730764, 2191337]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 149643065, 149643065, 141420918, 79686083, 79686083, 79686083, 149643065, 79686083, 79686083, 79686083, 149643065, 74389031, 82092585, 93962556, 93962590, 144700784, 175604393],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2578600, 2578600, 2744948, 5018836, 5018836, 5018836, 2578600, 5018836, 5018836, 5018836, 2578600, 5389378, 4868650, 4224994, 4224992, 2672876, 2169555]⟩,
⟨0,174539720429,0,0,0,0,0,[170456466, 202924353, 202924353, 236728835, 170456466, 236728835, 170456466, 236728835, 236728835, 170456466, 202924353, 170964694, 146945235, 170964694, 202924353, 170964694, 170964694, 170964694, 202924353, 159599989, 95222970, 115173298, 124514913, 146284904, 176688144],[2231772, 1839373, 1839373, 1560814, 2231772, 1560814, 2231772, 1560814, 1560814, 2231772, 1839373, 2225630, 2623556, 2225630, 1839373, 2225630, 2225630, 2225630, 1839373, 2412681, 4165618, 3406077, 3144353, 2638066, 2156457]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 153379003, 153379003, 153379003, 88487624, 88487624, 88487624, 153379003, 88487624, 88487624, 88487624, 146945235, 82605499, 65367910, 96908564, 96908598, 142683028, 174223977],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2516346, 2516346, 2516346, 4501699, 4501699, 4501699, 2516346, 4501699, 4501699, 4501699, 2623556, 4838124, 6160423, 4094317, 4094315, 2717214, 2186239]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 149451559, 149451559, 149451559, 87758217, 87758217, 87758217, 146945235, 87758217, 87758217, 87758217, 149451559, 81924578, 63961140, 96664421, 96664455, 142513308, 172035335],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2581791, 2581791, 2581791, 4538564, 4538564, 4538564, 2623556, 4538564, 4538564, 4538564, 2581791, 4878648, 6304939, 4104644, 4104643, 2720944, 2212690]⟩,
⟨52591,123718879039,11846492515,0,0,0,0,[132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 90192419, 90192419, 90192419, 132742933, 90192419, 90192419, 90192419, 132742933, 84196969, 57976280, 97157217, 97479219, 141791262, 173613889],[2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 4415538, 4415538, 4415538, 2935639, 4415538, 4415538, 4415538, 2935639, 4743411, 6972896, 4083799, 4070178, 2736810, 2193612]⟩]
private theorem success : checkAll pk2_29_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_24_0 lg mn ≤ 101436083824850981 := by decide +kernel
theorem cert : Cert pk2_29_25_24_0 ![5000000000000,1490000000000,0,0] 101436083824850981 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_24_0 101436083824850981 ≤ 103711726897385724 := by decide +kernel
end pk2_29_25_24_0_v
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

namespace pk2_29_25_25_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7791901190,3824732768,415576691],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9278269957,6300369399,0],
![0,0,0,0],
![0,0,0,46358142],
![0,49699464188,0,1195932000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6587587198,0,317422821],
![0,0,0,0],
![422650337782,493559072369,64935329367,960104731],
![5790673600103,0,0,982690574],
![0,0,0,0],
![39488882833686,733426100816,49732043269,0],
![37615316822010,230460374469,20216552711,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1775204477619,121268085146,21034402041,551537015]
  | some i => match i.val with
    | 1 => ![379917954010,113882685133,9823266092,451680682]
    | 3 => ![375235368612,113882685133,9823265889,457173631]
    | 4 => ![375235368612,113882685133,9823265889,457173631]
    | 5 => ![1826965646331,121996596998,21647719565,534353699]
    | 7 => ![1962443050779,123679672425,22808244467,505448239]
    | 9 => ![1833410278389,122087294478,21724081442,532214191]
    | 10 => ![2088561803919,124512055795,23298508857,494675191]
    | 12 => ![1835623589379,122118443129,21750306835,531479407]
    | 13 => ![2019322818411,125579039640,23926958676,480865483]
    | 15 => ![2669679232419,119584600969,19438252547,598773719]
    | 16 => ![3294130365249,227361658039,44542699182,451252415]
    | 17 => ![2027980236252,122784770365,22281150415,517030719]
    | 18 => ![1973976579192,122469146819,22045552248,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79671320, 79671320, 79671320, 61759600, 61759600, 61759600, 79671320, 61759600, 61759600, 61759600, 79671320, 57654193, 38966569, 87962293, 87962327, 139497828, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5019858, 5019858, 5019858, 6531101, 6531101, 6531101, 5019858, 6531101, 6531101, 6531101, 5019858, 7014359, 10470719, 4528250, 4528248, 2787206, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 87906405, 87962327, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4531074, 4528248, 2787512, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 87906405, 87962327, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4531074, 4528248, 2787512, 2212690]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 86526538, 86526538, 86526538, 115173298, 86526538, 86526538, 86526538, 125858749, 80774774, 55510436, 95964498, 96252193, 141493769, 173410364],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 4604771, 4604771, 4604771, 3406077, 4604771, 4604771, 4604771, 3106703, 4947077, 7290328, 4134251, 4122081, 2743347, 2196072]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 135191712, 135191712, 135191712, 90119494, 90119494, 90119494, 135191712, 90119494, 90119494, 90119494, 129133695, 84128892, 58853408, 97454775, 97454810, 141897084, 173686285],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2881829, 2881829, 2881829, 4419224, 4419224, 4419224, 2881829, 4419224, 4419224, 4419224, 3014949, 4747462, 6866371, 4071212, 4071210, 2734485, 2192737]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 86762952, 86762952, 86762952, 126302713, 86762952, 86762952, 86762952, 126302713, 80995473, 55669459, 96041417, 96331325, 141512955, 173423489],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 4590701, 4590701, 4590701, 3094264, 4590701, 4590701, 4590701, 3094264, 4933942, 7269857, 4130997, 4118734, 2742926, 2195913]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 143879974, 143879974, 143879974, 91637340, 91637340, 91637340, 143879974, 91637340, 91637340, 91637340, 103936881, 85545841, 61965455, 97962821, 97962856, 142272538, 173943146],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2690912, 2690912, 2690912, 4342511, 4342511, 4342511, 2690912, 4342511, 4342511, 4342511, 3797018, 4663135, 6509953, 4049721, 4049720, 2726234, 2189633]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 86844145, 86844145, 86844145, 126455186, 86844145, 86844145, 86844145, 126455186, 81071269, 55724073, 96067833, 96358501, 141519544, 173427997],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 4585869, 4585869, 4585869, 3089992, 4585869, 4585869, 4585869, 3089992, 4929431, 7262827, 4129880, 4117584, 2742781, 2195859]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 93583006, 93583006, 93583006, 139110139, 93583006, 93583006, 93583006, 139110139, 87362170, 60256948, 98260368, 98614099, 142066414, 173802130],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 4244177, 4244177, 4244177, 2795725, 4244177, 4244177, 4244177, 2795725, 4558580, 6704453, 4037135, 4022172, 2730764, 2191337]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 149643065, 149643065, 141420918, 79686083, 79686083, 79686083, 149643065, 79686083, 79686083, 79686083, 149643065, 74389031, 76304826, 93962556, 93962590, 144002517, 175126685],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2578600, 2578600, 2744948, 5018836, 5018836, 5018836, 2578600, 5018836, 5018836, 5018836, 2578600, 5389378, 5252881, 4224994, 4224992, 2688220, 2175329]⟩,
⟨0,227360877696,0,0,0,0,0,[170456466, 226930987, 226930987, 170456466, 202924353, 202924353, 146945235, 202924353, 202924353, 202924353, 226930987, 157408828, 157408828, 157408828, 170456466, 157408828, 157408828, 157408828, 226930987, 146945235, 91713481, 113475772, 119977561, 145861501, 176398479],[2231772, 1641551, 1641551, 2231772, 1839373, 1839373, 2623556, 1839373, 1839373, 1839373, 1641551, 2449194, 2449194, 2449194, 2231772, 2449194, 2449194, 2449194, 1641551, 2623556, 4338663, 3465138, 3271476, 2647370, 2159958]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 139706546, 139706546, 139706546, 88487624, 88487624, 88487624, 139706546, 88487624, 88487624, 88487624, 129133695, 82605499, 60470575, 96908564, 96908598, 142092187, 173819762],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2782620, 2782620, 2782620, 4501699, 4501699, 4501699, 2782620, 4501699, 4501699, 4501699, 3014949, 4838124, 6679808, 4094317, 4094315, 2730197, 2191124]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 135986261, 135986261, 135986261, 87758217, 87758217, 87758217, 129133695, 87758217, 87758217, 87758217, 129133695, 81924578, 59138007, 96664421, 96664455, 141931419, 172035335],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2864370, 2864370, 2864370, 4538564, 4538564, 4538564, 3014949, 4538564, 4538564, 4538564, 3014949, 4878648, 6833538, 4104644, 4104643, 2733730, 2212690]⟩,
⟨45487,121267292951,7307507225,0,0,0,0,[122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 84627722, 84627722, 84627722, 122292949, 84627722, 84627722, 84627722, 122292949, 79002180, 54233202, 95346705, 95616631, 141339677, 173304944],[3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 4717776, 4717776, 4717776, 3206606, 4717776, 4717776, 4717776, 3206606, 5066174, 7470397, 4160384, 4148966, 2746733, 2197346]⟩]
private theorem success : checkAll pk2_29_25_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_25_0 lg mn ≤ 100434416704470677 := by decide +kernel
theorem cert : Cert pk2_29_25_25_0 ![5000000000000,1490000000000,0,0] 100434416704470677 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_25_0 100434416704470677 ≤ 102710059777005420 := by decide +kernel
end pk2_29_25_25_0_v

namespace pk2_29_25_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7791901190,3824732767,415576691],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9278269957,6300369399,46358142],
![0,0,0,0],
![0,0,0,0],
![0,49699464188,0,1195932000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6587587198,0,0],
![0,0,0,317422821],
![422650337782,282979146860,64935329367,1942795305],
![5790673600103,210579925510,0,0],
![0,0,0,0],
![41616449437086,947892538390,75301503480,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1926896429944,123719668398,22831799164,504930691]
  | some i => match i.val with
    | 1 => ![379917954010,113882765402,9823265961,451680682]
    | 3 => ![375235368612,113882765402,9823265889,457173444]
    | 4 => ![375235368612,113882765402,9823265889,457173444]
    | 5 => ![1826965646331,121996596998,21647719858,534353699]
    | 7 => ![1962443050779,123679672425,22808244393,505448239]
    | 9 => ![1833410278389,122087294478,21724081419,532214191]
    | 10 => ![2088561803919,124512055795,23298508747,494675191]
    | 12 => ![1835623589379,122118443129,21750307078,531479407]
    | 13 => ![2019322818411,125579039640,23926958676,480865483]
    | 15 => ![2904233917779,119584600969,19438252547,598773719]
    | 16 => ![3415083026418,249942980986,49177363378,383865567]
    | 17 => ![2226449623404,122784770365,22281150683,517030719]
    | 18 => ![2169438862384,122469146819,22045552248,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79671320, 79671320, 79671320, 61759600, 61759600, 61759600, 79671320, 61759600, 61759600, 61759600, 79671320, 57654193, 38966569, 87962293, 87962308, 145831568, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5019858, 5019858, 5019858, 6531101, 6531101, 6531101, 5019858, 6531101, 6531101, 6531101, 5019858, 7014359, 10470719, 4528250, 4528249, 2648028, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 87906405, 87962308, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4531074, 4528249, 2648334, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 87906405, 87962308, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4531074, 4528249, 2648334, 2140808]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 86526538, 86526538, 86526538, 103936881, 86526538, 86526538, 86526538, 125858749, 80774774, 55510436, 95964498, 96252175, 147827509, 179358039],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 4604771, 4604771, 4604771, 3797018, 4604771, 4604771, 4604771, 3106703, 4947077, 7290328, 4134251, 4122082, 2608854, 2124190]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 135191712, 135191712, 135191712, 90119494, 90119494, 90119494, 135191712, 90119494, 90119494, 90119494, 135191712, 84128892, 58853408, 97454775, 97454791, 148230824, 179633960],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2881829, 2881829, 2881829, 4419224, 4419224, 4419224, 2881829, 4419224, 4419224, 4419224, 2881829, 4747462, 6866371, 4071212, 4071211, 2602133, 2120855]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 86762952, 86762952, 86762952, 126302713, 86762952, 86762952, 86762952, 126302713, 80995473, 55669459, 96041417, 96331306, 147846695, 179371164],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 4590701, 4590701, 4590701, 3094264, 4590701, 4590701, 4590701, 3094264, 4933942, 7269857, 4130997, 4118735, 2608534, 2124031]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 143879974, 143879974, 143879974, 91637340, 91637340, 91637340, 143879974, 91637340, 91637340, 91637340, 143879974, 85545841, 61965455, 97962821, 97962837, 148606278, 179890821],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2690912, 2690912, 2690912, 4342511, 4342511, 4342511, 2690912, 4342511, 4342511, 4342511, 2690912, 4663135, 6509953, 4049721, 4049721, 2595877, 2117751]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 86844145, 86844145, 86844145, 126455186, 86844145, 86844145, 86844145, 126455186, 81071269, 55724073, 96067833, 96358483, 147853284, 179375672],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 4585869, 4585869, 4585869, 3089992, 4585869, 4585869, 4585869, 3089992, 4929431, 7262827, 4129880, 4117585, 2608425, 2123977]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 93583006, 93583006, 93583006, 139110139, 93583006, 93583006, 93583006, 139110139, 87362170, 60256948, 98260368, 98614080, 148400154, 179749805],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 4244177, 4244177, 4244177, 2795725, 4244177, 4244177, 4244177, 2795725, 4558580, 6704453, 4037135, 4022173, 2599312, 2119455]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 149643065, 149643065, 141420918, 79686083, 79686083, 79686083, 149643065, 79686083, 79686083, 79686083, 149643065, 74389031, 82092585, 93962556, 93962571, 151034524, 181552068],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2578600, 2578600, 2744948, 5018836, 5018836, 5018836, 2578600, 5018836, 5018836, 5018836, 2578600, 5389378, 4868650, 4224994, 4224993, 2555413, 2097673]⟩,
⟨0,249942200643,0,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 235263351, 170456466, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 171757633, 171757633, 202924353, 171757633, 171757633, 171757633, 235263351, 160340218, 94698049, 114919396, 124780303, 152555315, 182592494],[2231772, 1839373, 1839373, 2231772, 1572890, 2231772, 1839373, 1839373, 2231772, 1839373, 2231772, 2231772, 2216046, 2216046, 1839373, 2216046, 2216046, 2216046, 1572890, 2400346, 4187822, 3414911, 3136918, 2530071, 2085099]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 153379003, 153379003, 153379003, 88487624, 88487624, 88487624, 153379003, 88487624, 88487624, 88487624, 146945235, 82605499, 65367910, 96908564, 96908580, 149016768, 180171652],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2516346, 2516346, 2516346, 4501699, 4501699, 4501699, 2516346, 4501699, 4501699, 4501699, 2623556, 4838124, 6160423, 4094317, 4094316, 2589037, 2114357]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 149451559, 149451559, 149451559, 87758217, 87758217, 87758217, 146945235, 87758217, 87758217, 87758217, 115173298, 81924578, 63961140, 96664421, 96664436, 148847048, 180055540],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2581791, 2581791, 2581791, 4538564, 4538564, 4538564, 2623556, 4538564, 4538564, 4538564, 3406077, 4878648, 6304939, 4104644, 4104643, 2591865, 2115760]⟩,
⟨52591,123718879039,11846492515,0,0,0,0,[132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 90192419, 90192419, 90192419, 132742933, 90192419, 90192419, 90192419, 132742933, 84196969, 57976280, 97157217, 97479200, 148125002, 179561564],[2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 4415538, 4415538, 4415538, 2935639, 4415538, 4415538, 4415538, 2935639, 4743411, 6972896, 4083799, 4070179, 2603897, 2121730]⟩]
private theorem success : checkAll pk2_29_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_8_0 lg mn ≤ 103388284739945029 := by decide +kernel
theorem cert : Cert pk2_29_25_8_0 ![5000000000000,1490000000000,0,0] 103388284739945029 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_8_0 103388284739945029 ≤ 105663927812479772 := by decide +kernel
end pk2_29_25_8_0_v

namespace pk2_29_28_12_0_v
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
![0,0,0,2595353],
![0,0,0,1536335211],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2929704719,1116276021,0],
![0,0,0,191933282],
![729768195346,273873247293,4915587687,587893958],
![5790673600102,210611080130,62570880562,1202273576],
![41616449437086,0,0,0],
![0,947874084085,75355435326,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1081207624336,102855438410,20736818637,559874266]
  | some i => match i.val with
    | 1 => ![379918035611,95398105998,13960787258,451680219]
    | 3 => ![375235372764,95436133774,13952204398,457173631]
    | 4 => ![375235372764,95436133774,13952204398,457173631]
    | 5 => ![943316144518,97930827258,18092156248,645607427]
    | 7 => ![1184147856840,99012589393,18714480888,623955207]
    | 9 => ![955009734599,98320670314,18316427600,637804475]
    | 10 => ![1413858824830,99556272475,19027253353,613073111]
    | 12 => ![978219304599,99196513529,18761571398,622316907]
    | 13 => ![1064393732599,102180958248,20414336729,568909351]
    | 15 => ![2253195814426,97088276546,17585872333,667812283]
    | 16 => ![2224439334820,164714936628,45188510696,518572011]
    | 17 => ![1763884120432,97933801533,18093869567,645547743]
    | 18 => ![1721988139002,97439130651,17789565058,657517581]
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
⟨42118,97087489410,8240981275,0,0,0,0,[101913085, 101913085, 101913085, 101913085, 101913085, 101913085, 101913085, 101913085, 115469072, 115469072, 109124617, 61488150, 61488150, 61488150, 115469072, 61488150, 61488150, 61488150, 121959049, 60627018, 80162577, 91671864, 91671880, 150801677, 181392769],[3882625, 3882625, 3882625, 3882625, 3882625, 3882625, 3882625, 3882625, 3397790, 3397790, 3616524, 6562416, 6562416, 6562416, 3397790, 6562416, 6562416, 6562416, 3215961, 6661760, 4985854, 4340766, 4340766, 2559293, 2099599]⟩,
⟨0,164714148830,0,0,0,0,0,[248041851, 248041851, 248041851, 248041851, 248041851, 248041851, 202924353, 170456466, 170456466, 129133695, 202924353, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 170456466, 140403430, 79452996, 107545422, 120275650, 150716069, 181334202],[1467592, 1467592, 1467592, 1467592, 1467592, 1467592, 1839373, 2231772, 2231772, 3014949, 1839373, 2623556, 2623556, 2623556, 2623556, 2623556, 2623556, 2623556, 2231772, 2767306, 5034970, 3671468, 3263124, 2560720, 2100306]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 118422544, 118422544, 111915811, 63060897, 63060897, 63060897, 118422544, 63060897, 63060897, 63060897, 124912521, 62095219, 68088558, 92198286, 92198302, 149345002, 180396208],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3315043, 3315043, 3519412, 6397420, 6397420, 6397420, 3315043, 6397420, 6397420, 6397420, 3133213, 6496623, 5911028, 4314161, 4314160, 2583567, 2111643]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103328043, 103427648, 103427648, 103427648, 103427648, 103427648, 116653330, 115173298, 110243807, 62118776, 62118776, 62118776, 116653330, 62118776, 62118776, 62118776, 123143307, 61215725, 67054753, 91882945, 91882960, 149220278, 180310880],[3818559, 3818559, 3822772, 3818559, 3818559, 3818559, 3818559, 3818559, 3364611, 3406077, 3577585, 6494203, 6494203, 6494203, 3364611, 6494203, 6494203, 6494203, 3182781, 6593844, 6004925, 4330098, 4330098, 2585645, 2112674]⟩,
⟨58839,102854653324,20483649965,0,0,0,0,[120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 133788527, 129133695, 126437509, 71243402, 71243402, 71243402, 133788527, 71243402, 71243402, 71243402, 129133695, 69733800, 51243162, 93900434, 94937109, 147312682, 179005828],[3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 2912663, 3014949, 3090488, 5639947, 5639947, 5639947, 2912663, 5639947, 5639947, 5639947, 3014949, 5761597, 7917744, 4228134, 4177710, 2617433, 2128447]⟩]
private theorem success : checkAll pk2_29_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_12_0 lg mn ≤ 93764718508667987 := by decide +kernel
theorem cert : Cert pk2_29_28_12_0 ![5000000000000,1490000000000,0,0] 93764718508667987 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_12_0 93764718508667987 ≤ 96102852287775998 := by decide +kernel
end pk2_29_28_12_0_v

namespace pk2_29_28_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![353895769618,131739425988,3940171526,0],
![307932248583,0,0,0],
![0,0,0,0],
![0,0,0,1291290580],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3046685511,1274068486,0],
![0,0,0,168021535],
![448717934616,444886082891,73848867517,624403560],
![6419528337457,0,0,1067778213],
![40872521568518,0,0,0],
![0,953583080557,67169889412,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1081207610710,102855438410,20736818637,559874448]
  | some i => match i.val with
    | 1 => ![379917954010,95436323748,13952204400,451680078]
    | 3 => ![375235371010,95436323748,13952204400,457173505]
    | 4 => ![375235371010,95436323748,13952204400,457173505]
    | 5 => ![943316144517,97930827258,18092156250,645620488]
    | 7 => ![1184147856839,99012589393,18714480890,623955207]
    | 9 => ![955009734597,98320670314,18316428040,637804475]
    | 10 => ![1413858824828,99556272475,19027253281,613073111]
    | 12 => ![978219304597,99196513529,18761571436,622316907]
    | 13 => ![1064393732597,102180958248,20414336729,568909187]
    | 15 => ![2253207890948,97112439060,17585467560,667054103]
    | 16 => ![2508260738597,161930096088,41771398100,518572011]
    | 17 => ![1763884120431,97933801533,18093869565,645548113]
    | 18 => ![1721988139001,97439130651,17789565060,658420248]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41806058, 96388836, 96388852, 145831568, 177983010],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9747562, 4116301, 4116301, 2648028, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41690515, 96388836, 96388852, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41690515, 96388836, 96388852, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 128094875, 128094875, 121056695, 68211470, 68211470, 68211470, 128094875, 68211470, 68211470, 68211470, 135502250, 67359461, 50680108, 100678942, 100678957, 146902181, 178724990],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3044053, 3044053, 3241242, 5899864, 5899864, 5899864, 3044053, 5899864, 5899864, 5899864, 2875005, 5977249, 8006517, 3934829, 3934829, 2624502, 2131841]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 131713040, 131713040, 124476060, 70138171, 70138171, 70138171, 129133695, 70138171, 70138171, 70138171, 139120415, 69158086, 56622755, 101323838, 101323853, 147619134, 179215482],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2958270, 2958270, 3145442, 5727985, 5727985, 5727985, 3014949, 5727985, 5727985, 5727985, 2795499, 5813887, 7147138, 3907550, 3907549, 2612326, 2125913]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 129398779, 129398779, 122288956, 68905809, 68905809, 68905809, 129398779, 68905809, 68905809, 68905809, 129133695, 68007644, 50968649, 100911348, 100911363, 146936992, 178748806],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3009124, 3009124, 3206718, 5836800, 5836800, 5836800, 3009124, 5836800, 5836800, 5836800, 3014949, 5918377, 7961024, 3924998, 3924998, 2623737, 2131553]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 133531486, 133531486, 126194591, 71106508, 71106508, 71106508, 103936881, 71106508, 71106508, 71106508, 129133695, 70062053, 62290990, 101647954, 101647970, 148302981, 179683325],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2918311, 2918311, 3097293, 5650851, 5650851, 5650851, 3797018, 5650851, 5650851, 5650851, 3014949, 5734048, 6476512, 3893840, 3893839, 2600931, 2120258]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 131986824, 131986824, 124734801, 70283963, 70283963, 70283963, 131986824, 70283963, 70283963, 70283963, 139394199, 69294187, 51541357, 101372636, 101372652, 147006087, 178796076],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2952254, 2952254, 3138192, 5716372, 5716372, 5716372, 2952254, 5716372, 5716372, 5716372, 2789483, 5801525, 7870729, 3905486, 3905485, 2622542, 2130982]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 141595925, 141595925, 133815929, 75400884, 75400884, 75400884, 141595925, 75400884, 75400884, 75400884, 149003300, 74070965, 53667756, 102578867, 103085362, 147262627, 178971584],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2741102, 2741102, 2912061, 5315450, 5315450, 5315450, 2741102, 5315450, 5315450, 5315450, 2589261, 5414714, 7551161, 3854462, 3833037, 2618267, 2128860]⟩,
⟨42118,97111654735,8235739231,0,0,0,0,[102017403, 102017403, 102017403, 102017403, 102017403, 102017403, 102017403, 102017403, 125149009, 125149009, 118272690, 66642774, 66642774, 66642774, 125149009, 66642774, 66642774, 66642774, 132556384, 65895042, 83002360, 100153876, 100153891, 150801713, 181392794],[3878212, 3878212, 3878212, 3878212, 3878212, 3878212, 3878212, 3878212, 3126588, 3126588, 3319241, 6042343, 6042343, 6042343, 3126588, 6042343, 6042343, 6042343, 2939738, 6110257, 4814506, 3957040, 3957039, 2559293, 2099598]⟩,
⟨0,161929312438,0,0,0,0,0,[242856911, 242856911, 242856911, 242856911, 242856911, 202924353, 170456466, 202924353, 129133695, 170456466, 146945235, 141521816, 141521816, 141521816, 146945235, 141521816, 141521816, 141521816, 129133695, 135796576, 89295924, 119812075, 125217032, 151561002, 181912250],[1510317, 1510317, 1510317, 1510317, 1510317, 1839373, 2231772, 1839373, 3014949, 2231772, 2623556, 2742731, 2742731, 2742731, 2623556, 2742731, 2742731, 2742731, 3014949, 2868538, 4460847, 3276112, 3124682, 2546640, 2093320]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 128104836, 128104836, 121066109, 68216775, 68216775, 68216775, 128104836, 68216775, 68216775, 68216775, 135512211, 67364412, 70928047, 100680717, 100680733, 149345002, 180396208],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3043774, 3043774, 3240978, 5899383, 5899383, 5899383, 3043774, 5899383, 5899383, 5899383, 2874786, 5976799, 5665067, 3934754, 3934753, 2583567, 2111643]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 126335622, 126335622, 119394104, 67274654, 67274654, 67274654, 126335622, 67274654, 67274654, 67274654, 129133695, 66484919, 69894242, 100365376, 100365391, 146945235, 177983010],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3093342, 3093342, 3287823, 5984952, 5984952, 5984952, 3093342, 5984952, 5984952, 5984952, 3014949, 6056681, 5747416, 3948093, 3948092, 2623556, 2140808]⟩,
⟨58839,102854653324,20483649965,0,0,0,0,[120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 143470819, 120562845, 126946493, 76399280, 76399280, 76399280, 143470819, 76399280, 76399280, 76399280, 103936881, 75002993, 54082651, 102779550, 103419540, 147312682, 179005828],[3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 2699903, 3255078, 3076227, 5246343, 5246343, 5246343, 2699903, 5246343, 5246343, 5246343, 3797018, 5342992, 7491901, 3845973, 3818901, 2617433, 2128447]⟩]
private theorem success : checkAll pk2_29_28_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_4_0 lg mn ≤ 95166961312860172 := by decide +kernel
theorem cert : Cert pk2_29_28_4_0 ![5000000000000,1490000000000,0,0] 95166961312860172 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_4_0 95166961312860172 ≤ 97505095091968183 := by decide +kernel
end pk2_29_28_4_0_v

namespace pk2_29_28_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![64958243600,10363279617,5415395506,7780962],
![0,0,0,0],
![0,0,0,0],
![0,65374943399,0,1396205793],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,352400204],
![0,7605456106,0,0],
![641767065332,487013159741,5233714247,1712014298],
![5790673600102,0,61665985421,0],
![41616449437086,0,0,0],
![0,708344085354,56115787107,0],
![38408058643611,239547902064,19239648220,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1580129184670,115996730756,22720478210,507376875]
  | some i => match i.val with
    | 1 => ![379918035611,110417254979,10598993237,451680157]
    | 3 => ![375235368612,110550729619,10569041042,457173444]
    | 4 => ![375235368612,110550729619,10569041042,457173444]
    | 5 => ![1391689655269,111436925522,20010930014,599100329]
    | 7 => ![1581402726269,112900858553,20923696360,554638519]
    | 9 => ![1401735781420,111668598236,20155381615,593252429]
    | 10 => ![1761091541269,113556114083,21332253155,543191919]
    | 12 => ![1416971394232,112019964097,20374454240,584383114]
    | 13 => ![1551577506490,115165749346,22309937115,516922859]
    | 15 => ![2904801018790,109217957176,18135488094,644099847]
    | 16 => ![3152280813814,170456282490,51359070692,510791049]
    | 17 => ![2256361026610,111986443543,20353552085,570612331]
    | 18 => ![2202628531128,111557847773,20086325250,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 78364166, 78364166, 78364166, 55603719, 55603719, 55603719, 78364166, 55603719, 55603719, 55603719, 78364166, 51907518, 38966569, 87937444, 87937459, 145831568, 177992547],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5110337, 5110337, 5110337, 7278320, 7278320, 7278320, 5110337, 7278320, 7278320, 7278320, 5110337, 7812998, 10470719, 4529506, 4529505, 2648028, 2140693]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 87906405, 87906421, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4531074, 4531074, 2648334, 2140808]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 87906405, 87906421, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4531074, 4531074, 2648334, 2140808]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 121772928, 121772928, 121772928, 78719221, 78719221, 78719221, 121772928, 78719221, 78719221, 78719221, 115173298, 73486440, 51779470, 94159844, 95674565, 147377385, 179050094],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3221175, 3221175, 3221175, 5085760, 5085760, 5085760, 3221175, 5085760, 5085760, 5085760, 3406077, 5461275, 7833187, 4215023, 4146515, 2616355, 2127912]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 137632572, 137632572, 137632572, 81545123, 81545123, 81545123, 115173298, 81545123, 81545123, 81545123, 137632572, 76124493, 56460738, 96424155, 96620437, 147942159, 179436475],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2828193, 2828193, 2828193, 4901231, 4901231, 4901231, 3406077, 4901231, 4901231, 4901231, 2828193, 5265363, 7167995, 4114807, 4106504, 2606944, 2123242]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 122612762, 122612762, 122612762, 79166439, 79166439, 79166439, 122612762, 79166439, 79166439, 79166439, 122612762, 73903930, 52027363, 94279749, 95824256, 147407293, 179070554],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3197645, 3197645, 3197645, 5054805, 5054805, 5054805, 3197645, 5054805, 5054805, 5054805, 3197645, 5428020, 7794103, 4208963, 4140183, 2615856, 2127664]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 152654209, 152654209, 146965035, 82810004, 82810004, 82810004, 152654209, 82810004, 82810004, 82810004, 115173298, 77305293, 60894653, 97043796, 97043812, 148477090, 179802440],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2528423, 2528423, 2623226, 4825954, 4825954, 4825954, 2528423, 4825954, 4825954, 4825954, 3406077, 5183630, 6630884, 4088596, 4088596, 2598030, 2118819]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 123886441, 123886441, 123886441, 79844683, 79844683, 79844683, 123886441, 79844683, 79844683, 79844683, 123886441, 74537088, 52403313, 94461594, 96051274, 147452649, 179101584],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3161961, 3161961, 3161961, 5007858, 5007858, 5007858, 3161961, 5007858, 5007858, 5007858, 3161961, 5377585, 7734829, 4199772, 4130580, 2615101, 2127289]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 135139248, 135139248, 135139248, 85836889, 85836889, 85836889, 135139248, 85836889, 85836889, 85836889, 135139248, 80130969, 55724787, 96068179, 98056956, 147853370, 179375731],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2882982, 2882982, 2882982, 4645814, 4645814, 4645814, 2882982, 4645814, 4645814, 4645814, 2882982, 4988041, 7262735, 4129865, 4045740, 2608423, 2123976]⟩,
⟨42118,109217173715,5609759377,0,0,0,0,[105438811, 105438811, 105438811, 105438811, 105438811, 105438811, 105438811, 105438811, 136923669, 136923669, 129400390, 72912898, 72912898, 72912898, 136923669, 72912898, 72912898, 72912898, 136923669, 68066087, 89116274, 93731086, 93731102, 151881900, 182131787],[3744762, 3744762, 3744762, 3744762, 3744762, 3744762, 3744762, 3744762, 2843771, 2843771, 3009088, 5506961, 5506961, 5506961, 2843771, 5506961, 5506961, 5506961, 2843771, 5913069, 4469927, 4236692, 4236692, 2541293, 2090667]⟩,
⟨0,170455493590,0,0,0,0,0,[202924353, 170456466, 250671239, 170456466, 202924353, 170456466, 170456466, 250671239, 129133695, 129133695, 170456466, 175772288, 175772288, 175772288, 250671239, 175772288, 175772288, 175772288, 170456466, 164088003, 95222970, 115173298, 128159685, 152618644, 182635819],[1839373, 2231772, 1445925, 2231772, 1839373, 2231772, 2231772, 1445925, 3014949, 3014949, 2231772, 2167526, 2167526, 2167526, 1445925, 2167526, 2167526, 2167526, 2231772, 2337894, 4165618, 3406077, 3042237, 2529016, 2084575]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 149819392, 149819392, 141587557, 79779970, 79779970, 79779970, 149819392, 79779970, 79779970, 79779970, 149819392, 74476677, 73115682, 96029598, 96029614, 149951502, 180811135],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2575662, 2575662, 2741286, 5012337, 5012337, 5012337, 2575662, 5012337, 5012337, 5012337, 2575662, 5382397, 5490808, 4131497, 4131496, 2573461, 2106628]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 148265746, 146945235, 121846385, 78952642, 78952642, 78952642, 148265746, 78952642, 78952642, 78952642, 146945235, 73704345, 71789809, 95752679, 95752695, 149791541, 177983010],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2601551, 2623556, 3219117, 5069603, 5069603, 5069603, 2601551, 5069603, 5069603, 5069603, 2623556, 5443918, 5596422, 4143211, 4143210, 2576126, 2140808]⟩,
⟨58839,115995938667,17827357793,0,0,0,0,[132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 130037030, 137526116, 137526116, 87107915, 87107915, 87107915, 137526116, 87107915, 87107915, 87107915, 137526116, 81317504, 56429315, 96408956, 98482387, 147938368, 179433881],[2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2995099, 2830533, 2830533, 4571430, 4571430, 4571430, 2830533, 4571430, 4571430, 4571430, 2830533, 4914777, 7172040, 4115450, 4027744, 2607007, 2123273]⟩]
private theorem success : checkAll pk2_29_28_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_8_0 lg mn ≤ 99899473589182235 := by decide +kernel
theorem cert : Cert pk2_29_28_8_0 ![5000000000000,1490000000000,0,0] 99899473589182235 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_8_0 99899473589182235 ≤ 102237607368290246 := by decide +kernel
end pk2_29_28_8_0_v

namespace pk2_29_29_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![490317647931,15792489255,7068345374,0],
![0,0,0,0],
![0,0,0,0],
![0,92417859913,0,1201328630],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,238045321,0],
![0,6527493526,360520634,245033621],
![331480792216,218697096822,72833729760,1680760237],
![6386292467792,231252786480,0,0],
![0,0,0,0],
![40905757438183,714013198221,67169889412,0],
![38408058643610,239547902064,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1470188864858,113247230306,21139659420,551604723]
  | some i => match i.val with
    | 1 => ![379918035610,110417254979,10598993237,451680121]
    | 3 => ![375235368612,110550744118,10569041042,457173444]
    | 4 => ![375235368612,110550744118,10569041042,457173444]
    | 5 => ![1391689655268,111436925522,20010929890,589849603]
    | 7 => ![1581402726268,112900858553,20923696290,554638519]
    | 9 => ![1401735781418,111668598236,20155381615,584955123]
    | 10 => ![1761091541268,113556114083,21332253155,543191919]
    | 12 => ![1416971394231,112019964097,20374454142,577532343]
    | 13 => ![1551577506488,115165749346,22309937115,516398628]
    | 15 => ![2370252319838,109753309510,17968201939,649920155]
    | 16 => ![2845896848918,163917779662,41038696680,451252415]
    | 17 => ![1799878589989,111986443543,20353552085,570612331]
    | 18 => ![1753062706778,111557847773,20086325250,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 113923387, 113923387, 107763495, 60721193, 60721193, 60721193, 113923387, 60721193, 60721193, 60721193, 113923387, 58414773, 41806058, 96419875, 96419890, 145831568, 177992547],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 3449564, 3449564, 3663881, 6650895, 6650895, 6650895, 3449564, 6650895, 6650895, 6650895, 3449564, 6916973, 9747562, 4114988, 4114988, 2648028, 2140693]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 96388836, 96388852, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 96388836, 96388852, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 157332149, 157332149, 148787160, 83836695, 83836695, 83836695, 129133695, 83836695, 83836695, 83836695, 157332149, 79993695, 54618959, 102642275, 104156996, 147377385, 179050094],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2450472, 2450472, 2592863, 4764852, 4764852, 4764852, 3014949, 4764852, 4764852, 4764852, 2450472, 4997543, 7415299, 3851780, 3789360, 2616355, 2127912]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 162744357, 162744357, 153802360, 86662597, 86662597, 86662597, 162744357, 86662597, 86662597, 86662597, 115173298, 82631748, 59300227, 104906586, 105102868, 147942159, 179436475],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2360284, 2360284, 2509291, 4596674, 4596674, 4596674, 2360284, 4596674, 4596674, 4596674, 3406077, 4836562, 6814824, 3763280, 3756450, 2606944, 2123242]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 158171983, 158171983, 149580849, 84283913, 84283913, 84283913, 115173298, 84283913, 84283913, 84283913, 158171983, 80411185, 54866852, 102762180, 104306687, 147407293, 179070554],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2436477, 2436477, 2579637, 4738237, 4738237, 4738237, 3406077, 4738237, 4738237, 4738237, 2436477, 4968715, 7379892, 3846708, 3784151, 2615856, 2127664]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 165119687, 165119687, 156047177, 87927479, 87927479, 87927479, 165119687, 87927479, 87927479, 87927479, 129133695, 83812548, 63734142, 105526227, 105526243, 148477090, 179802440],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2320703, 2320703, 2471884, 4530009, 4530009, 4530009, 2320703, 4530009, 4530009, 4530009, 3014949, 4766289, 6328258, 3741721, 3741720, 2598030, 2118819]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 159445662, 159445662, 150784546, 84962157, 84962157, 84962157, 146945235, 84962157, 84962157, 84962157, 159445662, 81044343, 55242802, 102944025, 104533705, 147452649, 179101584],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2415253, 2415253, 2559579, 4697872, 4697872, 4697872, 2623556, 4697872, 4697872, 4697872, 2415253, 4931034, 7326194, 3839016, 3776253, 2615101, 2127289]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 170698469, 170698469, 161419067, 90954364, 90954364, 90954364, 146945235, 90954364, 90954364, 90954364, 103936881, 86638224, 58564276, 104550610, 106539387, 147853370, 179375731],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2228847, 2228847, 2382369, 4377029, 4377029, 4377029, 2623556, 4377029, 4377029, 4377029, 3797018, 4598124, 6899726, 3775665, 3706471, 2608423, 2123976]⟩,
⟨42118,109752510269,5493631931,0,0,0,0,[104466219, 104466219, 104466219, 104466219, 104466219, 104466219, 104466219, 104466219, 145561251, 145561251, 137563380, 77512460, 77512460, 77512460, 145561251, 77512460, 77512460, 77512460, 146945235, 74089857, 78765498, 102040164, 102040179, 150290555, 181043093],[3778601, 3778601, 3778601, 3778601, 3778601, 3778601, 3778601, 3778601, 2653968, 2653968, 2829714, 5169291, 5169291, 5169291, 2653968, 5169291, 5169291, 5169291, 2623556, 5413209, 5082557, 3877249, 3877249, 2567811, 2103825]⟩,
⟨0,163916995952,0,0,0,0,0,[202924353, 237911443, 202924353, 237911443, 202924353, 202924353, 170456466, 202924353, 146945235, 146945235, 170456466, 148938139, 148938139, 148938139, 170456466, 148938139, 148938139, 148938139, 202924353, 140767587, 90502273, 119998896, 125947428, 151706543, 182011819],[1839373, 1551069, 1839373, 1551069, 1839373, 1839373, 2231772, 1839373, 2623556, 2623556, 2231772, 2590347, 2590347, 2590347, 2231772, 2590347, 2590347, 2590347, 1839373, 2759304, 4399878, 3270878, 3104218, 2544215, 2092117]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 159429565, 159429565, 150669699, 84897445, 84897445, 84897445, 159429565, 84897445, 84897445, 84897445, 103936881, 80983932, 64691235, 104512029, 104512045, 148592559, 179881436],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2415521, 2415521, 2561493, 4701723, 4701723, 4701723, 2415521, 4701723, 4701723, 4701723, 3797018, 4934629, 6229937, 3777007, 3777007, 2596106, 2117864]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 146945235, 116780888, 129133695, 84070116, 84070116, 84070116, 129133695, 84070116, 84070116, 84070116, 146945235, 80211600, 63536028, 104235110, 104235126, 148453189, 177983010],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2623556, 3361037, 3014949, 4750960, 4750960, 4750960, 3014949, 4750960, 4750960, 4750960, 2623556, 4982460, 6348610, 3786642, 3786641, 2598428, 2140808]⟩,
⟨52591,113246443560,13966007059,0,0,0,0,[122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 146945235, 146945235, 129133695, 87331213, 87331213, 87331213, 163894529, 87331213, 87331213, 87331213, 163894529, 83255919, 56555967, 103579198, 105326664, 147611077, 179209970],[3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 2623556, 2623556, 3014949, 4560145, 4560145, 4560145, 2341118, 4560145, 4560145, 4560145, 2341118, 4799416, 7155736, 3812148, 3748664, 2612461, 2125979]⟩]
private theorem success : checkAll pk2_29_29_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_0_0 lg mn ≤ 99192287949502659 := by decide +kernel
theorem cert : Cert pk2_29_29_0_0 ![5000000000000,1490000000000,0,0] 99192287949502659 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_0_0 99192287949502659 ≤ 101467931022037402 := by decide +kernel
end pk2_29_29_0_0_v

namespace pk2_29_29_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![265704626256,4908508121,2274817346,2595353],
![0,0,0,0],
![0,93071350914,0,0],
![0,0,0,1536335211],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2929704719,1116276021,0],
![0,0,0,191933282],
![729768195346,273873247293,67500806986,587893958],
![5790673600102,210599067103,0,1202273576],
![41616449437086,0,0,0],
![0,947886097111,55875112459,0],
![38408058643611,0,19465984130,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![998784579220,99780076594,19155999906,608593887]
  | some i => match i.val with
    | 1 => ![379918035611,95398105999,13960787306,451680219]
    | 3 => ![375235372764,95436133774,13952203961,457173631]
    | 4 => ![375235372764,95436133774,13952203961,457173631]
    | 5 => ![943316144518,97930827258,18092156446,645607427]
    | 7 => ![1184147856840,99012589393,18714480561,623955207]
    | 9 => ![955009734599,98320670314,18316427711,637804475]
    | 10 => ![1413858824830,99556272475,19027253466,613073111]
    | 12 => ![978219304599,99196513529,18761571596,622316907]
    | 13 => ![1064393732599,102180958248,20414336746,568909351]
    | 15 => ![1769913596599,97110741732,17585495741,667106786]
    | 16 => ![1810903773010,139982252185,37617224393,474892642]
    | 17 => ![1354943569930,97933801533,18093869761,645547743]
    | 18 => ![1319243726950,97439130651,17789564731,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95396977240,13959778985,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 94392995, 94392995, 89206567, 50264976, 50264976, 50264976, 94392995, 50264976, 50264976, 50264976, 94713540, 50149894, 38966569, 87930158, 87930174, 145831568, 177992547],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 4203239, 4203239, 4465364, 8071968, 8071968, 8071968, 4203239, 8071968, 8071968, 8071968, 4187167, 8090113, 10470719, 4529874, 4529873, 2648028, 2140693]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 87906405, 87921279, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4531074, 4530323, 2648334, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 87906405, 87921279, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4531074, 4530323, 2648334, 2140808]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 118412583, 118412583, 111906397, 63055592, 63055592, 63055592, 118412583, 63055592, 63055592, 63055592, 124902560, 62090267, 47840619, 92211370, 92211385, 146902181, 178724990],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3315322, 3315322, 3519740, 6397965, 6397965, 6397965, 3315322, 6397965, 6397965, 6397965, 3133492, 6497132, 8490562, 4313500, 4313499, 2624502, 2131841]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 122030748, 122030748, 115325762, 64982293, 64982293, 64982293, 122030748, 64982293, 64982293, 64982293, 128520725, 63888892, 53783266, 92856265, 92856281, 147619134, 179215482],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3213952, 3213952, 3401805, 6200037, 6200037, 6200037, 3213952, 6200037, 6200037, 6200037, 3032122, 6312361, 7534662, 4280906, 4280906, 2612326, 2125913]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 119716487, 119716487, 113138658, 63749931, 63749931, 63749931, 119716487, 63749931, 63749931, 63749931, 126206464, 62738450, 48129160, 92394203, 92443791, 146936992, 178748806],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3278790, 3278790, 3476867, 6326636, 6326636, 6326636, 3278790, 6326636, 6326636, 6326636, 3096961, 6430544, 8439919, 4304259, 4301753, 2623737, 2131553]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 123849194, 123849194, 117044293, 65950630, 65950630, 65950630, 123849194, 65950630, 65950630, 65950630, 129133695, 64792860, 59451501, 93180382, 93180398, 148302981, 179683325],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3163004, 3163004, 3353657, 6105208, 6105208, 6105208, 3163004, 6105208, 6105208, 6105208, 3014949, 6219497, 6797372, 4264525, 4264525, 2600931, 2120258]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 122304532, 122304532, 115584503, 65128085, 65128085, 65128085, 122304532, 65128085, 65128085, 65128085, 128794509, 64024993, 48701868, 92671220, 92905080, 147006087, 178796076],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3206281, 3206281, 3394556, 6185060, 6185060, 6185060, 3206281, 6185060, 6185060, 6185060, 3024452, 6298379, 8340710, 4290259, 4278439, 2622542, 2130982]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 131913633, 131913633, 124665631, 70245006, 70245006, 70245006, 131913633, 70245006, 70245006, 70245006, 115173298, 68801771, 50828267, 93699750, 94617790, 147262627, 178971584],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2953862, 2953862, 3140130, 5719475, 5719475, 5719475, 2953862, 5719475, 5719475, 5719475, 3406077, 5846249, 7983158, 4238276, 4191878, 2618267, 2128860]⟩,
⟨42118,97109957253,8236107456,0,0,0,0,[102010075, 102010075, 102010075, 102010075, 102010075, 102010075, 102010075, 102010075, 115466883, 115466883, 109122549, 61486984, 61486984, 61486984, 115466883, 61486984, 61486984, 61486984, 121956860, 60625930, 68237334, 91686333, 91686348, 149362951, 180408488],[3878522, 3878522, 3878522, 3878522, 3878522, 3878522, 3878522, 3878522, 3397851, 3397851, 3616596, 6562551, 6562551, 6562551, 3397851, 6562551, 6562551, 6562551, 3216022, 6661885, 5897515, 4340035, 4340034, 2583268, 2111494]⟩,
⟨0,139981463724,0,0,0,0,0,[201929498, 201929498, 201929498, 201929498, 201929498, 201929498, 201929498, 201929498, 170456466, 146945235, 146945235, 123504720, 123504720, 123504720, 129133695, 123504720, 123504720, 123504720, 170456466, 118521100, 69248792, 102609688, 112444616, 149484979, 180491971],[1851397, 1851397, 1851397, 1851397, 1851397, 1851397, 1851397, 1851397, 2231772, 2623556, 2623556, 3172656, 3172656, 3172656, 3014949, 3172656, 3172656, 3172656, 2231772, 3312281, 5805648, 3853158, 3501014, 2581235, 2110485]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 118422544, 118422544, 111915811, 63060897, 63060897, 63060897, 115173298, 63060897, 63060897, 63060897, 124912521, 62095219, 57997737, 92213145, 92213161, 148127591, 179563335],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3315043, 3315043, 3519412, 6397420, 6397420, 6397420, 3406077, 6397420, 6397420, 6397420, 3133213, 6496623, 6970134, 4313410, 4313409, 2603854, 2121709]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 116653330, 116653330, 110243807, 62118776, 62118776, 62118776, 116653330, 62118776, 62118776, 62118776, 123143307, 61215725, 57116823, 91897803, 91897819, 148021313, 177983010],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3364611, 3364611, 3577585, 6494203, 6494203, 6494203, 3364611, 6494203, 6494203, 6494203, 3182781, 6593844, 7083536, 4329347, 4329347, 2605625, 2140808]⟩,
⟨52591,99779287367,16691622650,0,0,0,0,[111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 124597719, 115173298, 117751691, 66349225, 66349225, 66349225, 124597719, 66349225, 66349225, 66349225, 131087696, 65164959, 49209328, 92916676, 93313814, 147067310, 178837960],[3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3142033, 3406077, 3333838, 6069005, 6069005, 6069005, 3142033, 6069005, 6069005, 6069005, 2972011, 6181272, 8252803, 4277853, 4257782, 2621522, 2130475]⟩]
private theorem success : checkAll pk2_29_29_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_12_0 lg mn ≤ 91640518029371437 := by decide +kernel
theorem cert : Cert pk2_29_29_12_0 ![5000000000000,1490000000000,0,0] 91640518029371437 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_12_0 91640518029371437 ≤ 93916161101906180 := by decide +kernel
end pk2_29_29_12_0_v

namespace pk2_29_29_13_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529989,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![265704626256,4908508121,2274817346,2595353],
![0,0,0,0],
![0,0,0,0],
![0,93071350914,0,1536335211],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2929704719,1116276021,0],
![0,0,0,191933282],
![729768195346,484472314396,67500806986,587893958],
![5790673600102,0,0,1202273576],
![0,0,0,0],
![41616449437086,708354985885,55875112459,0],
![38408058643611,239531111227,19465984130,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![905069142599,96858703522,17358602486,678573881]
  | some i => match i.val with
    | 1 => ![379918035610,95398105998,13960787306,451680219]
    | 3 => ![375235372763,95436206859,13952203961,457173631]
    | 4 => ![375235372763,95436206859,13952203961,457173631]
    | 5 => ![943316144518,97930827258,18092156446,645607427]
    | 7 => ![1184147856840,99012589393,18714480561,623955207]
    | 9 => ![955009734599,98320670314,18316427711,637804475]
    | 10 => ![1413858824830,99556272475,19027253466,613073111]
    | 12 => ![978219304599,99196513529,18761571596,622316907]
    | 13 => ![1064393732599,102180958248,20414336746,568909351]
    | 15 => ![1715852041599,97147487549,17573026011,667736931]
    | 16 => ![1765674499240,137447358234,36748362103,474892642]
    | 17 => ![1308888293470,97933801533,18093869761,645547743]
    | 18 => ![1273886247599,97439130651,17789564731,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95396977240,13959778985,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 94392995, 94392995, 89206567, 50264976, 50264976, 50264976, 94392995, 50264976, 50264976, 50264976, 94713540, 50149894, 38966569, 87930158, 87930174, 145831568, 177992547],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 4203239, 4203239, 4465364, 8071968, 8071968, 8071968, 4203239, 8071968, 8071968, 8071968, 4187167, 8090113, 10470719, 4529874, 4529873, 2648028, 2140693]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 87906405, 87921279, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4531074, 4530323, 2648334, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 87906405, 87921279, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4531074, 4530323, 2648334, 2140808]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 118412583, 118412583, 111906397, 63055592, 63055592, 63055592, 118412583, 63055592, 63055592, 63055592, 124902560, 62090267, 47840619, 92211370, 92211385, 146902181, 178724990],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3315322, 3315322, 3519740, 6397965, 6397965, 6397965, 3315322, 6397965, 6397965, 6397965, 3133492, 6497132, 8490562, 4313500, 4313499, 2624502, 2131841]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 122030748, 122030748, 115325762, 64982293, 64982293, 64982293, 122030748, 64982293, 64982293, 64982293, 128520725, 63888892, 53783266, 92856265, 92856281, 147619134, 179215482],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3213952, 3213952, 3401805, 6200037, 6200037, 6200037, 3213952, 6200037, 6200037, 6200037, 3032122, 6312361, 7534662, 4280906, 4280906, 2612326, 2125913]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 119716487, 119716487, 113138658, 63749931, 63749931, 63749931, 119716487, 63749931, 63749931, 63749931, 126206464, 62738450, 48129160, 92394203, 92443791, 146936992, 178748806],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3278790, 3278790, 3476867, 6326636, 6326636, 6326636, 3278790, 6326636, 6326636, 6326636, 3096961, 6430544, 8439919, 4304259, 4301753, 2623737, 2131553]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 123849194, 123849194, 117044293, 65950630, 65950630, 65950630, 123849194, 65950630, 65950630, 65950630, 130339171, 64792860, 59451501, 93180382, 93180398, 148302981, 179683325],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3163004, 3163004, 3353657, 6105208, 6105208, 6105208, 3163004, 6105208, 6105208, 6105208, 2988459, 6219497, 6797372, 4264525, 4264525, 2600931, 2120258]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 122304532, 122304532, 115584503, 65128085, 65128085, 65128085, 122304532, 65128085, 65128085, 65128085, 128794509, 64024993, 48701868, 92671220, 92905080, 147006087, 178796076],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3206281, 3206281, 3394556, 6185060, 6185060, 6185060, 3206281, 6185060, 6185060, 6185060, 3024452, 6298379, 8340710, 4290259, 4278439, 2622542, 2130982]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 131913633, 131913633, 124665631, 70245006, 70245006, 70245006, 131913633, 70245006, 70245006, 70245006, 129133695, 68801771, 50828267, 93699750, 94617790, 147262627, 178971584],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2953862, 2953862, 3140130, 5719475, 5719475, 5719475, 2953862, 5719475, 5719475, 5719475, 3014949, 5846249, 7983158, 4238276, 4191878, 2618267, 2128860]⟩,
⟨42118,97146703498,8228136307,0,0,0,0,[102168702, 102016435, 102168702, 102168702, 102168702, 102168702, 102168702, 101923452, 115394384, 115394384, 109054033, 61448378, 61448378, 61448378, 115394384, 61448378, 61448378, 61448378, 121884361, 60589890, 66903339, 91673411, 91673426, 149202011, 180298383],[3871812, 3878253, 3871812, 3871812, 3871812, 3871812, 3871812, 3882186, 3399883, 3399883, 3618980, 6567004, 6567004, 6567004, 3399883, 6567004, 6567004, 6567004, 3218053, 6666043, 6018677, 4340688, 4340688, 2585950, 2112825]⟩,
⟨0,137446573046,0,0,0,0,0,[196886093, 196886093, 196886093, 196886093, 196886093, 196886093, 196886093, 196886093, 146945235, 146945235, 146945235, 120814744, 120814744, 120814744, 146945235, 120814744, 120814744, 120814744, 129133695, 116009937, 68132736, 102069856, 111544241, 149350332, 180399854],[1912350, 1912350, 1912350, 1912350, 1912350, 1912350, 1912350, 1912350, 2623556, 2623556, 2623556, 3248021, 3248021, 3248021, 2623556, 3248021, 3248021, 3248021, 3014949, 3382637, 5907015, 3875993, 3532340, 2583478, 2111599]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 118422544, 118422544, 111915811, 63060897, 63060897, 63060897, 115173298, 63060897, 63060897, 63060897, 124912521, 62095219, 56861298, 92213145, 92213161, 147990485, 179469536],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3315043, 3315043, 3519412, 6397420, 6397420, 6397420, 3406077, 6397420, 6397420, 6397420, 3133213, 6496623, 7116430, 4313410, 4313409, 2606138, 2122842]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 116653330, 116653330, 110243807, 62118776, 62118776, 62118776, 116653330, 62118776, 62118776, 62118776, 123143307, 61215725, 55997602, 91897803, 91897819, 146945235, 179398249],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3364611, 3364611, 3577585, 6494203, 6494203, 6494203, 3364611, 6494203, 6494203, 6494203, 3182781, 6593844, 7227615, 4329347, 4329347, 2623556, 2123704]⟩,
⟨45487,96857914461,12256954019,0,0,0,0,[100922053, 100922053, 100433950, 100922053, 100922053, 100922053, 100433950, 100922053, 114147735, 114147735, 107875882, 60784528, 60784528, 60784528, 114147735, 60784528, 60784528, 60784528, 120637712, 59970169, 46896850, 91451210, 91451226, 146788320, 178647094],[3924546, 3924546, 3945192, 3924546, 3924546, 3924546, 3945192, 3924546, 3441759, 3441759, 3659971, 6643589, 6643589, 6643589, 3441759, 6643589, 6643589, 6643589, 3252980, 6737537, 8669431, 4351918, 4351918, 2627004, 2132782]⟩]
private theorem success : checkAll pk2_29_29_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_13_0 lg mn ≤ 91341284048287652 := by decide +kernel
theorem cert : Cert pk2_29_29_13_0 ![5000000000000,1490000000000,0,0] 91341284048287652 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_13_0 91341284048287652 ≤ 93616927120822395 := by decide +kernel
end pk2_29_29_13_0_v

namespace pk2_29_29_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![490317647931,15679611487,7068345374,0],
![0,112877768,0,0],
![0,0,0,0],
![0,92417859913,0,1201328630],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6527493526,598565954,245033621],
![331480792216,449949883302,0,1680760237],
![6386292467792,0,72833729760,0],
![38778190834782,0,0,0],
![0,969555037179,41586977306,0],
![37615316822010,0,20230004606,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1470188864859,113247230306,21139659590,551604723]
  | some i => match i.val with
    | 1 => ![379918035611,110417174710,10598993238,451680121]
    | 3 => ![375235368612,110550744118,10569040605,457173444]
    | 4 => ![375235368612,110550744118,10569040605,457173444]
    | 5 => ![1391689655269,111436925522,20010929970,589849603]
    | 7 => ![1581402726269,112900858553,20923696450,554638519]
    | 9 => ![1401735781419,111668598236,20155381785,584955123]
    | 10 => ![1761091541269,113556114083,21332253325,543191919]
    | 12 => ![1416971394231,112019964097,20374454155,577532343]
    | 13 => ![1551577506489,115165749346,22309937285,516398628]
    | 15 => ![2370252319839,109753309510,17968201940,649920155]
    | 16 => ![2845896848919,163917779662,41038696850,518572011]
    | 17 => ![1799878589989,111986443543,20353552255,570612331]
    | 18 => ![1753062709269,111557847773,20086325018,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 113923387, 113923387, 107763495, 60721193, 60721193, 60721193, 113923387, 60721193, 60721193, 60721193, 113923387, 58414773, 41806058, 96419875, 96419909, 139497828, 172044872],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 3449564, 3449564, 3663881, 6650895, 6650895, 6650895, 3449564, 6650895, 6650895, 6650895, 3449564, 6916973, 9747562, 4114988, 4114987, 2787206, 2212575]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 96388836, 96388870, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 96388836, 96388870, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 157332149, 157332149, 146945235, 83836695, 83836695, 83836695, 146945235, 83836695, 83836695, 83836695, 115173298, 79993695, 54618959, 102642275, 104157015, 141043645, 173102419],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2450472, 2450472, 2623556, 4764852, 4764852, 4764852, 2623556, 4764852, 4764852, 4764852, 3406077, 4997543, 7415299, 3851780, 3789359, 2753238, 2199794]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 162744357, 162744357, 153802360, 86662597, 86662597, 86662597, 162744357, 86662597, 86662597, 86662597, 146945235, 82631748, 59300227, 104906586, 105102887, 141608419, 173488800],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2360284, 2360284, 2509291, 4596674, 4596674, 4596674, 2360284, 4596674, 4596674, 4596674, 2623556, 4836562, 6814824, 3763280, 3756450, 2740828, 2195124]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 158171983, 158171983, 149580849, 84283913, 84283913, 84283913, 115173298, 84283913, 84283913, 84283913, 146945235, 80411185, 54866852, 102762180, 104306706, 141073553, 173122879],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2436477, 2436477, 2579637, 4738237, 4738237, 4738237, 3406077, 4738237, 4738237, 4738237, 2623556, 4968715, 7379892, 3846708, 3784151, 2752581, 2199546]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 165119687, 146945235, 156047177, 87927479, 87927479, 87927479, 165119687, 87927479, 87927479, 87927479, 129133695, 83812548, 63734142, 105526227, 105526262, 142143350, 173854765],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2320703, 2623556, 2471884, 4530009, 4530009, 4530009, 2320703, 4530009, 4530009, 4530009, 3014949, 4766289, 6328258, 3741721, 3741720, 2729073, 2190701]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 159445662, 159445662, 150784546, 84962157, 84962157, 84962157, 159445662, 84962157, 84962157, 84962157, 159445662, 81044343, 55242802, 102944025, 104533724, 141118909, 173153909],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2415253, 2415253, 2559579, 4697872, 4697872, 4697872, 2415253, 4697872, 4697872, 4697872, 2415253, 4931034, 7326194, 3839016, 3776252, 2751584, 2199171]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 170456466, 170698469, 161419067, 90954364, 90954364, 90954364, 170698469, 90954364, 90954364, 90954364, 146945235, 86638224, 58564276, 104550610, 106539406, 141519630, 173428056],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2231772, 2228847, 2382369, 4377029, 4377029, 4377029, 2228847, 4377029, 4377029, 4377029, 2623556, 4598124, 6899726, 3775665, 3706470, 2742779, 2195858]⟩,
⟨42118,109752510269,5493631931,0,0,0,0,[104466219, 104466219, 104466219, 104466219, 104466219, 104466219, 104466219, 104466219, 145561251, 145561251, 137563380, 77512460, 77512460, 77512460, 145561251, 77512460, 77512460, 77512460, 115173298, 74089857, 78765498, 102040164, 102040198, 143956815, 175095418],[3778601, 3778601, 3778601, 3778601, 3778601, 3778601, 3778601, 3778601, 2653968, 2653968, 2829714, 5169291, 5169291, 5169291, 2653968, 5169291, 5169291, 5169291, 3406077, 5413209, 5082557, 3877249, 3877248, 2689224, 2175707]⟩,
⟨0,163916995952,0,0,0,0,0,[146945235, 146945235, 202924353, 202924353, 202924353, 202924353, 237911443, 202924353, 129133695, 129133695, 146945235, 148938139, 148938139, 148938139, 202924353, 148938139, 148938139, 148938139, 170456466, 140767587, 90502273, 119998896, 125947447, 145372803, 176064144],[2623556, 2623556, 1839373, 1839373, 1839373, 1839373, 1551069, 1839373, 3014949, 3014949, 2623556, 2590347, 2590347, 2590347, 1839373, 2590347, 2590347, 2590347, 2231772, 2759304, 4399878, 3270878, 3104218, 2658109, 2163999]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 159429565, 159429565, 146945235, 84897445, 84897445, 84897445, 159429565, 84897445, 84897445, 84897445, 129133695, 80983932, 64691235, 104512029, 104512064, 142258819, 173933761],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2415521, 2415521, 2623556, 4701723, 4701723, 4701723, 2415521, 4701723, 4701723, 4701723, 3014949, 4934629, 6229937, 3777007, 3777006, 2726536, 2189746]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 129133695, 129133695, 146945235, 84070116, 84070116, 84070116, 157875919, 84070116, 84070116, 84070116, 146945235, 80211600, 63536028, 104235110, 104235144, 142119449, 173838413],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3014949, 3014949, 2623556, 4750960, 4750960, 4750960, 2441410, 4750960, 4750960, 4750960, 2623556, 4982460, 6348610, 3786642, 3786641, 2729598, 2190899]⟩,
⟨52591,113246443560,13966007059,0,0,0,0,[122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 129133695, 129133695, 129133695, 87331213, 87331213, 87331213, 163894529, 87331213, 87331213, 87331213, 163894529, 83255919, 56555967, 103579198, 105326683, 141277337, 173262295],[3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3014949, 3014949, 3014949, 4560145, 4560145, 4560145, 2341118, 4560145, 4560145, 4560145, 2341118, 4799416, 7155736, 3812148, 3748663, 2748103, 2197861]⟩]
private theorem success : checkAll pk2_29_29_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_16_0 lg mn ≤ 97265314113479500 := by decide +kernel
theorem cert : Cert pk2_29_29_16_0 ![5000000000000,1490000000000,0,0] 97265314113479500 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_16_0 97265314113479500 ≤ 99540957186014243 := by decide +kernel
end pk2_29_29_16_0_v

namespace pk2_29_29_17_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![490317647931,15792489255,7068345374,0],
![0,0,0,0],
![0,92417859913,0,0],
![0,0,0,1201328630],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,598565954,0],
![0,6527493526,0,245033621],
![331480792216,218697096822,0,1680760237],
![6386292467792,231252786480,72833729760,0],
![38778190834782,0,0,0],
![0,739065171560,61816981911,0],
![37615316822010,230489865619,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1366516625649,110584804672,19342262170,602113788]
  | some i => match i.val with
    | 1 => ![379918035611,110417174710,10598993238,451680121]
    | 3 => ![375235368612,110550744118,10569040605,457173444]
    | 4 => ![375235368612,110550744118,10569040605,457173444]
    | 5 => ![1391689655269,111436925522,20010929970,589849603]
    | 7 => ![1581402726269,112900858553,20923696450,554638519]
    | 9 => ![1401735781419,111668598236,20155381785,584955123]
    | 10 => ![1761091541269,113556114083,21332253325,543191919]
    | 12 => ![1416971394231,112019964097,20374454155,577532343]
    | 13 => ![1551577506489,115165749346,22309937285,516398628]
    | 15 => ![2225834334269,109753309510,17968201940,649920155]
    | 16 => ![2704161133269,157846092121,38994918591,619906817]
    | 17 => ![1677678988269,111986443543,20353552255,570612331]
    | 18 => ![1632714681269,111557847773,20086325018,578099233]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 113923387, 113923387, 107763495, 60721193, 60721193, 60721193, 113923387, 60721193, 60721193, 60721193, 113923387, 58414773, 41806058, 96419875, 96419909, 139497828, 172044872],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 3449564, 3449564, 3663881, 6650895, 6650895, 6650895, 3449564, 6650895, 6650895, 6650895, 3449564, 6916973, 9747562, 4114988, 4114987, 2787206, 2212575]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 96388836, 96388870, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 96388836, 96388870, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 157332149, 157332149, 148787160, 83836695, 83836695, 83836695, 129133695, 83836695, 83836695, 83836695, 115173298, 79993695, 54618959, 102642275, 104157015, 141043645, 173102419],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2450472, 2450472, 2592863, 4764852, 4764852, 4764852, 3014949, 4764852, 4764852, 4764852, 3406077, 4997543, 7415299, 3851780, 3789359, 2753238, 2199794]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 162744357, 162744357, 153802360, 86662597, 86662597, 86662597, 162744357, 86662597, 86662597, 86662597, 129133695, 82631748, 59300227, 104906586, 105102887, 141608419, 173488800],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2360284, 2360284, 2509291, 4596674, 4596674, 4596674, 2360284, 4596674, 4596674, 4596674, 3014949, 4836562, 6814824, 3763280, 3756450, 2740828, 2195124]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 158171983, 158171983, 149580849, 84283913, 84283913, 84283913, 103936881, 84283913, 84283913, 84283913, 158171983, 80411185, 54866852, 102762180, 104306706, 141073553, 173122879],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2436477, 2436477, 2579637, 4738237, 4738237, 4738237, 3797018, 4738237, 4738237, 4738237, 2436477, 4968715, 7379892, 3846708, 3784151, 2752581, 2199546]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 165119687, 165119687, 156047177, 87927479, 87927479, 87927479, 146945235, 87927479, 87927479, 87927479, 103936881, 83812548, 63734142, 105526227, 105526262, 142143350, 173854765],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2320703, 2320703, 2471884, 4530009, 4530009, 4530009, 2623556, 4530009, 4530009, 4530009, 3797018, 4766289, 6328258, 3741721, 3741720, 2729073, 2190701]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 159445662, 159445662, 150784546, 84962157, 84962157, 84962157, 159445662, 84962157, 84962157, 84962157, 159445662, 81044343, 55242802, 102944025, 104533724, 141118909, 173153909],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2415253, 2415253, 2559579, 4697872, 4697872, 4697872, 2415253, 4697872, 4697872, 4697872, 2415253, 4931034, 7326194, 3839016, 3776252, 2751584, 2199171]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 170698469, 170698469, 161419067, 90954364, 90954364, 90954364, 146945235, 90954364, 90954364, 90954364, 170456466, 86638224, 58564276, 104550610, 106539406, 141519630, 173428056],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2228847, 2228847, 2382369, 4377029, 4377029, 4377029, 2623556, 4377029, 4377029, 4377029, 2231772, 4598124, 6899726, 3775665, 3706470, 2742779, 2195858]⟩,
⟨42118,109752510269,5493631931,0,0,0,0,[104466219, 104466219, 104466219, 104466219, 104466219, 104466219, 104466219, 104466219, 145561251, 145561251, 137563380, 77512460, 77512460, 77512460, 145561251, 77512460, 77512460, 77512460, 103936881, 74089857, 75201913, 102040164, 102040198, 143526884, 174801288],[3778601, 3778601, 3778601, 3778601, 3778601, 3778601, 3778601, 3778601, 2653968, 2653968, 2829714, 5169291, 5169291, 5169291, 2653968, 5169291, 5169291, 5169291, 3797018, 5413209, 5329223, 3877249, 3877248, 2698671, 2179262]⟩,
⟨0,157845305380,0,0,0,0,0,[170456466, 202924353, 202924353, 226062616, 202924353, 202924353, 226062616, 202924353, 115173298, 129133695, 115173298, 142610654, 142610654, 142610654, 202924353, 142610654, 142610654, 142610654, 202924353, 134860714, 87004871, 118307217, 123829542, 144950857, 175775477],[2231772, 1839373, 1839373, 1648707, 1839373, 1839373, 1648707, 1839373, 3406077, 3014949, 3406077, 2718805, 2718805, 2718805, 1839373, 2718805, 2718805, 2718805, 1839373, 2889103, 4576638, 3318274, 3163555, 2667381, 2167488]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 159429565, 159429565, 150669699, 84897445, 84897445, 84897445, 159429565, 84897445, 84897445, 84897445, 162909600, 80983932, 61675894, 104512029, 104512064, 141895032, 173684882],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2415521, 2415521, 2561493, 4701723, 4701723, 4701723, 2415521, 4701723, 4701723, 4701723, 2357531, 4934629, 6540757, 3777007, 3777006, 2734530, 2192754]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 129133695, 146945235, 123372335, 84070116, 84070116, 84070116, 129133695, 84070116, 84070116, 84070116, 161355954, 80211600, 60566374, 104235110, 104235144, 141761174, 173593305],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3014949, 2623556, 3176365, 4750960, 4750960, 4750960, 3014949, 4750960, 4750960, 4750960, 2383420, 4982460, 6668756, 3786642, 3786641, 2737471, 2193861]⟩,
⟨45487,110584015489,9473736627,0,0,0,0,[112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 129133695, 146945235, 145113161, 81766516, 81766516, 81766516, 153549972, 81766516, 81766516, 81766516, 155227738, 78061129, 53997803, 102341824, 103464095, 140968706, 173051150],[3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3014949, 2623556, 2663814, 4888055, 4888055, 4888055, 2513497, 4888055, 4888055, 4888055, 2485539, 5131313, 7504020, 3864489, 3817017, 2754885, 2200413]⟩]
private theorem success : checkAll pk2_29_29_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_17_0 lg mn ≤ 96609705908419413 := by decide +kernel
theorem cert : Cert pk2_29_29_17_0 ![5000000000000,1490000000000,0,0] 96609705908419413 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_17_0 96609705908419413 ≤ 98885348980954156 := by decide +kernel
end pk2_29_29_17_0_v

namespace pk2_29_29_1_0_v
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
![331480792216,218697096822,0,1680760237],
![6386292467792,231252786480,72833729760,0],
![40905757438182,0,0,0],
![0,714013198221,67169889412,0],
![38408058643611,239547902064,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1366516625649,110584804672,19342262072,602113788]
  | some i => match i.val with
    | 1 => ![379918035610,110417254980,10598993238,451680121]
    | 3 => ![375235368612,110550744119,10569041043,457173444]
    | 4 => ![375235368612,110550744119,10569041043,457173444]
    | 5 => ![1391689655268,111436925522,20010929890,589849603]
    | 7 => ![1581402726268,112900858553,20923696290,554638519]
    | 9 => ![1401735781419,111668598236,20155381616,584955123]
    | 10 => ![1761091541268,113556114083,21332253156,543191919]
    | 12 => ![1416971394231,112019964097,20374454142,577532343]
    | 13 => ![1551577506489,115165749346,22309937116,516398628]
    | 15 => ![2225834334268,109753309511,17968201940,649920155]
    | 16 => ![2704161133268,157846092121,38994918591,548721521]
    | 17 => ![1677678988268,111986443543,20353552086,570612331]
    | 18 => ![1632714681268,111557847773,20086325251,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 113923387, 113923387, 107763495, 60721193, 60721193, 60721193, 113923387, 60721193, 60721193, 60721193, 113923387, 58414773, 41806058, 96419875, 96419890, 145831568, 177992547],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 3449564, 3449564, 3663881, 6650895, 6650895, 6650895, 3449564, 6650895, 6650895, 6650895, 3449564, 6916973, 9747562, 4114988, 4114988, 2648028, 2140693]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 96388836, 96388852, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 96388836, 96388852, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 157332149, 157332149, 148787160, 83836695, 83836695, 83836695, 146945235, 83836695, 83836695, 83836695, 146945235, 79993695, 54618959, 102642275, 104156996, 147377385, 179050094],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2450472, 2450472, 2592863, 4764852, 4764852, 4764852, 2623556, 4764852, 4764852, 4764852, 2623556, 4997543, 7415299, 3851780, 3789360, 2616355, 2127912]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 162744357, 162744357, 153802360, 86662597, 86662597, 86662597, 162744357, 86662597, 86662597, 86662597, 146945235, 82631748, 59300227, 104906586, 105102868, 147942159, 179436475],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2360284, 2360284, 2509291, 4596674, 4596674, 4596674, 2360284, 4596674, 4596674, 4596674, 2623556, 4836562, 6814824, 3763280, 3756450, 2606944, 2123242]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 158171983, 158171983, 149580849, 84283913, 84283913, 84283913, 158171983, 84283913, 84283913, 84283913, 158171983, 80411185, 54866852, 102762180, 104306687, 147407293, 179070554],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2436477, 2436477, 2579637, 4738237, 4738237, 4738237, 2436477, 4738237, 4738237, 4738237, 2436477, 4968715, 7379892, 3846708, 3784151, 2615856, 2127664]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 165119687, 165119687, 156047177, 87927479, 87927479, 87927479, 165119687, 87927479, 87927479, 87927479, 115173298, 83812548, 63734142, 105526227, 105526243, 148477090, 179802440],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2320703, 2320703, 2471884, 4530009, 4530009, 4530009, 2320703, 4530009, 4530009, 4530009, 3406077, 4766289, 6328258, 3741721, 3741720, 2598030, 2118819]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 159445662, 159445662, 150784546, 84962157, 84962157, 84962157, 159445662, 84962157, 84962157, 84962157, 159445662, 81044343, 55242802, 102944025, 104533705, 147452649, 179101584],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2415253, 2415253, 2559579, 4697872, 4697872, 4697872, 2415253, 4697872, 4697872, 4697872, 2415253, 4931034, 7326194, 3839016, 3776253, 2615101, 2127289]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 170456466, 146945235, 161419067, 90954364, 90954364, 90954364, 170698469, 90954364, 90954364, 90954364, 170698469, 86638224, 58564276, 104550610, 106539387, 147853370, 179375731],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2231772, 2623556, 2382369, 4377029, 4377029, 4377029, 2228847, 4377029, 4377029, 4377029, 2228847, 4598124, 6899726, 3775665, 3706471, 2608423, 2123976]⟩,
⟨42118,109752510269,5493631931,0,0,0,0,[104466219, 104466219, 104466219, 104466219, 104466219, 104466219, 104466219, 104466219, 145561251, 145561251, 137563380, 77512460, 77512460, 77512460, 145561251, 77512460, 77512460, 77512460, 149041285, 74089857, 75201913, 102040164, 102040179, 149860624, 180748963],[3778601, 3778601, 3778601, 3778601, 3778601, 3778601, 3778601, 3778601, 2653968, 2653968, 2829714, 5169291, 5169291, 5169291, 2653968, 5169291, 5169291, 5169291, 2588628, 5413209, 5329223, 3877249, 3877249, 2574975, 2107379]⟩,
⟨0,157845305380,0,0,0,0,0,[202924353, 226062616, 170456466, 226062616, 146945235, 170456466, 170456466, 170456466, 170456466, 146945235, 129133695, 142610654, 142610654, 142610654, 202924353, 142610654, 142610654, 142610654, 170456466, 134860714, 87004871, 118307217, 123829523, 151284597, 181723152],[1839373, 1648707, 2231772, 1648707, 2623556, 2231772, 2231772, 2231772, 2231772, 2623556, 3014949, 2718805, 2718805, 2718805, 1839373, 2718805, 2718805, 2718805, 2231772, 2889103, 4576638, 3318274, 3163556, 2551246, 2095606]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 146945235, 146945235, 150669699, 84897445, 84897445, 84897445, 159429565, 84897445, 84897445, 84897445, 146945235, 80983932, 61675894, 104512029, 104512045, 148228772, 179632557],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2623556, 2623556, 2561493, 4701723, 4701723, 4701723, 2415521, 4701723, 4701723, 4701723, 2623556, 4934629, 6540757, 3777007, 3777007, 2602168, 2120872]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 146945235, 146945235, 129133695, 84070116, 84070116, 84070116, 129133695, 84070116, 84070116, 84070116, 103936881, 80211600, 60566374, 104235110, 104235126, 148094914, 179540980],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2623556, 2623556, 3014949, 4750960, 4750960, 4750960, 3014949, 4750960, 4750960, 4750960, 3797018, 4982460, 6668756, 3786642, 3786641, 2604398, 2121979]⟩,
⟨45487,110584015489,9473736627,0,0,0,0,[112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 146945235, 129133695, 145113161, 81766516, 81766516, 81766516, 153549972, 81766516, 81766516, 81766516, 155227738, 78061129, 53997803, 102341824, 103464076, 147302446, 178998825],[3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 2623556, 3014949, 2663814, 4888055, 4888055, 4888055, 2513497, 4888055, 4888055, 4888055, 2485539, 5131313, 7504020, 3864489, 3817018, 2617604, 2128531]⟩]
private theorem success : checkAll pk2_29_29_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_1_0 lg mn ≤ 98536679713058399 := by decide +kernel
theorem cert : Cert pk2_29_29_1_0 ![5000000000000,1490000000000,0,0] 98536679713058399 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_1_0 98536679713058399 ≤ 100812322785593142 := by decide +kernel
end pk2_29_29_1_0_v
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

namespace pk2_29_29_20_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![353895769618,131739425988,3940171526,0],
![0,0,0,0],
![307932248583,0,0,0],
![0,0,0,1291290580],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3046685511,1274068486,0],
![0,0,0,168021535],
![448717934616,444886082891,159202422,624403560],
![6414458118541,0,73689665096,1069405282],
![38750025184034,0,0,0],
![0,969577017452,41600429201,0],
![37615316822010,0,20216552711,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![998784579218,99780076594,19155999878,608593887]
  | some i => match i.val with
    | 1 => ![379917954010,95436243478,13952204164,451680078]
    | 3 => ![375235371010,95436243478,13952204020,457173505]
    | 4 => ![375235371010,95436243478,13952204020,457173505]
    | 5 => ![943316144517,97930827258,18092156249,645607427]
    | 7 => ![1184147856839,99012589393,18714480889,623955207]
    | 9 => ![955009734598,98320670314,18316428039,637804475]
    | 10 => ![1413858824828,99556272475,19027253438,613073111]
    | 12 => ![978219304598,99196513529,18761571568,622316907]
    | 13 => ![1064393732598,102180958248,20414336729,568909664]
    | 15 => ![1769939272195,97163099959,17584618528,665462739]
    | 16 => ![2033943069802,140572551114,34931907040,518572011]
    | 17 => ![1354943569928,97933801533,18093869733,645547743]
    | 18 => ![1319243726948,97439130651,17789565059,656793179]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41806058, 96388836, 96388870, 139497828, 172035335],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9747562, 4116301, 4116300, 2787206, 2212690]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41690515, 96388836, 96388870, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41690515, 96388836, 96388870, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 128094875, 128094875, 121056695, 68211470, 68211470, 68211470, 128094875, 68211470, 68211470, 68211470, 135502250, 67359461, 50680108, 100678942, 100678976, 140568441, 172777315],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3044053, 3044053, 3241242, 5899864, 5899864, 5899864, 3044053, 5899864, 5899864, 5899864, 2875005, 5977249, 8006517, 3934829, 3934828, 2763680, 2203723]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 131713040, 131713040, 124476060, 70138171, 70138171, 70138171, 131713040, 70138171, 70138171, 70138171, 129133695, 69158086, 56622755, 101323838, 101323872, 141285394, 173267807],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2958270, 2958270, 3145442, 5727985, 5727985, 5727985, 2958270, 5727985, 5727985, 5727985, 3014949, 5813887, 7147138, 3907550, 3907549, 2747926, 2197795]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 129398779, 129398779, 122288956, 68905809, 68905809, 68905809, 129398779, 68905809, 68905809, 68905809, 136806154, 68007644, 50968649, 100911348, 100911382, 140603252, 172801131],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3009124, 3009124, 3206718, 5836800, 5836800, 5836800, 3009124, 5836800, 5836800, 5836800, 2846353, 5918377, 7961024, 3924998, 3924997, 2762915, 2203435]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 133531486, 133531486, 126194591, 71106508, 71106508, 71106508, 133531486, 71106508, 71106508, 71106508, 129133695, 70062053, 62290990, 101647954, 101647989, 141969241, 173735650],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2918311, 2918311, 3097293, 5650851, 5650851, 5650851, 2918311, 5650851, 5650851, 5650851, 3014949, 5734048, 6476512, 3893840, 3893838, 2732899, 2192141]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 131986824, 131986824, 124734801, 70283963, 70283963, 70283963, 129133695, 70283963, 70283963, 70283963, 139394199, 69294187, 51541357, 101372636, 101372671, 140672347, 172848401],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2952254, 2952254, 3138192, 5716372, 5716372, 5716372, 3014949, 5716372, 5716372, 5716372, 2789483, 5801525, 7870729, 3905486, 3905484, 2761397, 2202864]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 141595925, 141595925, 133815929, 75400884, 75400884, 75400884, 129133695, 75400884, 75400884, 75400884, 115173298, 74070965, 53667756, 102518351, 103085381, 140928887, 173023909],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2741102, 2741102, 2912061, 5315450, 5315450, 5315450, 3014949, 5315450, 5315450, 5315450, 3406077, 5414714, 7551161, 3857022, 3833036, 2755760, 2200743]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 125144074, 125144074, 118268026, 66640146, 66640146, 66640146, 125144074, 66640146, 66640146, 66640146, 132551449, 65892589, 71077461, 100152996, 100153030, 143029288, 174460865],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3126726, 3126726, 3319372, 6042582, 6042582, 6042582, 3126726, 6042582, 6042582, 6042582, 2939847, 6110480, 5653165, 3957077, 3957075, 2709605, 2183376]⟩,
⟨0,140571766325,0,0,0,0,0,[203092429, 203092429, 203092429, 203092429, 203092429, 203092429, 202924353, 203092429, 129133695, 146945235, 146945235, 120346922, 120346922, 120346922, 170456466, 120346922, 120346922, 120346922, 146945235, 116029261, 77591891, 114090364, 118129495, 143815224, 174998551],[1837988, 1837988, 1837988, 1837988, 1837988, 1837988, 1839373, 1837988, 3014949, 2623556, 2623556, 3261127, 3261127, 3261127, 2231772, 3261127, 3261127, 3261127, 2623556, 3382095, 5163792, 3443755, 3323253, 2692335, 2176878]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 128104836, 128104836, 121066109, 68216775, 68216775, 68216775, 115173298, 68216775, 68216775, 68216775, 135512211, 67364412, 60837226, 100680717, 100680752, 141793851, 173615660],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3043774, 3043774, 3240978, 5899383, 5899383, 5899383, 3406077, 5899383, 5899383, 5899383, 2874786, 5976799, 6637509, 3934754, 3934753, 2736753, 2193591]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 126335622, 126335622, 119394104, 67274654, 67274654, 67274654, 126335622, 67274654, 67274654, 67274654, 133742997, 66484919, 59956312, 100365376, 100365410, 141687573, 173542951],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3093342, 3093342, 3287823, 5984952, 5984952, 5984952, 3093342, 5984952, 5984952, 5984952, 2913663, 6056681, 6739135, 3948093, 3948092, 2739088, 2194470]⟩,
⟨52591,99779287367,16691622650,0,0,0,0,[111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 129133695, 115173298, 126901988, 71505103, 71505103, 71505103, 115173298, 71505103, 71505103, 71505103, 141687386, 70434153, 52048817, 101735277, 101781405, 140733570, 172890285],[3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3014949, 3406077, 3077474, 5619101, 5619101, 5619101, 3406077, 5619101, 5619101, 5619101, 2739093, 5704408, 7790721, 3890146, 3888195, 2760052, 2202357]⟩]
private theorem success : checkAll pk2_29_29_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_20_0 lg mn ≤ 91115548189572387 := by decide +kernel
theorem cert : Cert pk2_29_29_20_0 ![5000000000000,1490000000000,0,0] 91115548189572387 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_20_0 91115548189572387 ≤ 93391191262107130 := by decide +kernel
end pk2_29_29_20_0_v

namespace pk2_29_29_21_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![353895769618,131739425988,3940171526,0],
![307932248583,0,0,0],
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
![448717934616,444799881536,73866604133,620839324],
![6414458118541,0,0,1069405282],
![0,0,0,0],
![38750025184034,739116642983,61816981911,0],
![37615316822010,230460374469,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![905069142598,96858703522,17358602458,675022994]
  | some i => match i.val with
    | 1 => ![379917954010,95436243478,13952204006,451680044]
    | 3 => ![375235371010,95436243478,13952204006,457173505]
    | 4 => ![375235371010,95436243478,13952204006,457173505]
    | 5 => ![943316144517,97930827258,18092156249,645607427]
    | 7 => ![1184147856839,99012589393,18714480889,623955207]
    | 9 => ![955009734598,98320670314,18316428039,637804475]
    | 10 => ![1413858824828,99556272475,19027253438,613073111]
    | 12 => ![978219304598,99196513529,18761571568,622316907]
    | 13 => ![1064393732598,102180958248,20414336729,568909664]
    | 15 => ![1715510371658,97163099959,17584618491,665462739]
    | 16 => ![1980525100598,138315889520,34161636306,548721521]
    | 17 => ![1308888293468,97933801533,18093869733,645547743]
    | 18 => ![1273886247598,97439130651,17789565059,656793179]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111329641, 55343019, 41806058, 96388836, 96388870, 139497828, 172035335],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3539807, 7311880, 9747562, 4116301, 4116300, 2787206, 2212690]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111329641, 55343019, 41690515, 96388836, 96388870, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3539807, 7311880, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111329641, 55343019, 41690515, 96388836, 96388870, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3539807, 7311880, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 128094875, 128094875, 121056695, 68211470, 68211470, 68211470, 128094875, 68211470, 68211470, 68211470, 135399130, 67308199, 50680108, 100678942, 100678976, 140568441, 172777315],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3044053, 3044053, 3241242, 5899864, 5899864, 5899864, 3044053, 5899864, 5899864, 5899864, 2877271, 5981905, 8006517, 3934829, 3934828, 2763680, 2203723]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 131713040, 131713040, 124476060, 70138171, 70138171, 70138171, 131713040, 70138171, 70138171, 70138171, 129133695, 69106824, 56622755, 101323838, 101323872, 141285394, 173267807],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2958270, 2958270, 3145442, 5727985, 5727985, 5727985, 2958270, 5727985, 5727985, 5727985, 3014949, 5818543, 7147138, 3907550, 3907549, 2747926, 2197795]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 129398779, 129398779, 122288956, 68905809, 68905809, 68905809, 129398779, 68905809, 68905809, 68905809, 136703034, 67956382, 50968649, 100911348, 100911382, 140603252, 172801131],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3009124, 3009124, 3206718, 5836800, 5836800, 5836800, 3009124, 5836800, 5836800, 5836800, 2848619, 5923033, 7961024, 3924998, 3924997, 2762915, 2203435]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 133531486, 133531486, 126194591, 71106508, 71106508, 71106508, 133531486, 71106508, 71106508, 71106508, 140835741, 70010791, 62290990, 101647954, 101647989, 141969241, 173735650],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2918311, 2918311, 3097293, 5650851, 5650851, 5650851, 2918311, 5650851, 5650851, 5650851, 2757807, 5738132, 6476512, 3893840, 3893838, 2732899, 2192141]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 131986824, 131986824, 124734801, 70283963, 70283963, 70283963, 115173298, 70283963, 70283963, 70283963, 139291079, 69242925, 51541357, 101372636, 101372671, 140672347, 172848401],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2952254, 2952254, 3138192, 5716372, 5716372, 5716372, 3406077, 5716372, 5716372, 5716372, 2791749, 5806181, 7870729, 3905486, 3905484, 2761397, 2202864]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 141595925, 141595925, 133815929, 75400884, 75400884, 75400884, 141595925, 75400884, 75400884, 75400884, 146945235, 74019703, 53667756, 102518351, 103085381, 140928887, 173023909],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2741102, 2741102, 2912061, 5315450, 5315450, 5315450, 2741102, 5315450, 5315450, 5315450, 2623556, 5418797, 7551161, 3857022, 3833036, 2755760, 2200743]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 125144074, 125144074, 118268026, 66640146, 66640146, 66640146, 125144074, 66640146, 66640146, 66640146, 132448329, 65841327, 69734397, 100152996, 100153030, 142867254, 174350012],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3126726, 3126726, 3319372, 6042582, 6042582, 6042582, 3126726, 6042582, 6042582, 6042582, 2942113, 6115136, 5761543, 3957077, 3957075, 2713166, 2184716]⟩,
⟨0,138315100518,0,0,0,0,0,[198614111, 198614111, 198614111, 198614111, 198614111, 198614111, 198614111, 198614111, 170456466, 146945235, 129133695, 117962183, 117962183, 117962183, 146945235, 117962183, 117962183, 117962183, 170456466, 113751783, 76273770, 113452794, 117331287, 143656199, 174889757],[1891466, 1891466, 1891466, 1891466, 1891466, 1891466, 1891466, 1891466, 2231772, 2623556, 3014949, 3327941, 3327941, 3327941, 2623556, 3327941, 3327941, 3327941, 2231772, 3455535, 5255031, 3465937, 3345616, 2695830, 2178192]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 128104836, 128104836, 121066109, 68216775, 68216775, 68216775, 128104836, 68216775, 68216775, 68216775, 135409091, 67313150, 59700787, 100680717, 100680752, 141656745, 173521861],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3043774, 3043774, 3240978, 5899383, 5899383, 5899383, 3043774, 5899383, 5899383, 5899383, 2877052, 5981455, 6768614, 3934754, 3934753, 2739766, 2194724]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 126335622, 126335622, 119394104, 67274654, 67274654, 67274654, 126335622, 67274654, 67274654, 67274654, 133639877, 66433657, 58837091, 100365376, 100365410, 141552544, 173450574],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3093342, 3093342, 3287823, 5984952, 5984952, 5984952, 3093342, 5984952, 5984952, 5984952, 2915929, 6061336, 6868253, 3948093, 3948092, 2742056, 2195586]⟩,
⟨45487,96857914461,12256954019,0,0,0,0,[100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 123830027, 123830027, 117026179, 65940406, 65940406, 65940406, 123830027, 65940406, 65940406, 65940406, 131134282, 65188101, 49736339, 99918782, 99918817, 140454580, 172699419],[3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3163541, 3163541, 3354165, 6106137, 6106137, 6106137, 3163541, 6106137, 6106137, 6106137, 2970988, 6178895, 8161509, 3966984, 3966983, 2766182, 2204664]⟩]
private theorem success : checkAll pk2_29_29_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_21_0 lg mn ≤ 90816227903578630 := by decide +kernel
theorem cert : Cert pk2_29_29_21_0 ![5000000000000,1490000000000,0,0] 90816227903578630 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_21_0 90816227903578630 ≤ 93091870976113373 := by decide +kernel
end pk2_29_29_21_0_v

namespace pk2_29_29_24_0_v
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
![0,65374943399,0,0],
![0,0,0,1403986754],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,352400204],
![0,7605456106,0,0],
![641767065332,276324513016,66899699667,683775509],
![5790673600102,210688646725,0,1020457828],
![39488882833686,0,0,0],
![0,733396058693,70002527826,0],
![37615316822010,230489865619,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1470188864860,113247230306,21139659590,564356636]
  | some i => match i.val with
    | 1 => ![379918035612,110417174710,10598993238,451680158]
    | 3 => ![375235368612,110550752683,10569040605,457173631]
    | 4 => ![375235368612,110550752683,10569040605,457173631]
    | 5 => ![1391689655270,111436925522,20010930014,606881291]
    | 7 => ![1581402726270,112900858553,20923696450,554638519]
    | 9 => ![1401735781420,111668598236,20155381785,601033391]
    | 10 => ![1761091541270,113556114083,21332253325,543191919]
    | 12 => ![1416971394232,112019964097,20374454240,592164076]
    | 13 => ![1551577506490,115165749346,22309937285,524703821]
    | 15 => ![2361928241270,109348377463,18250631366,640093795]
    | 16 => ![2551727464254,225467571271,44580394495,548721521]
    | 17 => ![1799878589990,111986443543,20353552255,570612331]
    | 18 => ![1753062709270,111557847773,20086325024,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 78364166, 78364166, 78364166, 55603719, 55603719, 55603719, 78364166, 55603719, 55603719, 55603719, 78364166, 51907518, 38966569, 87937444, 87937478, 139497828, 172044872],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5110337, 5110337, 5110337, 7278320, 7278320, 7278320, 5110337, 7278320, 7278320, 7278320, 5110337, 7812998, 10470719, 4529506, 4529504, 2787206, 2212575]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 87906405, 87906439, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4531074, 4531073, 2787512, 2212690]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 87906405, 87906439, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4531074, 4531073, 2787512, 2212690]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 121772928, 121772928, 121772928, 78719221, 78719221, 78719221, 121772928, 78719221, 78719221, 78719221, 121772928, 73486440, 51779470, 94159844, 95674584, 141043645, 173102419],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3221175, 3221175, 3221175, 5085760, 5085760, 5085760, 3221175, 5085760, 5085760, 5085760, 3221175, 5461275, 7833187, 4215023, 4146514, 2753238, 2199794]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 137632572, 137632572, 137632572, 81545123, 81545123, 81545123, 137632572, 81545123, 81545123, 81545123, 137632572, 76124493, 56460738, 96424155, 96620456, 141608419, 173488800],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2828193, 2828193, 2828193, 4901231, 4901231, 4901231, 2828193, 4901231, 4901231, 4901231, 2828193, 5265363, 7167995, 4114807, 4106504, 2740828, 2195124]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 122612762, 122612762, 122612762, 79166439, 79166439, 79166439, 122612762, 79166439, 79166439, 79166439, 122612762, 73903930, 52027363, 94279749, 95824275, 141073553, 173122879],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3197645, 3197645, 3197645, 5054805, 5054805, 5054805, 3197645, 5054805, 5054805, 5054805, 3197645, 5428020, 7794103, 4208963, 4140182, 2752581, 2199546]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 152654209, 152654209, 146965035, 82810004, 82810004, 82810004, 152654209, 82810004, 82810004, 82810004, 146945235, 77305293, 60894653, 97043796, 97043831, 142143350, 173854765],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2528423, 2528423, 2623226, 4825954, 4825954, 4825954, 2528423, 4825954, 4825954, 4825954, 2623556, 5183630, 6630884, 4088596, 4088595, 2729073, 2190701]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 123886441, 123886441, 123886441, 79844683, 79844683, 79844683, 123886441, 79844683, 79844683, 79844683, 115173298, 74537088, 52403313, 94461594, 96051293, 141118909, 173153909],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3161961, 3161961, 3161961, 5007858, 5007858, 5007858, 3161961, 5007858, 5007858, 5007858, 3406077, 5377585, 7734829, 4199772, 4130579, 2751584, 2199171]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 135139248, 135139248, 135139248, 85836889, 85836889, 85836889, 135139248, 85836889, 85836889, 85836889, 129133695, 80130969, 55724787, 96068179, 98056975, 141519630, 173428056],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2882982, 2882982, 2882982, 4645814, 4645814, 4645814, 2882982, 4645814, 4645814, 4645814, 3014949, 4988041, 7262735, 4129865, 4045739, 2742779, 2195858]⟩,
⟨42118,109347589900,5581468953,0,0,0,0,[106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 137593107, 137593107, 130033046, 73269379, 73269379, 73269379, 137593107, 73269379, 73269379, 73269379, 137593107, 68398871, 75720611, 93850406, 93850440, 143932034, 175078465],[3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 2829061, 2829061, 2995186, 5478565, 5478565, 5478565, 2829061, 5478565, 5478565, 5478565, 2829061, 5882843, 5293319, 4230662, 4230660, 2689768, 2175912]⟩,
⟨0,225466790928,0,0,0,0,0,[213319466, 213319466, 202924353, 213319466, 202924353, 170456466, 213319466, 170456466, 129133695, 146945235, 129133695, 154785673, 154785673, 154785673, 170456466, 154785673, 154785673, 154785673, 146945235, 144496452, 80404005, 108005422, 121135169, 144497064, 175465021],[1753714, 1753714, 1839373, 1753714, 1839373, 2231772, 1753714, 2231772, 3014949, 2623556, 3014949, 2492905, 2492905, 2492905, 2231772, 2492905, 2492905, 2492905, 2623556, 2677366, 4969142, 3655464, 3239043, 2677352, 2171240]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 149819392, 149819392, 141587557, 79779970, 79779970, 79779970, 149819392, 79779970, 79779970, 79779970, 146945235, 74476677, 61851746, 96029598, 96029633, 142258819, 173933761],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2575662, 2575662, 2741286, 5012337, 5012337, 5012337, 2575662, 5012337, 5012337, 5012337, 2623556, 5382397, 6521635, 4131497, 4131496, 2726536, 2189746]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 140119276, 78952642, 78952642, 78952642, 148265746, 78952642, 78952642, 78952642, 115173298, 73704345, 60696539, 95752679, 95752713, 142119449, 173838413],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2773550, 5069603, 5069603, 5069603, 2601551, 5069603, 5069603, 5069603, 3406077, 5443918, 6653740, 4143211, 4143209, 2729598, 2190899]⟩,
⟨52591,113246443560,13966007059,0,0,0,0,[122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 128335308, 128335308, 128335308, 82213739, 82213739, 82213739, 128335308, 82213739, 82213739, 82213739, 128335308, 76748664, 53716478, 95096767, 96844252, 141277337, 173262295],[3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3037317, 3037317, 3037317, 4861439, 4861439, 4861439, 3037317, 4861439, 4861439, 4861439, 3037317, 5222159, 7544202, 4170956, 4097037, 2748103, 2197861]⟩]
private theorem success : checkAll pk2_29_29_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_24_0 lg mn ≤ 95758231671531786 := by decide +kernel
theorem cert : Cert pk2_29_29_24_0 ![5000000000000,1490000000000,0,0] 95758231671531786 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_24_0 95758231671531786 ≤ 98033874744066529 := by decide +kernel
end pk2_29_29_24_0_v

namespace pk2_29_29_25_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![64958243600,9960603697,5415395506,0],
![0,0,0,0],
![0,65777619319,0,0],
![0,0,0,1403986754],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7605456106,0,352400204],
![641767065332,487013159741,66899699667,683775509],
![5790673600102,0,0,1020457828],
![0,0,0,0],
![39488882833686,963885924312,70002527826,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1399879542760,110584804672,19342262170,602114191]
  | some i => match i.val with
    | 1 => ![379918035612,110417174710,10598993238,451680158]
    | 3 => ![375235368612,110550729619,10569040605,457173631]
    | 4 => ![375235368612,110550729619,10569040605,457173631]
    | 5 => ![1391689655270,111436925522,20010930014,606881291]
    | 7 => ![1581402726270,112900858553,20923696450,554638519]
    | 9 => ![1401735781420,111668598236,20155381785,601033391]
    | 10 => ![1761091541270,113556114539,21332253325,543191919]
    | 12 => ![1416971394232,112019964097,20374454240,592164076]
    | 13 => ![1551577506490,115165749346,22309937285,524703821]
    | 15 => ![2217510411270,109348377463,18250631366,640093795]
    | 16 => ![2427381205360,145989360120,42327254595,585846027]
    | 17 => ![1677678988270,111986443543,20353552255,570612331]
    | 18 => ![1632714681270,111557847773,20086325024,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 78364166, 78364166, 78364166, 55603719, 55603719, 55603719, 78364166, 55603719, 55603719, 55603719, 78364166, 51907518, 38966569, 87937444, 87937478, 139497828, 172044872],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5110337, 5110337, 5110337, 7278320, 7278320, 7278320, 5110337, 7278320, 7278320, 7278320, 5110337, 7812998, 10470719, 4529506, 4529504, 2787206, 2212575]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 87906405, 87906439, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4531074, 4531073, 2787512, 2212690]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 87906405, 87906439, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4531074, 4531073, 2787512, 2212690]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 121772928, 121772928, 121772928, 78719221, 78719221, 78719221, 121772928, 78719221, 78719221, 78719221, 121772928, 73486440, 51779470, 94159844, 95674584, 141043645, 173102419],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3221175, 3221175, 3221175, 5085760, 5085760, 5085760, 3221175, 5085760, 5085760, 5085760, 3221175, 5461275, 7833187, 4215023, 4146514, 2753238, 2199794]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 137632572, 137632572, 137632572, 81545123, 81545123, 81545123, 137632572, 81545123, 81545123, 81545123, 115173298, 76124493, 56460738, 96424155, 96620456, 141608419, 173488800],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2828193, 2828193, 2828193, 4901231, 4901231, 4901231, 2828193, 4901231, 4901231, 4901231, 3406077, 5265363, 7167995, 4114807, 4106504, 2740828, 2195124]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 122612762, 122612762, 122612762, 79166439, 79166439, 79166439, 122612762, 79166439, 79166439, 79166439, 122612762, 73903930, 52027363, 94279749, 95824275, 141073553, 173122879],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3197645, 3197645, 3197645, 5054805, 5054805, 5054805, 3197645, 5054805, 5054805, 5054805, 3197645, 5428020, 7794103, 4208963, 4140182, 2752581, 2199546]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 152654209, 152654209, 146965035, 82810004, 82810004, 82810004, 152654209, 82810004, 82810004, 82810004, 146945235, 77305293, 60894653, 97043796, 97043831, 142143350, 173854765],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2528423, 2528423, 2623226, 4825954, 4825954, 4825954, 2528423, 4825954, 4825954, 4825954, 2623556, 5183630, 6630884, 4088596, 4088595, 2729073, 2190701]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 123886441, 123886441, 123886441, 79844683, 79844683, 79844683, 123886441, 79844683, 79844683, 79844683, 123886441, 74537088, 52403313, 94461594, 96051293, 141118909, 173153909],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3161961, 3161961, 3161961, 5007858, 5007858, 5007858, 3161961, 5007858, 5007858, 5007858, 3161961, 5377585, 7734829, 4199772, 4130579, 2751584, 2199171]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 135139248, 135139248, 135139248, 85836889, 85836889, 85836889, 135139248, 85836889, 85836889, 85836889, 135139248, 80130969, 55724787, 96068179, 98056975, 141519630, 173428056],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2882982, 2882982, 2882982, 4645814, 4645814, 4645814, 2882982, 4645814, 4645814, 4645814, 2882982, 4988041, 7262735, 4129865, 4045739, 2742779, 2195858]⟩,
⟨42118,109347589900,5581468953,0,0,0,0,[106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 137593107, 137593107, 130033046, 73269379, 73269379, 73269379, 137593107, 73269379, 73269379, 73269379, 137593107, 68398871, 72157026, 93850406, 93850440, 143502104, 174784335],[3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 2829061, 2829061, 2995186, 5478565, 5478565, 5478565, 2829061, 5478565, 5478565, 5478565, 2829061, 5882843, 5567171, 4230662, 4230660, 2699216, 2179466]⟩,
⟨0,145988573834,0,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 146945235, 115173298, 129133695, 147810009, 147810009, 147810009, 202924353, 147810009, 147810009, 147810009, 202924353, 137984488, 77335695, 106521292, 118800309, 144126887, 175211770],[1839373, 1839373, 1839373, 2231772, 1839373, 2231772, 1839373, 1839373, 2623556, 3406077, 3014949, 2609146, 2609146, 2609146, 1839373, 2609146, 2609146, 2609146, 1839373, 2820460, 5181526, 3707100, 3304459, 2685487, 2174301]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 145681082, 145681082, 141587557, 79779970, 79779970, 79779970, 145681082, 79779970, 79779970, 79779970, 145681082, 74476677, 58836405, 96029598, 96029633, 141895032, 173684882],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2651335, 2651335, 2741286, 5012337, 5012337, 5012337, 2651335, 5012337, 5012337, 5012337, 2651335, 5382397, 6868332, 4131497, 4131496, 2734530, 2192754]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 141922146, 116780888, 140119276, 78952642, 78952642, 78952642, 141922146, 78952642, 78952642, 78952642, 141922146, 73704345, 57726885, 95752679, 95752713, 141761174, 173593305],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2733934, 3361037, 2773550, 5069603, 5069603, 5069603, 2733934, 5069603, 5069603, 5069603, 2733934, 5443918, 7005001, 4143211, 4143209, 2737471, 2193861]⟩,
⟨45487,110584015489,9473736627,0,0,0,0,[112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 122457583, 122457583, 122457583, 76649041, 76649041, 76649041, 122457583, 76649041, 76649041, 76649041, 122457583, 71553874, 51981559, 94257593, 94981664, 141068027, 173119099],[3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3201993, 3201993, 3201993, 5229055, 5229055, 5229055, 3201993, 5229055, 5229055, 5229055, 3201993, 5615216, 7801325, 4210083, 4175825, 2752702, 2199592]⟩]
private theorem success : checkAll pk2_29_29_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_25_0 lg mn ≤ 95102743049578111 := by decide +kernel
theorem cert : Cert pk2_29_29_25_0 ![5000000000000,1490000000000,0,0] 95102743049578111 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_25_0 95102743049578111 ≤ 97378386122112854 := by decide +kernel
end pk2_29_29_25_0_v

namespace pk2_29_29_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![265704626256,4943015815,2289156084,2193624],
![0,92972783482,0,0],
![0,0,0,0],
![0,0,0,1536736939],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1116276021,0],
![0,2929704719,0,191933282],
![729768195346,273873247293,1049771975,587893958],
![5790673600102,210611080130,66436696274,1202273576],
![0,0,0,0],
![39488882833687,963868020979,70002527826,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![998784579219,99780076594,19155999527,608593887]
  | some i => match i.val with
    | 1 => ![379918035611,95462085467,13946448539,451680220]
    | 3 => ![375235372764,95500193512,13937865223,457173632]
    | 4 => ![375235372764,95500193512,13937865223,457173632]
    | 5 => ![943316144518,97930827258,18092156445,645607427]
    | 7 => ![1184147856840,99012589393,18714480729,623955207]
    | 9 => ![955009734599,98320670314,18316427879,637804475]
    | 10 => ![1413858824829,99556272475,19027253634,613073111]
    | 12 => ![978219304599,99196513529,18761571764,622316907]
    | 13 => ![1064393732599,102180958248,20414336914,568909352]
    | 15 => ![1769913596599,97110741732,17585495824,667106787]
    | 16 => ![1811362834599,140007962808,37611700344,403989683]
    | 17 => ![1354943569929,97933801533,18093869427,645547743]
    | 18 => ![1319243726949,97439130651,17789564899,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95461036978,13945440248,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 94392995, 94392995, 89206567, 50264976, 50264976, 50264976, 94392995, 50264976, 50264976, 50264976, 94713540, 50149894, 38966569, 87915299, 87915334, 139497828, 172044872],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 4203239, 4203239, 4465364, 8071968, 8071968, 8071968, 4203239, 8071968, 8071968, 8071968, 4187167, 8090113, 10470719, 4530625, 4530623, 2787206, 2212575]⟩,
⟨50956,95499382471,13936857228,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 87906405, 87906439, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4531074, 4531073, 2787512, 2212690]⟩,
⟨50956,95499382471,13936857228,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 87906405, 87906439, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4531074, 4531073, 2787512, 2212690]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 118495948, 118495948, 111985182, 63099985, 63099985, 63099985, 118495948, 63099985, 63099985, 63099985, 124985925, 62131708, 47840619, 92211370, 92211404, 140568441, 172777315],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3312986, 3312986, 3516999, 6393404, 6393404, 6393404, 3312986, 6393404, 6393404, 6393404, 3131157, 6492874, 8490562, 4313500, 4313498, 2763680, 2203723]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 122114113, 122114113, 115404546, 65026686, 65026686, 65026686, 122114113, 65026686, 65026686, 65026686, 128604090, 63930334, 53783266, 92856265, 92856300, 141285394, 173267807],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3211616, 3211616, 3399598, 6195476, 6195476, 6195476, 3211616, 6195476, 6195476, 6195476, 3029787, 6308104, 7534662, 4280906, 4280905, 2747926, 2197795]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 119799852, 119799852, 113217442, 63794324, 63794324, 63794324, 119799852, 63794324, 63794324, 63794324, 126289829, 62779892, 48129160, 92394203, 92443810, 140603252, 172801131],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3276455, 3276455, 3474126, 6322076, 6322076, 6322076, 3276455, 6322076, 6322076, 6322076, 3094625, 6426287, 8439919, 4304259, 4301752, 2762915, 2203435]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 123932559, 123932559, 117123078, 65995022, 65995022, 65995022, 123932559, 65995022, 65995022, 65995022, 130422536, 64834301, 59451501, 93180382, 93180417, 141969241, 173735650],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3160669, 3160669, 3351450, 6101176, 6101176, 6101176, 3160669, 6101176, 6101176, 6101176, 2986628, 6215240, 6797372, 4264525, 4264524, 2732899, 2192141]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 122387897, 122387897, 115663287, 65172478, 65172478, 65172478, 122387897, 65172478, 65172478, 65172478, 128877874, 64066434, 48701868, 92671220, 92905099, 140672347, 172848401],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3203946, 3203946, 3392349, 6180499, 6180499, 6180499, 3203946, 6180499, 6180499, 6180499, 3022116, 6294122, 8340710, 4290259, 4278438, 2761397, 2202864]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 131996998, 131996998, 124744416, 70289398, 70289398, 70289398, 131996998, 70289398, 70289398, 70289398, 138486975, 68843213, 50828267, 93699750, 94617809, 140928887, 173023909],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2952030, 2952030, 3137923, 5715939, 5715939, 5715939, 2952030, 5715939, 5715939, 5715939, 2809419, 5842485, 7983158, 4238276, 4191877, 2755760, 2200743]⟩,
⟨42118,97109957253,8236107456,0,0,0,0,[102010075, 102010075, 102010075, 102010075, 102010075, 102010075, 102010075, 102010075, 115550248, 115550248, 109201333, 61531377, 61531377, 61531377, 115550248, 61531377, 61531377, 61531377, 122040225, 60667372, 68237334, 91686333, 91686367, 143029211, 174460813],[3878522, 3878522, 3878522, 3878522, 3878522, 3878522, 3878522, 3878522, 3395516, 3395516, 3613855, 6557429, 6557429, 6557429, 3395516, 6557429, 6557429, 6557429, 3213686, 6657104, 5897515, 4340035, 4340033, 2709607, 2183376]⟩,
⟨0,140007179692,0,0,0,0,0,[201980663, 201980663, 201980663, 201980663, 201980663, 201980663, 201980663, 201980663, 202924353, 170456466, 170456466, 123532009, 123532009, 123532009, 146945235, 123532009, 123532009, 123532009, 129133695, 118546575, 69260114, 102615164, 112438911, 143152605, 174545231],[1850778, 1850778, 1850778, 1850778, 1850778, 1850778, 1850778, 1850778, 1839373, 2231772, 2231772, 3171891, 3171891, 3171891, 2623556, 3171891, 3171891, 3171891, 3014949, 3311568, 5804620, 3852927, 3501212, 2706896, 2182356]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 118505909, 118505909, 111994595, 63105289, 63105289, 63105289, 118505909, 63105289, 63105289, 63105289, 124995886, 62136660, 57997737, 92213145, 92213179, 141793851, 173615660],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3312707, 3312707, 3516671, 6392859, 6392859, 6392859, 3312707, 6392859, 6392859, 6392859, 3130878, 6492366, 6970134, 4313410, 4313408, 2736753, 2193591]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 116736695, 116736695, 110322591, 62163169, 62163169, 62163169, 116736695, 62163169, 62163169, 62163169, 103936881, 61257166, 57116823, 91897803, 91897838, 141687573, 173542951],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3362275, 3362275, 3574844, 6489642, 6489642, 6489642, 3362275, 6489642, 6489642, 6489642, 3797018, 6589063, 7083536, 4329347, 4329346, 2739088, 2194470]⟩,
⟨52591,99779287367,16691622650,0,0,0,0,[111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 124681084, 124681084, 116961725, 66393617, 66393617, 66393617, 124681084, 66393617, 66393617, 66393617, 131171061, 65206400, 49209328, 92916676, 93313832, 140733570, 172890285],[3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3139697, 3139697, 3355970, 6064973, 6064973, 6064973, 3139697, 6064973, 6064973, 6064973, 2970179, 6177015, 8252803, 4277853, 4257781, 2760052, 2202357]⟩]
private theorem success : checkAll pk2_29_29_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_28_0 lg mn ≤ 89688143242046864 := by decide +kernel
theorem cert : Cert pk2_29_29_28_0 ![5000000000000,1490000000000,0,0] 89688143242046864 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_28_0 89688143242046864 ≤ 91963786314581607 := by decide +kernel
end pk2_29_29_28_0_v

namespace pk2_29_29_29_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![265704626256,4943015815,2289156084,0],
![0,0,0,2193624],
![0,0,0,0],
![0,92972783482,0,1536736939],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2929704719,1116276021,0],
![0,0,0,191933282],
![729768195346,273873247293,615962200,587893958],
![5790673600102,210611080130,66870506049,1202273576],
![39488882833687,0,0,0],
![0,733394946197,70002527826,0],
![37615316822010,230473074783,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![905069142599,96858703522,17358602654,678573882]
  | some i => match i.val with
    | 1 => ![379918035611,95462085466,13946448539,451680220]
    | 3 => ![375235372764,95500193512,13937865223,457173632]
    | 4 => ![375235372764,95500193512,13937865223,457173632]
    | 5 => ![943316144518,97930827258,18092156445,645607427]
    | 7 => ![1184147856840,99012589393,18714480729,623955207]
    | 9 => ![955009734599,98320670314,18316427879,637804475]
    | 10 => ![1413858824829,99556272475,19027253634,613073111]
    | 12 => ![978219304599,99196513529,18761571764,622316907]
    | 13 => ![1064393732599,102180958248,20414336914,568909352]
    | 15 => ![1715484506589,97110741732,17585495824,667106787]
    | 16 => ![1819825710599,140482277358,36096401374,475294371]
    | 17 => ![1308888293469,97933801533,18093869427,645547743]
    | 18 => ![1273886247599,97439130651,17789564899,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95461036978,13945440248,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 94392995, 94392995, 89206567, 50264976, 50264976, 50264976, 94392995, 50264976, 50264976, 50264976, 94713540, 50149894, 38966569, 87915299, 87915334, 139497828, 172044872],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 4203239, 4203239, 4465364, 8071968, 8071968, 8071968, 4203239, 8071968, 8071968, 8071968, 4187167, 8090113, 10470719, 4530625, 4530623, 2787206, 2212575]⟩,
⟨50956,95499382471,13936857228,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 87906405, 87906439, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4531074, 4531073, 2787512, 2212690]⟩,
⟨50956,95499382471,13936857228,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 87906405, 87906439, 139483888, 172035335],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 4531074, 4531073, 2787512, 2212690]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 118495948, 118495948, 111985182, 63099985, 63099985, 63099985, 118495948, 63099985, 63099985, 63099985, 124985925, 62131708, 47840619, 92211370, 92211404, 140568441, 172777315],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3312986, 3312986, 3516999, 6393404, 6393404, 6393404, 3312986, 6393404, 6393404, 6393404, 3131157, 6492874, 8490562, 4313500, 4313498, 2763680, 2203723]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 122114113, 122114113, 115404546, 65026686, 65026686, 65026686, 122114113, 65026686, 65026686, 65026686, 128604090, 63930334, 53783266, 92856265, 92856300, 141285394, 173267807],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3211616, 3211616, 3399598, 6195476, 6195476, 6195476, 3211616, 6195476, 6195476, 6195476, 3029787, 6308104, 7534662, 4280906, 4280905, 2747926, 2197795]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 119799852, 119799852, 113217442, 63794324, 63794324, 63794324, 119799852, 63794324, 63794324, 63794324, 126289829, 62779892, 48129160, 92394203, 92443810, 140603252, 172801131],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3276455, 3276455, 3474126, 6322076, 6322076, 6322076, 3276455, 6322076, 6322076, 6322076, 3094625, 6426287, 8439919, 4304259, 4301752, 2762915, 2203435]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 123932559, 123932559, 117123078, 65995022, 65995022, 65995022, 123932559, 65995022, 65995022, 65995022, 130422536, 64834301, 59451501, 93180382, 93180417, 141969241, 173735650],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3160669, 3160669, 3351450, 6101176, 6101176, 6101176, 3160669, 6101176, 6101176, 6101176, 2986628, 6215240, 6797372, 4264525, 4264524, 2732899, 2192141]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 122387897, 122387897, 115663287, 65172478, 65172478, 65172478, 115173298, 65172478, 65172478, 65172478, 128877874, 64066434, 48701868, 92671220, 92905099, 140672347, 172848401],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3203946, 3203946, 3392349, 6180499, 6180499, 6180499, 3406077, 6180499, 6180499, 6180499, 3022116, 6294122, 8340710, 4290259, 4278438, 2761397, 2202864]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 131996998, 131996998, 124744416, 70289398, 70289398, 70289398, 131996998, 70289398, 70289398, 70289398, 138486975, 68843213, 50828267, 93699750, 94617809, 140928887, 173023909],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2952030, 2952030, 3137923, 5715939, 5715939, 5715939, 2952030, 5715939, 5715939, 5715939, 2809419, 5842485, 7983158, 4238276, 4191877, 2755760, 2200743]⟩,
⟨42118,97109957253,8236107456,0,0,0,0,[102010075, 102010075, 102010075, 102010075, 102010075, 102010075, 102010075, 102010075, 115550248, 115550248, 109201333, 61531377, 61531377, 61531377, 115550248, 61531377, 61531377, 61531377, 122040225, 60667372, 66894270, 91686333, 91686367, 142867177, 174349959],[3878522, 3878522, 3878522, 3878522, 3878522, 3878522, 3878522, 3878522, 3395516, 3395516, 3613855, 6557429, 6557429, 6557429, 3395516, 6557429, 6557429, 6557429, 3213686, 6657104, 6019501, 4340035, 4340033, 2713168, 2184716]⟩,
⟨0,140481492559,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 146945235, 146945235, 146945235, 118840681, 118840681, 118840681, 129133695, 118840681, 118840681, 118840681, 170456466, 114167098, 69468943, 102716174, 110868653, 143177799, 174562467],[1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 2623556, 2623556, 2623556, 3303328, 3303328, 3303328, 3014949, 3303328, 3303328, 3303328, 2231772, 3441085, 5785653, 3848654, 3555845, 2706342, 2182148]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 118505909, 118505909, 111994595, 63105289, 63105289, 63105289, 118505909, 63105289, 63105289, 63105289, 124995886, 62136660, 56861298, 92213145, 92213179, 141656745, 173521861],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3312707, 3312707, 3516671, 6392859, 6392859, 6392859, 3312707, 6392859, 6392859, 6392859, 3130878, 6492366, 7116430, 4313410, 4313408, 2739766, 2194724]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 116736695, 116736695, 110322591, 62163169, 62163169, 62163169, 116736695, 62163169, 62163169, 62163169, 123226672, 61257166, 55997602, 91897803, 91897838, 141552544, 173450574],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3362275, 3362275, 3574844, 6489642, 6489642, 6489642, 3362275, 6489642, 6489642, 6489642, 3180446, 6589063, 7227615, 4329347, 4329346, 2742056, 2195586]⟩,
⟨45487,96857914461,12256954019,0,0,0,0,[100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 100433950, 100922053, 114231100, 114231100, 107954666, 60828920, 60828920, 60828920, 114231100, 60828920, 60828920, 60828920, 120721077, 60011610, 46896850, 91451210, 91451245, 140454580, 172699419],[3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3945192, 3924546, 3438858, 3438858, 3657230, 6638468, 6638468, 6638468, 3438858, 6638468, 6638468, 6638468, 3250645, 6732756, 8669431, 4351918, 4351917, 2766182, 2204664]⟩]
private theorem success : checkAll pk2_29_29_29_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_29_0 lg mn ≤ 89388905425880062 := by decide +kernel
theorem cert : Cert pk2_29_29_29_0 ![5000000000000,1490000000000,0,0] 89388905425880062 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_29_0 89388905425880062 ≤ 91664548498414805 := by decide +kernel
end pk2_29_29_29_0_v

namespace pk2_29_29_4_0_v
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
![0,3046685511,0,168021535],
![448717934616,444886082891,73848867518,624403560],
![6414458118541,0,0,1069405282],
![40877591787434,0,0,0],
![0,953583080557,67169889412,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![998784579218,99780076594,19155999709,608593887]
  | some i => match i.val with
    | 1 => ![379917954010,95436323748,13952204399,451680078]
    | 3 => ![375235371010,95436323748,13952204399,457173505]
    | 4 => ![375235371010,95436323748,13952204399,457173505]
    | 5 => ![943316144517,97930827258,18092156249,645607427]
    | 7 => ![1184147856839,99012589393,18714480889,623955207]
    | 9 => ![955009734597,98320670314,18316428039,637804475]
    | 10 => ![1413858824828,99556272475,19027253281,613073111]
    | 12 => ![978219304597,99196513529,18761571436,622316907]
    | 13 => ![1064393732597,102180958248,20414336729,568909664]
    | 15 => ![1769939272195,97163099959,17584618799,665462739]
    | 16 => ![2033943069802,140572551114,34931907040,619906817]
    | 17 => ![1354943569928,97933801533,18093869564,645547743]
    | 18 => ![1319243726948,97439130651,17789565059,656793179]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41806058, 96388836, 96388852, 145831568, 177983010],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9747562, 4116301, 4116301, 2648028, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41690515, 96388836, 96388852, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41690515, 96388836, 96388852, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 128094875, 128094875, 121056695, 68211470, 68211470, 68211470, 128094875, 68211470, 68211470, 68211470, 135502250, 67359461, 50680108, 100678942, 100678957, 146902181, 178724990],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3044053, 3044053, 3241242, 5899864, 5899864, 5899864, 3044053, 5899864, 5899864, 5899864, 2875005, 5977249, 8006517, 3934829, 3934829, 2624502, 2131841]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 131713040, 131713040, 124476060, 70138171, 70138171, 70138171, 131713040, 70138171, 70138171, 70138171, 129133695, 69158086, 56622755, 101323838, 101323853, 147619134, 179215482],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2958270, 2958270, 3145442, 5727985, 5727985, 5727985, 2958270, 5727985, 5727985, 5727985, 3014949, 5813887, 7147138, 3907550, 3907549, 2612326, 2125913]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 129398779, 129398779, 122288956, 68905809, 68905809, 68905809, 115173298, 68905809, 68905809, 68905809, 129133695, 68007644, 50968649, 100911348, 100911363, 146936992, 178748806],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3009124, 3009124, 3206718, 5836800, 5836800, 5836800, 3406077, 5836800, 5836800, 5836800, 3014949, 5918377, 7961024, 3924998, 3924998, 2623737, 2131553]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 133531486, 133531486, 126194591, 71106508, 71106508, 71106508, 133531486, 71106508, 71106508, 71106508, 115173298, 70062053, 62290990, 101647954, 101647970, 148302981, 179683325],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2918311, 2918311, 3097293, 5650851, 5650851, 5650851, 2918311, 5650851, 5650851, 5650851, 3406077, 5734048, 6476512, 3893840, 3893839, 2600931, 2120258]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 131986824, 131986824, 124734801, 70283963, 70283963, 70283963, 131986824, 70283963, 70283963, 70283963, 115173298, 69294187, 51541357, 101372636, 101372652, 147006087, 178796076],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2952254, 2952254, 3138192, 5716372, 5716372, 5716372, 2952254, 5716372, 5716372, 5716372, 3406077, 5801525, 7870729, 3905486, 3905485, 2622542, 2130982]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 141595925, 141595925, 133815929, 75400884, 75400884, 75400884, 115173298, 75400884, 75400884, 75400884, 129133695, 74070965, 53667756, 102518351, 103085362, 147262627, 178971584],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2741102, 2741102, 2912061, 5315450, 5315450, 5315450, 3406077, 5315450, 5315450, 5315450, 3014949, 5414714, 7551161, 3857022, 3833037, 2618267, 2128860]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 125144074, 125144074, 118268026, 66640146, 66640146, 66640146, 125144074, 66640146, 66640146, 66640146, 132551449, 65892589, 71077461, 100152996, 100153012, 149363028, 180408540],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3126726, 3126726, 3319372, 6042582, 6042582, 6042582, 3126726, 6042582, 6042582, 6042582, 2939847, 6110480, 5653165, 3957077, 3957076, 2583267, 2111494]⟩,
⟨0,140571766325,0,0,0,0,0,[203092429, 203092429, 202924353, 203092429, 203092429, 203092429, 203092429, 202924353, 115173298, 115173298, 115173298, 120346922, 120346922, 120346922, 170456466, 120346922, 120346922, 120346922, 146945235, 116029261, 77591891, 114090364, 118129476, 150148964, 180946226],[1837988, 1837988, 1839373, 1837988, 1837988, 1837988, 1837988, 1839373, 3406077, 3406077, 3406077, 3261127, 3261127, 3261127, 2231772, 3261127, 3261127, 3261127, 2623556, 3382095, 5163792, 3443755, 3323254, 2570170, 2104995]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 128104836, 128104836, 121066109, 68216775, 68216775, 68216775, 128104836, 68216775, 68216775, 68216775, 135512211, 67364412, 60837226, 100680717, 100680733, 148127591, 179563335],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3043774, 3043774, 3240978, 5899383, 5899383, 5899383, 3043774, 5899383, 5899383, 5899383, 2874786, 5976799, 6637509, 3934754, 3934753, 2603854, 2121709]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 115173298, 126335622, 119394104, 67274654, 67274654, 67274654, 126335622, 67274654, 67274654, 67274654, 133742997, 66484919, 59956312, 100365376, 100365391, 148021313, 179490626],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3406077, 3093342, 3287823, 5984952, 5984952, 5984952, 3093342, 5984952, 5984952, 5984952, 2913663, 6056681, 6739135, 3948093, 3948092, 2605625, 2122587]⟩,
⟨52591,99779287367,16691622650,0,0,0,0,[111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 129133695, 134280011, 126901988, 71505103, 71505103, 71505103, 134280011, 71505103, 71505103, 71505103, 129133695, 70434153, 52048817, 101735277, 101781386, 147067310, 178837960],[3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3014949, 2901863, 3077474, 5619101, 5619101, 5619101, 2901863, 5619101, 5619101, 5619101, 3014949, 5704408, 7790721, 3890146, 3888196, 2621522, 2130475]⟩]
private theorem success : checkAll pk2_29_29_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_4_0 lg mn ≤ 93042544224788487 := by decide +kernel
theorem cert : Cert pk2_29_29_4_0 ![5000000000000,1490000000000,0,0] 93042544224788487 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_4_0 93042544224788487 ≤ 95318187297323230 := by decide +kernel
end pk2_29_29_4_0_v

namespace pk2_29_29_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![353895769618,131739425988,3940171526,0],
![0,0,0,0],
![307932248583,0,0,0],
![0,0,0,1297260911],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1256331871,0],
![0,3132886866,0,165615440],
![448717934616,444799881536,73866604133,620839324],
![6414458118541,0,0,1069405282],
![40877591787434,0,0,0],
![0,714064669644,47712488301,0],
![38408058643611,239518410913,19457401111,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![905069142597,96858703522,17358602335,675022994]
  | some i => match i.val with
    | 1 => ![379917954010,95436323748,13952204399,451680044]
    | 3 => ![375235371010,95436323748,13952204399,457173505]
    | 4 => ![375235371010,95436323748,13952204399,457173505]
    | 5 => ![943316144517,97930827258,18092156249,645607427]
    | 7 => ![1184147856839,99012589393,18714480889,623955207]
    | 9 => ![955009734597,98320670314,18316428039,637804475]
    | 10 => ![1413858824828,99556272475,19027253281,613073111]
    | 12 => ![978219304597,99196513529,18761571406,622316907]
    | 13 => ![1064393732597,102180958248,20414336729,568909664]
    | 15 => ![1715510371658,97163099959,17584618799,665462739]
    | 16 => ![1980525100597,138315889520,34161636306,477487995]
    | 17 => ![1308888293468,97933801533,18093869564,645547743]
    | 18 => ![1273886037575,97439130651,17789565059,656793179]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111329641, 55343019, 41806058, 96388836, 96388852, 145831568, 177983010],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3539807, 7311880, 9747562, 4116301, 4116301, 2648028, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111329641, 55343019, 41690515, 96388836, 96388852, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3539807, 7311880, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 103936881, 55394281, 55394281, 55394281, 111329641, 55343019, 41690515, 96388836, 96388852, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3797018, 7305281, 7305281, 7305281, 3539807, 7311880, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 128094875, 128094875, 121056695, 68211470, 68211470, 68211470, 128094875, 68211470, 68211470, 68211470, 135399130, 67308199, 50680108, 100678942, 100678957, 146902181, 178724990],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3044053, 3044053, 3241242, 5899864, 5899864, 5899864, 3044053, 5899864, 5899864, 5899864, 2877271, 5981905, 8006517, 3934829, 3934829, 2624502, 2131841]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 131713040, 131713040, 124476060, 70138171, 70138171, 70138171, 131713040, 70138171, 70138171, 70138171, 139017295, 69106824, 56622755, 101323838, 101323853, 147619134, 179215482],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2958270, 2958270, 3145442, 5727985, 5727985, 5727985, 2958270, 5727985, 5727985, 5727985, 2797765, 5818543, 7147138, 3907550, 3907549, 2612326, 2125913]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 129398779, 129398779, 122288956, 68905809, 68905809, 68905809, 129398779, 68905809, 68905809, 68905809, 136703034, 67956382, 50968649, 100911348, 100911363, 146936992, 178748806],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3009124, 3009124, 3206718, 5836800, 5836800, 5836800, 3009124, 5836800, 5836800, 5836800, 2848619, 5923033, 7961024, 3924998, 3924998, 2623737, 2131553]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 133531486, 133531486, 126194591, 71106508, 71106508, 71106508, 133531486, 71106508, 71106508, 71106508, 129133695, 70010791, 62290990, 101647954, 101647970, 148302981, 179683325],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2918311, 2918311, 3097293, 5650851, 5650851, 5650851, 2918311, 5650851, 5650851, 5650851, 3014949, 5738132, 6476512, 3893840, 3893839, 2600931, 2120258]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 131986824, 131986824, 124734801, 70283963, 70283963, 70283963, 129133695, 70283963, 70283963, 70283963, 129133695, 69242925, 51541357, 101372636, 101372652, 147006087, 178796076],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2952254, 2952254, 3138192, 5716372, 5716372, 5716372, 3014949, 5716372, 5716372, 5716372, 3014949, 5806181, 7870729, 3905486, 3905485, 2622542, 2130982]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 141595925, 141595925, 133815929, 75400884, 75400884, 75400884, 141595925, 75400884, 75400884, 75400884, 148900180, 74019703, 53667756, 102518351, 103085362, 147262627, 178971584],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2741102, 2741102, 2912061, 5315450, 5315450, 5315450, 2741102, 5315450, 5315450, 5315450, 2590979, 5418797, 7551161, 3857022, 3833037, 2618267, 2128860]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 125144074, 125144074, 118268026, 66640146, 66640146, 66640146, 125144074, 66640146, 66640146, 66640146, 132448329, 65841327, 69734397, 100152996, 100153012, 149200994, 180297687],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3126726, 3126726, 3319372, 6042582, 6042582, 6042582, 3126726, 6042582, 6042582, 6042582, 2942113, 6115136, 5761543, 3957077, 3957076, 2585967, 2112833]⟩,
⟨0,138315100518,0,0,0,0,0,[198614111, 198614111, 198614111, 198614111, 198614111, 198614111, 146945235, 146945235, 146945235, 146945235, 146945235, 117962183, 117962183, 117962183, 146945235, 117962183, 117962183, 117962183, 146945235, 113751783, 76273770, 113452794, 117331268, 149989939, 180837432],[1891466, 1891466, 1891466, 1891466, 1891466, 1891466, 2623556, 2623556, 2623556, 2623556, 2623556, 3327941, 3327941, 3327941, 2623556, 3327941, 3327941, 3327941, 2623556, 3455535, 5255031, 3465937, 3345617, 2572820, 2106310]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 128104836, 128104836, 121066109, 68216775, 68216775, 68216775, 115173298, 68216775, 68216775, 68216775, 135409091, 67313150, 59700787, 100680717, 100680733, 147990485, 179469536],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3043774, 3043774, 3240978, 5899383, 5899383, 5899383, 3406077, 5899383, 5899383, 5899383, 2877052, 5981455, 6768614, 3934754, 3934753, 2606138, 2122842]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 126335622, 126335622, 119394104, 67274654, 67274654, 67274654, 126335622, 67274654, 67274654, 67274654, 129133695, 66433657, 58837091, 100365376, 100365391, 146945235, 177983010],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3093342, 3093342, 3287823, 5984952, 5984952, 5984952, 3093342, 5984952, 5984952, 5984952, 3014949, 6061336, 6868253, 3948093, 3948092, 2623556, 2140808]⟩,
⟨45487,96857914461,12256954019,0,0,0,0,[100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 123830027, 123830027, 117026179, 65940406, 65940406, 65940406, 123830027, 65940406, 65940406, 65940406, 131134282, 65188101, 49736339, 99918782, 99918798, 146788320, 178647094],[3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3163541, 3163541, 3354165, 6106137, 6106137, 6106137, 3163541, 6106137, 6106137, 6106137, 2970988, 6178895, 8161509, 3966984, 3966983, 2627004, 2132782]⟩]
private theorem success : checkAll pk2_29_29_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_5_0 lg mn ≤ 92743223770230662 := by decide +kernel
theorem cert : Cert pk2_29_29_5_0 ![5000000000000,1490000000000,0,0] 92743223770230662 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_5_0 92743223770230662 ≤ 95018866842765405 := by decide +kernel
end pk2_29_29_5_0_v

namespace pk2_29_29_8_0_v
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
![0,0,0,352400204],
![0,7605456106,0,0],
![641767065332,487013159741,791771608,1704233336],
![5790673600102,0,66107928060,0],
![41616449437086,0,0,0],
![0,708344085354,55884582322,0],
![38408058643611,239547902064,19470853006,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1470188864860,113247230306,21139659420,564356637]
  | some i => match i.val with
    | 1 => ![379918035611,110417254979,10598993237,451680158]
    | 3 => ![375235368612,110550729619,10569041042,457173444]
    | 4 => ![375235368612,110550729619,10569041042,457173444]
    | 5 => ![1391689655269,111436925522,20010930014,606881292]
    | 7 => ![1581402726269,112900858553,20923696360,554638519]
    | 9 => ![1401735781420,111668598236,20155381615,601033392]
    | 10 => ![1761091541269,113556114083,21332253155,543191919]
    | 12 => ![1416971394232,112019964097,20374454240,592164077]
    | 13 => ![1551577506490,115165749346,22309937115,524703822]
    | 15 => ![2361928241269,109348377463,18250631365,640093795]
    | 16 => ![2543047872940,150944302236,44684893312,518572011]
    | 17 => ![1799878589990,111986443543,20353552085,570612331]
    | 18 => ![1753062706780,111557847773,20086325250,578099233]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 78364166, 78364166, 78364166, 55603719, 55603719, 55603719, 78364166, 55603719, 55603719, 55603719, 78364166, 51907518, 38966569, 87937444, 87937459, 145831568, 177992547],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5110337, 5110337, 5110337, 7278320, 7278320, 7278320, 5110337, 7278320, 7278320, 7278320, 5110337, 7812998, 10470719, 4529506, 4529505, 2648028, 2140693]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 87906405, 87906421, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4531074, 4531074, 2648334, 2140808]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 87906405, 87906421, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4531074, 4531074, 2648334, 2140808]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 121772928, 121772928, 121772928, 78719221, 78719221, 78719221, 121772928, 78719221, 78719221, 78719221, 115173298, 73486440, 51779470, 94159844, 95674565, 147377385, 179050094],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3221175, 3221175, 3221175, 5085760, 5085760, 5085760, 3221175, 5085760, 5085760, 5085760, 3406077, 5461275, 7833187, 4215023, 4146515, 2616355, 2127912]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 137632572, 137632572, 137632572, 81545123, 81545123, 81545123, 115173298, 81545123, 81545123, 81545123, 137632572, 76124493, 56460738, 96424155, 96620437, 147942159, 179436475],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2828193, 2828193, 2828193, 4901231, 4901231, 4901231, 3406077, 4901231, 4901231, 4901231, 2828193, 5265363, 7167995, 4114807, 4106504, 2606944, 2123242]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 122612762, 122612762, 122612762, 79166439, 79166439, 79166439, 122612762, 79166439, 79166439, 79166439, 122612762, 73903930, 52027363, 94279749, 95824256, 147407293, 179070554],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3197645, 3197645, 3197645, 5054805, 5054805, 5054805, 3197645, 5054805, 5054805, 5054805, 3197645, 5428020, 7794103, 4208963, 4140183, 2615856, 2127664]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 152654209, 152654209, 146965035, 82810004, 82810004, 82810004, 152654209, 82810004, 82810004, 82810004, 115173298, 77305293, 60894653, 97043796, 97043812, 148477090, 179802440],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2528423, 2528423, 2623226, 4825954, 4825954, 4825954, 2528423, 4825954, 4825954, 4825954, 3406077, 5183630, 6630884, 4088596, 4088596, 2598030, 2118819]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 123886441, 123886441, 123886441, 79844683, 79844683, 79844683, 123886441, 79844683, 79844683, 79844683, 123886441, 74537088, 52403313, 94461594, 96051274, 147452649, 179101584],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3161961, 3161961, 3161961, 5007858, 5007858, 5007858, 3161961, 5007858, 5007858, 5007858, 3161961, 5377585, 7734829, 4199772, 4130580, 2615101, 2127289]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 135139248, 135139248, 135139248, 85836889, 85836889, 85836889, 135139248, 85836889, 85836889, 85836889, 135139248, 80130969, 55724787, 96068179, 98056956, 147853370, 179375731],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2882982, 2882982, 2882982, 4645814, 4645814, 4645814, 2882982, 4645814, 4645814, 4645814, 2882982, 4988041, 7262735, 4129865, 4045740, 2608423, 2123976]⟩,
⟨42118,109347589900,5581468953,0,0,0,0,[106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 137593107, 137593107, 130033046, 73269379, 73269379, 73269379, 137593107, 73269379, 73269379, 73269379, 137593107, 68398871, 75720611, 93850406, 93850421, 150265774, 181026140],[3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 2829061, 2829061, 2995186, 5478565, 5478565, 5478565, 2829061, 5478565, 5478565, 5478565, 2829061, 5882843, 5293319, 4230662, 4230661, 2568224, 2104030]⟩,
⟨0,150943520244,0,0,0,0,0,[202924353, 170456466, 212593869, 170456466, 202924353, 170456466, 170456466, 212593869, 129133695, 129133695, 170456466, 155109200, 155109200, 155109200, 218024252, 155109200, 155109200, 155109200, 170456466, 144798473, 80189832, 107901827, 121243439, 150804965, 181395019],[1839373, 2231772, 1759693, 2231772, 1839373, 2231772, 2231772, 1759693, 3014949, 3014949, 2231772, 2487514, 2487514, 2487514, 1714945, 2487514, 2487514, 2487514, 2231772, 2670729, 4983967, 3659068, 3236010, 2559239, 2099571]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 149819392, 149819392, 141587557, 79779970, 79779970, 79779970, 149819392, 79779970, 79779970, 79779970, 149819392, 74476677, 61851746, 96029598, 96029614, 148592559, 179881436],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2575662, 2575662, 2741286, 5012337, 5012337, 5012337, 2575662, 5012337, 5012337, 5012337, 2575662, 5382397, 6521635, 4131497, 4131496, 2596106, 2117864]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 148265746, 146945235, 123372335, 78952642, 78952642, 78952642, 148265746, 78952642, 78952642, 78952642, 146945235, 73704345, 60696539, 95752679, 95752695, 148453189, 177983010],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2601551, 2623556, 3176365, 5069603, 5069603, 5069603, 2601551, 5069603, 5069603, 5069603, 2623556, 5443918, 6653740, 4143211, 4143210, 2598428, 2140808]⟩,
⟨52591,113246443560,13966007059,0,0,0,0,[122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 119632764, 128335308, 128335308, 82213739, 82213739, 82213739, 128335308, 82213739, 82213739, 82213739, 128335308, 76748664, 53716478, 95096767, 96844233, 147611077, 179209970],[3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3281136, 3037317, 3037317, 4861439, 4861439, 4861439, 3037317, 4861439, 4861439, 4861439, 3037317, 5222159, 7544202, 4170956, 4097038, 2612461, 2125979]⟩]
private theorem success : checkAll pk2_29_29_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_8_0 lg mn ≤ 97710624796384569 := by decide +kernel
theorem cert : Cert pk2_29_29_8_0 ![5000000000000,1490000000000,0,0] 97710624796384569 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_8_0 97710624796384569 ≤ 99986267868919312 := by decide +kernel
end pk2_29_29_8_0_v

namespace pk2_29_29_9_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![64958243600,8739969401,5415395506,0],
![0,1220634296,0,0],
![0,0,0,0],
![0,65777619319,0,1403986754],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7605456106,0,352400204],
![641767065332,487013159741,66899699667,1704233336],
![5790673600102,0,0,0],
![0,0,0,0],
![41616449437086,708344085354,75355435327,0],
![38408058643611,239547902064,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1399879542760,110584804672,19342262058,602114192]
  | some i => match i.val with
    | 1 => ![379918035611,110417254979,10598993238,451680158]
    | 3 => ![375235368612,110550729619,10569041043,457173444]
    | 4 => ![375235368612,110550729619,10569041043,457173444]
    | 5 => ![1391689655269,111436925522,20010930014,606881292]
    | 7 => ![1581402726269,112900858553,20923696360,554638519]
    | 9 => ![1401735781420,111668598236,20155381616,601033392]
    | 10 => ![1761091541269,113556114539,21332253156,543191919]
    | 12 => ![1416971394232,112019964097,20374454240,592164077]
    | 13 => ![1551577506490,115165749346,22309937116,524703822]
    | 15 => ![2217510411269,109348377463,18250631366,640093795]
    | 16 => ![2423040065269,145820087442,42379520224,585846027]
    | 17 => ![1677678988269,111986443543,20353552086,570612331]
    | 18 => ![1632714551530,111557847773,20086325251,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 78364166, 78364166, 78364166, 55603719, 55603719, 55603719, 78364166, 55603719, 55603719, 55603719, 78364166, 51907518, 38966569, 87937444, 87937459, 145831568, 177992547],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5110337, 5110337, 5110337, 7278320, 7278320, 7278320, 5110337, 7278320, 7278320, 7278320, 5110337, 7812998, 10470719, 4529506, 4529505, 2648028, 2140693]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 87906405, 87906421, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4531074, 4531074, 2648334, 2140808]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 87906405, 87906421, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 4531074, 4531074, 2648334, 2140808]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 121772928, 121772928, 121772928, 78719221, 78719221, 78719221, 121772928, 78719221, 78719221, 78719221, 121772928, 73486440, 51779470, 94159844, 95674565, 147377385, 179050094],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3221175, 3221175, 3221175, 5085760, 5085760, 5085760, 3221175, 5085760, 5085760, 5085760, 3221175, 5461275, 7833187, 4215023, 4146515, 2616355, 2127912]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 137632572, 137632572, 137632572, 81545123, 81545123, 81545123, 137632572, 81545123, 81545123, 81545123, 137632572, 76124493, 56460738, 96424155, 96620437, 147942159, 179436475],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2828193, 2828193, 2828193, 4901231, 4901231, 4901231, 2828193, 4901231, 4901231, 4901231, 2828193, 5265363, 7167995, 4114807, 4106504, 2606944, 2123242]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 122612762, 122612762, 122612762, 79166439, 79166439, 79166439, 115173298, 79166439, 79166439, 79166439, 122612762, 73903930, 52027363, 94279749, 95824256, 147407293, 179070554],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3197645, 3197645, 3197645, 5054805, 5054805, 5054805, 3406077, 5054805, 5054805, 5054805, 3197645, 5428020, 7794103, 4208963, 4140183, 2615856, 2127664]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 146945235, 152654209, 146965035, 82810004, 82810004, 82810004, 152654209, 82810004, 82810004, 82810004, 115173298, 77305293, 60894653, 97043796, 97043812, 148477090, 179802440],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2623556, 2528423, 2623226, 4825954, 4825954, 4825954, 2528423, 4825954, 4825954, 4825954, 3406077, 5183630, 6630884, 4088596, 4088596, 2598030, 2118819]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 123886441, 123886441, 123886441, 79844683, 79844683, 79844683, 123886441, 79844683, 79844683, 79844683, 123886441, 74537088, 52403313, 94461594, 96051274, 147452649, 179101584],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3161961, 3161961, 3161961, 5007858, 5007858, 5007858, 3161961, 5007858, 5007858, 5007858, 3161961, 5377585, 7734829, 4199772, 4130580, 2615101, 2127289]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 135139248, 135139248, 135139248, 85836889, 85836889, 85836889, 135139248, 85836889, 85836889, 85836889, 135139248, 80130969, 55724787, 96068179, 98056956, 147853370, 179375731],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2882982, 2882982, 2882982, 4645814, 4645814, 4645814, 2882982, 4645814, 4645814, 4645814, 2882982, 4988041, 7262735, 4129865, 4045740, 2608423, 2123976]⟩,
⟨42118,109347589900,5581468953,0,0,0,0,[106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 137593107, 137593107, 130033046, 73269379, 73269379, 73269379, 137593107, 73269379, 73269379, 73269379, 137593107, 68398871, 72157026, 93850406, 93850421, 149835844, 180732010],[3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 2829061, 2829061, 2995186, 5478565, 5478565, 5478565, 2829061, 5478565, 5478565, 5478565, 2829061, 5882843, 5567171, 4230662, 4230661, 2575388, 2107584]⟩,
⟨0,145819301542,0,0,0,0,0,[170456466, 202561443, 202561443, 202561443, 202561443, 202561443, 170456466, 202561443, 146945235, 115173298, 129133695, 147971822, 147971822, 147971822, 202924353, 147971822, 147971822, 147971822, 170456466, 138135545, 77228576, 106469479, 118854451, 150447703, 181150604],[2231772, 1843759, 1843759, 1843759, 1843759, 1843759, 2231772, 1843759, 2623556, 3406077, 3014949, 2606449, 2606449, 2606449, 1839373, 2606449, 2606449, 2606449, 2231772, 2817141, 5188941, 3708903, 3302942, 2565192, 2102525]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 145681082, 145681082, 141587557, 79779970, 79779970, 79779970, 145681082, 79779970, 79779970, 79779970, 129133695, 74476677, 58836405, 96029598, 96029614, 148228772, 179632557],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2651335, 2651335, 2741286, 5012337, 5012337, 5012337, 2651335, 5012337, 5012337, 5012337, 3014949, 5382397, 6868332, 4131497, 4131496, 2602168, 2120872]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 141922146, 141922146, 140119276, 78952642, 78952642, 78952642, 141922146, 78952642, 78952642, 78952642, 141922146, 73704345, 57726885, 95752679, 95752695, 148094914, 177983010],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2733934, 2733934, 2773550, 5069603, 5069603, 5069603, 2733934, 5069603, 5069603, 5069603, 2733934, 5443918, 7005001, 4143211, 4143210, 2604398, 2140808]⟩,
⟨45487,110584015489,9473736627,0,0,0,0,[112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 122457583, 122457583, 122457583, 76649041, 76649041, 76649041, 122457583, 76649041, 76649041, 76649041, 122457583, 71553874, 51981559, 94257593, 94981645, 147401767, 179066774],[3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3201993, 3201993, 3201993, 5229055, 5229055, 5229055, 3201993, 5229055, 5229055, 5229055, 3201993, 5615216, 7801325, 4210083, 4175826, 2615949, 2127710]⟩]
private theorem success : checkAll pk2_29_29_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_9_0 lg mn ≤ 97055137073258841 := by decide +kernel
theorem cert : Cert pk2_29_29_9_0 ![5000000000000,1490000000000,0,0] 97055137073258841 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_9_0 97055137073258841 ≤ 99330780145793584 := by decide +kernel
end pk2_29_29_9_0_v

namespace pk2_29_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![592945973884,132331151379,8488514127,0],
![305648641667,0,0,0],
![0,0,0,0],
![0,0,0,1051198860],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8763970945,365664708,258574456],
![0,0,0,0],
![21413560372,172843972364,3899730019,717807352],
![7163793724222,259193542966,75483202879,834457847],
![42016374987136,0,0,0],
![0,930183992007,64430979267,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1580129184669,115996730756,22720478555,507377246]
  | some i => match i.val with
    | 1 => ![379918035611,110416932624,10598993237,451680282]
    | 3 => ![375235368612,110550753870,10569040605,457173641]
    | 4 => ![375235368612,110550753870,10569040605,457173641]
    | 5 => ![1391689655269,111437000862,20010929887,581168866]
    | 7 => ![1581402726269,112900858553,20923696330,554638519]
    | 9 => ![1401735781419,111668634754,20155381355,577235526]
    | 10 => ![1761091541269,113556114083,21332252981,543191919]
    | 12 => ![1416971394231,112020033308,20374454139,571268931]
    | 13 => ![1551577506489,115165749346,22309936961,518557736]
    | 15 => ![2914464289269,110430879394,17807612939,656029706]
    | 16 => ![3640348869269,170456282490,45482898555,477487995]
    | 17 => ![2256361026609,111986505208,20353551995,570612331]
    | 18 => ![2202628692269,111557877114,20086324967,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 122285609, 122285609, 115566620, 65117986, 65117986, 65117986, 122285609, 65117986, 65117986, 65117986, 124411567, 61846168, 44229434, 104436941, 104436941, 151744844, 183545392],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 3206811, 3206811, 3395057, 6186097, 6186097, 6186097, 3206811, 6186097, 6186097, 6186097, 3147248, 6522208, 9202093, 3779620, 3779620, 2543577, 2073582]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 122111467, 122111467, 115402046, 65025254, 65025254, 65025254, 122111467, 65025254, 65025254, 65025254, 124237425, 61759600, 44113891, 104405902, 104405902, 151730904, 183535855],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3211690, 3211690, 3399668, 6195624, 6195624, 6195624, 3211690, 6195624, 6195624, 6195624, 3152127, 6531101, 9225959, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 122111467, 122111467, 115402046, 65025254, 65025254, 65025254, 122111467, 65025254, 65025254, 65025254, 124237425, 61759600, 44113891, 104405902, 104405902, 151730904, 183535855],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3211690, 3211690, 3399668, 6195624, 6195624, 6195624, 3211690, 6195624, 6195624, 6195624, 3152127, 6531101, 9225959, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 165694371, 165694371, 156590285, 84313213, 84313213, 84313213, 115173298, 84313213, 84313213, 84313213, 167820329, 83425090, 57042335, 110516823, 110558293, 153290661, 184602939],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2311126, 2311126, 2462834, 4736493, 4736493, 4736493, 3406077, 4736493, 4736493, 4736493, 2275700, 4789348, 7093125, 3568086, 3566644, 2517818, 2060801]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 171001152, 171001152, 161605485, 91059390, 91059390, 91059390, 171001152, 91059390, 91059390, 91059390, 173127110, 86063143, 61723603, 112729530, 113119918, 153855435, 184989320],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2225189, 2225189, 2379262, 4371721, 4371721, 4371721, 2225189, 4371721, 4371721, 4371721, 2199495, 4632349, 6535253, 3491101, 3477519, 2508407, 2056131]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 166534205, 166534205, 157383974, 84683044, 84683044, 84683044, 166534205, 84683044, 84683044, 84683044, 168660163, 83842580, 57290228, 110633995, 111081296, 153320569, 184623399],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2297131, 2297131, 2449608, 4714483, 4714483, 4714483, 2297131, 4714483, 4714483, 4714483, 2261705, 4764502, 7061213, 3564010, 3548447, 2517319, 2060554]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 173376482, 173376482, 163850302, 92324271, 92324271, 92324271, 170456466, 92324271, 92324271, 92324271, 146945235, 87243943, 66157518, 113543293, 113543293, 154390366, 185355285],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2196481, 2196481, 2341855, 4307794, 4307794, 4307794, 2231772, 4307794, 4307794, 4307794, 2623556, 4564555, 6086417, 3462788, 3462788, 2499493, 2051709]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 167807884, 167807884, 158587671, 85243925, 85243925, 85243925, 167807884, 85243925, 85243925, 85243925, 169933842, 84475738, 57666178, 110811696, 111874473, 153365925, 184654429],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2275907, 2275907, 2429550, 4681103, 4681103, 4681103, 2275907, 4681103, 4681103, 4681103, 2240481, 4726821, 7012816, 3557827, 3520851, 2516564, 2060179]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 170456466, 179060691, 169222192, 90199236, 90199236, 90199236, 179060691, 90199236, 90199236, 90199236, 181186649, 90069619, 60987652, 112381666, 114556437, 153766646, 184928576],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2231772, 2127783, 2252340, 4415194, 4415194, 4415194, 2127783, 4415194, 4415194, 4415194, 2102090, 4421745, 6620156, 3503204, 3427539, 2509886, 2056866]⟩,
⟨42118,110430074451,5346651872,0,0,0,0,[103532562, 103532562, 103532562, 103532562, 103532562, 103532562, 103532562, 103532562, 152884388, 152884388, 144484147, 81412073, 81412073, 81412073, 152884388, 81412073, 81412073, 81412073, 146945235, 77057122, 94617588, 108287141, 108287141, 157823943, 187704313],[3814121, 3814121, 3814121, 3814121, 3814121, 3814121, 3814121, 3814121, 2524588, 2524588, 2677636, 4909149, 4909149, 4909149, 2524588, 4909149, 4909149, 4909149, 2623556, 5200808, 4191888, 3645662, 3645662, 2442277, 2023319]⟩,
⟨0,170455493590,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 250671239, 250671239, 202924353, 202924353, 146945235, 146945235, 146945235, 167094071, 167094071, 167094071, 146945235, 167094071, 167094071, 167094071, 202924353, 157043496, 112529164, 136743924, 138569869, 159984893, 189182693],[1839373, 1839373, 1839373, 1839373, 1445925, 1445925, 1839373, 1839373, 2623556, 2623556, 2623556, 2287802, 2287802, 2287802, 2623556, 2287802, 2287802, 2287802, 1839373, 2455282, 3498072, 2847721, 2807597, 2406267, 2005451]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 167686360, 167686360, 158472824, 89294237, 89294237, 89294237, 167686360, 89294237, 89294237, 89294237, 169812318, 84415327, 78378547, 111798794, 111798794, 155864778, 186363980],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2277932, 2277932, 2431464, 4460933, 4460933, 4460933, 2277932, 4460933, 4460933, 4460933, 2242506, 4730416, 5109341, 3523484, 3523484, 2474923, 2039518]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 166132714, 116780888, 146945235, 88466909, 88466909, 88466909, 146945235, 88466909, 88466909, 88466909, 129133695, 83642995, 77052674, 110831269, 110831269, 151730904, 186254546],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2303822, 3361037, 2623556, 4502746, 4502746, 4502746, 2623556, 4502746, 4502746, 4502746, 3014949, 4776380, 5201116, 3557146, 3557146, 2543809, 2040840]⟩,
⟨58839,115995938667,17827357793,0,0,0,0,[132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 170456466, 91250322, 91250322, 91250322, 181447559, 91250322, 91250322, 91250322, 183573517, 91250322, 61692180, 112714677, 114981869, 153851644, 184986726],[2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2231772, 4362071, 4362071, 4362071, 2098936, 4362071, 4362071, 4362071, 2073243, 4362071, 6538878, 3491618, 3412737, 2508470, 2056163]⟩]
private theorem success : checkAll pk2_29_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_0_0 lg mn ≤ 104481877503749152 := by decide +kernel
theorem cert : Cert pk2_29_4_0_0 ![5000000000000,1490000000000,0,0] 104481877503749152 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_0_0 104481877503749152 ≤ 106820011282857163 := by decide +kernel
end pk2_29_4_0_0_v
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

namespace pk2_29_4_4_0_v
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
![163584530736,166306768807,80553827124,1536766808],
![7163793724222,257354381748,0,0],
![120446074414,0,0,0],
![41895928912723,931914982984,64430979267,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1081207631773,102855438410,20736818844,559874406]
  | some i => match i.val with
    | 1 => ![379917954010,95436492389,13952204032,451680044]
    | 3 => ![375235368612,95436492389,13952204032,457173446]
    | 4 => ![375235368612,95436492389,13952204032,457173446]
    | 5 => ![943316149491,97930827258,18092156249,645607427]
    | 7 => ![1184147856839,99012589393,18714480889,623955207]
    | 9 => ![955009734598,98320670314,18316428039,637804475]
    | 10 => ![1413858824828,99556272475,19027253284,613073111]
    | 12 => ![978219304598,99196513529,18761571434,622316907]
    | 13 => ![1064393732598,102180959517,20414337074,568909187]
    | 15 => ![2253232883598,97163099959,17584618526,665462284]
    | 16 => ![2712139889798,154265053300,39316763308,585846027]
    | 17 => ![1763884120431,97933801533,18093869522,645547743]
    | 18 => ![1721988139001,97439130651,17789565059,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44229434, 104405902, 104405902, 151744844, 183535855],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9202093, 3780700, 3780700, 2543577, 2073698]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44113891, 104405902, 104405902, 151730904, 183535855],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9225959, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 115173298, 58375513, 44113891, 104405902, 104405902, 151730904, 183535855],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3406077, 6921502, 9225959, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 136352383, 136352383, 128860493, 72608642, 72608642, 72608642, 136352383, 72608642, 72608642, 72608642, 141499407, 70340693, 53103484, 108655036, 108696008, 152815457, 184277835],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 2856324, 2856324, 3022603, 5531197, 5531197, 5531197, 2856324, 5531197, 5531197, 5531197, 2743223, 5711853, 7631757, 3632862, 3631437, 2525736, 2064730]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 139970548, 139970548, 132279858, 74535343, 74535343, 74535343, 129133695, 74535343, 74535343, 74535343, 145117572, 72139318, 59046131, 109340904, 109340904, 153532410, 184768327],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2776819, 2776819, 2945815, 5377724, 5377724, 5377724, 3014949, 5377724, 5377724, 5377724, 2663717, 5568582, 6844137, 3608999, 3608999, 2513789, 2058802]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 137656287, 137656287, 130092754, 73302981, 73302981, 73302981, 115173298, 73302981, 73302981, 73302981, 142803311, 70988876, 53392025, 108791421, 108928414, 152850268, 184301651],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 2827672, 2827672, 2993874, 5475889, 5475889, 5475889, 3406077, 5475889, 5475889, 5475889, 2714571, 5660221, 7590544, 3628117, 3623351, 2525156, 2064442]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 141788994, 141788994, 133998390, 75503680, 75503680, 75503680, 141788994, 75503680, 75503680, 75503680, 146936018, 73043285, 64714366, 109665020, 109665020, 154216257, 185236170],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2736860, 2736860, 2908051, 5308335, 5308335, 5308335, 2736860, 5308335, 5308335, 5308335, 2623759, 5496575, 6227561, 3597723, 3597723, 2502394, 2053148]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 140244332, 140244332, 132538599, 74487935, 74487935, 74487935, 129133695, 74487935, 74487935, 74487935, 145391356, 72275419, 53964733, 109062125, 109389702, 152919363, 184348921],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2770802, 2770802, 2940129, 5381500, 5381500, 5381500, 3014949, 5381500, 5381500, 5381500, 2657701, 5557740, 7508743, 3618699, 3607302, 2524005, 2063871]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 149853433, 149853433, 141619728, 77660311, 77660311, 77660311, 146945235, 77660311, 77660311, 77660311, 146945235, 77052197, 56091132, 110067215, 111102413, 153175903, 184524429],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2575095, 2575095, 2740579, 5159057, 5159057, 5159057, 2623556, 5159057, 5159057, 5159057, 2623556, 5201149, 7215574, 3583729, 3547712, 2519730, 2061750]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 133401582, 133401582, 126071825, 71037318, 71037318, 71037318, 133401582, 71037318, 71037318, 71037318, 138548606, 68873821, 85426354, 108170062, 108170062, 156715063, 186945690],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 2921166, 2921166, 3100733, 5656363, 5656363, 5656363, 2921166, 5656363, 5656363, 5656363, 2808064, 5839705, 4670246, 3649736, 3649736, 2460755, 2032487]⟩,
⟨0,154264271997,0,0,0,0,0,[228585779, 228585779, 228585779, 228585779, 228585779, 228585779, 202924353, 228585779, 146945235, 115173298, 170456466, 138319500, 138319500, 138319500, 129133695, 138319500, 138319500, 138319500, 170456466, 131683488, 96750121, 129285604, 130690419, 158081224, 187880327],[1627915, 1627915, 1627915, 1627915, 1627915, 1627915, 1839373, 1627915, 2623556, 3406077, 2231772, 2813099, 2813099, 2813099, 3014949, 2813099, 2813099, 2813099, 2231772, 2958919, 4101019, 3011611, 2980741, 2437989, 2021191]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 136362344, 136362344, 128869907, 72613947, 72613947, 72613947, 115173298, 72613947, 72613947, 72613947, 129133695, 70345644, 73351423, 108697783, 108697783, 155258278, 185949053],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 2856106, 2856106, 3022339, 5530775, 5530775, 5530775, 3406077, 5530775, 5530775, 5530775, 3014949, 5711459, 5472030, 3631375, 3631375, 2485030, 2044532]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 134593130, 115173298, 127197903, 71671826, 71671826, 71671826, 134593130, 71671826, 71671826, 71671826, 139740154, 69466151, 72317618, 108382442, 108382442, 155133554, 185863725],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 2894982, 3406077, 3069184, 5605820, 5605820, 5605820, 2894982, 5605820, 5605820, 5605820, 2781881, 5785906, 5554379, 3642346, 3642346, 2487108, 2045564]⟩,
⟨58839,102854653324,20483649965,0,0,0,0,[120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 129133695, 129133695, 143391605, 78279294, 78279294, 78279294, 151728327, 78279294, 78279294, 78279294, 156875351, 77984225, 56506027, 110263325, 111436591, 153225958, 184558673],[3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 3014949, 3014949, 2701644, 5116211, 5116211, 5116211, 2543852, 5116211, 5116211, 5116211, 2458084, 5136636, 7162164, 3576906, 3536086, 2518896, 2061336]⟩]
private theorem success : checkAll pk2_29_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_4_0 lg mn ≤ 98179868640689285 := by decide +kernel
theorem cert : Cert pk2_29_4_4_0 ![5000000000000,1490000000000,0,0] 98179868640689285 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_4_0 98179868640689285 ≤ 100518002419797296 := by decide +kernel
end pk2_29_4_4_0_v

namespace pk2_29_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![592945973884,132331151379,8488514127,0],
![305648641667,0,0,0],
![0,0,0,0],
![0,0,0,1051198860],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8763970945,365664708,258574456],
![0,0,0,0],
![21413560372,172843972364,0,717807352],
![7163793724222,259114137806,79382932897,832988539],
![42016374987136,0,0,0],
![0,930263397168,64430979267,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1470188864859,113247230306,21139659319,551899064]
  | some i => match i.val with
    | 1 => ![379918035611,110416932623,10598993238,451680282]
    | 3 => ![375235368612,110550753870,10569040605,457173641]
    | 4 => ![375235368612,110550753870,10569040605,457173641]
    | 5 => ![1391689655269,111436943986,20010929887,587264384]
    | 7 => ![1581402726269,112900858553,20923696330,554638519]
    | 9 => ![1401735781419,111668660190,20155381355,578704834]
    | 10 => ![1761091541269,113556114083,21332252981,543191919]
    | 12 => ![1416971394231,112019976432,20374454139,572738239]
    | 13 => ![1551577506489,115165749346,22309936961,520027044]
    | 15 => ![2374985404269,110529719930,17807612939,656030284]
    | 16 => ![3054937078131,156770996680,38521921511,477487995]
    | 17 => ![1799878589989,111986448332,20353551995,570612331]
    | 18 => ![1753062709269,111557905976,20086324967,578099779]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 122285609, 122285609, 115566620, 65117986, 65117986, 65117986, 122285609, 65117986, 65117986, 65117986, 124411567, 61846168, 44229434, 104436941, 104436941, 151744844, 183545392],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 3206811, 3206811, 3395057, 6186097, 6186097, 6186097, 3206811, 6186097, 6186097, 6186097, 3147248, 6522208, 9202093, 3779620, 3779620, 2543577, 2073582]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 122111467, 122111467, 115402046, 65025254, 65025254, 65025254, 122111467, 65025254, 65025254, 65025254, 124237425, 61759600, 44113891, 104405902, 104405902, 151730904, 183535855],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3211690, 3211690, 3399668, 6195624, 6195624, 6195624, 3211690, 6195624, 6195624, 6195624, 3152127, 6531101, 9225959, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 122111467, 122111467, 115402046, 65025254, 65025254, 65025254, 122111467, 65025254, 65025254, 65025254, 124237425, 61759600, 44113891, 104405902, 104405902, 151730904, 183535855],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3211690, 3211690, 3399668, 6195624, 6195624, 6195624, 3211690, 6195624, 6195624, 6195624, 3152127, 6531101, 9225959, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 165694371, 165694371, 156590285, 84313213, 84313213, 84313213, 115173298, 84313213, 84313213, 84313213, 167820329, 83425090, 57042335, 110379039, 110379039, 153290661, 184602939],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2311126, 2311126, 2462834, 4736493, 4736493, 4736493, 3406077, 4736493, 4736493, 4736493, 2275700, 4789348, 7093125, 3572880, 3572880, 2517818, 2060801]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 171001152, 171001152, 161605485, 91059390, 91059390, 91059390, 171001152, 91059390, 91059390, 91059390, 173127110, 86063143, 61723603, 112729530, 113119918, 153855435, 184989320],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2225189, 2225189, 2379262, 4371721, 4371721, 4371721, 2225189, 4371721, 4371721, 4371721, 2199495, 4632349, 6535253, 3491101, 3477519, 2508407, 2056131]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 166534205, 166534205, 157383974, 84683044, 84683044, 84683044, 166534205, 84683044, 84683044, 84683044, 168660163, 83842580, 57290228, 110633995, 110902041, 153320569, 184623399],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2297131, 2297131, 2449608, 4714483, 4714483, 4714483, 2297131, 4714483, 4714483, 4714483, 2261705, 4764502, 7061213, 3564010, 3554684, 2517319, 2060554]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 173376482, 173376482, 163850302, 92324271, 92324271, 92324271, 170456466, 92324271, 92324271, 92324271, 146945235, 87243943, 66157518, 113543293, 113543293, 154390366, 185355285],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2196481, 2196481, 2341855, 4307794, 4307794, 4307794, 2231772, 4307794, 4307794, 4307794, 2623556, 4564555, 6086417, 3462788, 3462788, 2499493, 2051709]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 167807884, 167807884, 158587671, 85243925, 85243925, 85243925, 167807884, 85243925, 85243925, 85243925, 169933842, 84475738, 57666178, 110811696, 111695219, 153365925, 184654429],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2275907, 2275907, 2429550, 4681103, 4681103, 4681103, 2275907, 4681103, 4681103, 4681103, 2240481, 4726821, 7012816, 3557827, 3527087, 2516564, 2060179]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 170456466, 179060691, 169222192, 90199236, 90199236, 90199236, 179060691, 90199236, 90199236, 90199236, 181186649, 90069619, 60987652, 112381666, 114556437, 153766646, 184928576],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2231772, 2127783, 2252340, 4415194, 4415194, 4415194, 2127783, 4415194, 4415194, 4415194, 2102090, 4421745, 6620156, 3503204, 3427539, 2509886, 2056866]⟩,
⟨42118,110528865317,5325221744,0,0,0,0,[103532562, 103532562, 103532562, 103532562, 103532562, 103532562, 103532562, 103532562, 152884388, 152884388, 144484147, 81412073, 81412073, 81412073, 152884388, 81412073, 81412073, 81412073, 146945235, 77057122, 81305663, 108330903, 108330903, 156217921, 186605578],[3814121, 3814121, 3814121, 3814121, 3814121, 3814121, 3814121, 3814121, 2524588, 2524588, 2677636, 4909149, 4909149, 4909149, 2524588, 4909149, 4909149, 4909149, 2623556, 5200808, 4915482, 3644140, 3644140, 2469039, 2036598]⟩,
⟨0,156770214316,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 223964589, 223964589, 202924353, 202924353, 146945235, 146945235, 146945235, 145543059, 145543059, 145543059, 146945235, 145543059, 145543059, 145543059, 202924353, 136925066, 98083828, 129916010, 131356421, 158242129, 187990408],[1839373, 1839373, 1839373, 1839373, 1665995, 1665995, 1839373, 1839373, 2623556, 2623556, 2623556, 2654368, 2654368, 2654368, 2623556, 2654368, 2654368, 2654368, 1839373, 2843740, 4044603, 2997758, 2966106, 2435308, 2019861]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 167686360, 167686360, 158472824, 89294237, 89294237, 89294237, 167686360, 89294237, 89294237, 89294237, 169812318, 84415327, 67114611, 111619540, 111619540, 154505835, 185434281],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2277932, 2277932, 2431464, 4460933, 4460933, 4460933, 2277932, 4460933, 4460933, 4460933, 2242506, 4730416, 5999488, 3529720, 3529720, 2497569, 2050754]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 166132714, 116780888, 146945235, 88466909, 88466909, 88466909, 146945235, 88466909, 88466909, 88466909, 129133695, 83642995, 65959404, 110652015, 110652015, 151730904, 185338933],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2303822, 3361037, 2623556, 4502746, 4502746, 4502746, 2623556, 4502746, 4502746, 4502746, 3014949, 4776380, 6104411, 3563383, 3563383, 2543809, 2051906]⟩,
⟨52591,113246443560,13966007059,0,0,0,0,[122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 129133695, 122217975, 162792095, 87203038, 87203038, 87203038, 172256751, 87203038, 87203038, 87203038, 174382709, 86687314, 58979343, 111432393, 113343714, 153524353, 184762815],[3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3014949, 3208706, 2359489, 4566623, 4566623, 4566623, 2210014, 4566623, 4566623, 4566623, 2184320, 4595203, 6851842, 3536232, 3469732, 2513924, 2058869]⟩]
private theorem success : checkAll pk2_29_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_0_0 lg mn ≤ 102292825475394180 := by decide +kernel
theorem cert : Cert pk2_29_5_0_0 ![5000000000000,1490000000000,0,0] 102292825475394180 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_0_0 102292825475394180 ≤ 104568468547928923 := by decide +kernel
end pk2_29_5_0_0_v

namespace pk2_29_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![427949098442,12472940617,5360462846,0],
![617222059415,144250235132,0,0],
![0,0,0,0],
![0,0,0,1153888472],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,885288204,0],
![0,6023769043,0,1721512715],
![163584530736,166306768807,0,0],
![7163793724222,257354381748,80553827124,0],
![42016374987137,0,0,0],
![0,931914982984,64430979267,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![998784579218,99780076594,19155999670,608593887]
  | some i => match i.val with
    | 1 => ![379917954010,95436492389,13952204032,451680044]
    | 3 => ![375235368612,95436492389,13952204032,457173446]
    | 4 => ![375235368612,95436492389,13952204032,457173446]
    | 5 => ![943316149491,97930827258,18092156249,645607427]
    | 7 => ![1184147856839,99012589393,18714480889,623955207]
    | 9 => ![955009734598,98320670314,18316428039,637804475]
    | 10 => ![1413858824828,99556272475,19027253284,613073111]
    | 12 => ![978219304598,99196513529,18761571434,622316907]
    | 13 => ![1064393732598,102180959517,20414337074,582901689]
    | 15 => ![1763827160598,97442415053,17792003900,656689731]
    | 16 => ![2187697640598,135157363728,33080756584,548721521]
    | 17 => ![1354943569928,97933801533,18093869522,645547743]
    | 18 => ![1319243726948,97439130651,17789565059,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44229434, 104405902, 104405902, 151744844, 183535855],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9202093, 3780700, 3780700, 2543577, 2073698]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 115173298, 58375513, 44113891, 104405902, 104405902, 151730904, 183535855],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3406077, 6921502, 9225959, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44113891, 104405902, 104405902, 151730904, 183535855],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9225959, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 136352383, 136352383, 128860493, 72608642, 72608642, 72608642, 136352383, 72608642, 72608642, 72608642, 141499407, 70340693, 53103484, 108655036, 108696008, 152815457, 184277835],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 2856324, 2856324, 3022603, 5531197, 5531197, 5531197, 2856324, 5531197, 5531197, 5531197, 2743223, 5711853, 7631757, 3632862, 3631437, 2525736, 2064730]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 139970548, 139970548, 132279858, 74535343, 74535343, 74535343, 139970548, 74535343, 74535343, 74535343, 145117572, 72139318, 59046131, 109340904, 109340904, 153532410, 184768327],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2776819, 2776819, 2945815, 5377724, 5377724, 5377724, 2776819, 5377724, 5377724, 5377724, 2663717, 5568582, 6844137, 3608999, 3608999, 2513789, 2058802]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 137656287, 137656287, 130092754, 73302981, 73302981, 73302981, 137656287, 73302981, 73302981, 73302981, 142803311, 70988876, 53392025, 108791421, 108928414, 152850268, 184301651],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 2827672, 2827672, 2993874, 5475889, 5475889, 5475889, 2827672, 5475889, 5475889, 5475889, 2714571, 5660221, 7590544, 3628117, 3623351, 2525156, 2064442]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 141788994, 141788994, 133998390, 75503680, 75503680, 75503680, 115173298, 75503680, 75503680, 75503680, 146936018, 73043285, 64714366, 109665020, 109665020, 154216257, 185236170],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2736860, 2736860, 2908051, 5308335, 5308335, 5308335, 3406077, 5308335, 5308335, 5308335, 2623759, 5496575, 6227561, 3597723, 3597723, 2502394, 2053148]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 140244332, 140244332, 132538599, 74487935, 74487935, 74487935, 140244332, 74487935, 74487935, 74487935, 145391356, 72275419, 53964733, 109062125, 109389702, 152919363, 184348921],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2770802, 2770802, 2940129, 5381500, 5381500, 5381500, 2770802, 5381500, 5381500, 5381500, 2657701, 5557740, 7508743, 3618699, 3607302, 2524005, 2063871]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 149853433, 149853433, 141619728, 77660311, 77660311, 77660311, 115173298, 77660311, 77660311, 77660311, 115173298, 77052197, 56091132, 110067215, 111102413, 153175903, 184524429],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2575095, 2575095, 2740579, 5159057, 5159057, 5159057, 3406077, 5159057, 5159057, 5159057, 3406077, 5201149, 7215574, 3583729, 3547712, 2519730, 2061750]⟩,
⟨42118,97441626569,8164160359,0,0,0,0,[103441830, 103441830, 103441830, 103441830, 103441830, 103441830, 103441830, 103441830, 134607311, 134607311, 127211305, 71679378, 71679378, 71679378, 134607311, 71679378, 71679378, 71679378, 139754336, 69473200, 73350015, 108384969, 108384969, 155258108, 185948937],[3817959, 3817959, 3817959, 3817959, 3817959, 3817959, 3817959, 3817959, 2894671, 2894671, 3068808, 5605219, 5605219, 5605219, 2894671, 5605219, 5605219, 5605219, 2781570, 5785266, 5472142, 3642259, 3642259, 2485033, 2044534]⟩,
⟨0,135156576215,0,0,0,0,0,[192329927, 192329927, 192329927, 192329927, 192329927, 192329927, 146945235, 192329927, 146945235, 146945235, 129133695, 119012978, 119012978, 119012978, 129133695, 119012978, 119012978, 119012978, 115173298, 113660347, 83809235, 123168802, 124228236, 156519965, 186812217],[1967415, 1967415, 1967415, 1967415, 1967415, 1967415, 2623556, 1967415, 2623556, 2623556, 3014949, 3298501, 3298501, 3298501, 3014949, 3298501, 3298501, 3298501, 3406077, 3458716, 4766486, 3182067, 3152385, 2464006, 2034100]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 136362344, 136362344, 128869907, 72613947, 72613947, 72613947, 129133695, 72613947, 72613947, 72613947, 115173298, 70345644, 63260602, 108697783, 108697783, 154040867, 185116180],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 2856106, 2856106, 3022339, 5530775, 5530775, 5530775, 3014949, 5530775, 5530775, 5530775, 3406077, 5711459, 6376904, 3631375, 3631375, 2505317, 2054598]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 134593130, 129133695, 127197903, 71671826, 71671826, 71671826, 134593130, 71671826, 71671826, 71671826, 139740154, 69466151, 62379688, 108382442, 108382442, 153934589, 185043471],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 2894982, 3014949, 3069184, 5605820, 5605820, 5605820, 2894982, 5605820, 5605820, 5605820, 2781881, 5785906, 6467400, 3642346, 3642346, 2507088, 2055477]⟩,
⟨52591,99779287367,16691622650,0,0,0,0,[111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 129133695, 129133695, 134705787, 75245014, 75245014, 75245014, 142537519, 75245014, 75245014, 75245014, 147684543, 73415385, 54472193, 109301987, 109798436, 152980586, 184390805],[3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3014949, 3014949, 2892507, 5326240, 5326240, 5326240, 2720412, 5326240, 5326240, 5326240, 2611236, 5466935, 7436262, 3610353, 3593081, 2522985, 2063365]⟩]
private theorem success : checkAll pk2_29_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_4_0 lg mn ≤ 96054744097603257 := by decide +kernel
theorem cert : Cert pk2_29_5_4_0 ![5000000000000,1490000000000,0,0] 96054744097603257 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_4_0 96054744097603257 ≤ 98330387170138000 := by decide +kernel
end pk2_29_5_4_0_v

namespace pk2_29_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7753555698,3841482014,414417335],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![304154465580,91721613264,7340729899,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1134854348],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8625497443,0,300729966],
![233569003416,461836005842,5335869470,850350607],
![6641314011986,0,67553202393,786227948],
![839575836990,0,0,0],
![41797488598159,929914319250,71296794757,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2060310425419,126403600726,24412618231,470193571]
  | some i => match i.val with
    | 1 => ![379918035610,113882570788,9823266257,451680862]
    | 3 => ![375235368612,113920904753,9814682870,457173505]
    | 4 => ![375235368612,113920904753,9814682870,457173505]
    | 5 => ![1826965633568,121996596998,21647719527,554894382]
    | 7 => ![1962443050779,123679672425,22808244355,505448239]
    | 9 => ![1833410278389,122087294478,21724081381,552370907]
    | 10 => ![2088561803919,124512055795,23298508709,494675191]
    | 12 => ![1835623589379,122118443129,21750306797,551504337]
    | 13 => ![2019322792240,125579039640,23926958746,480865483]
    | 15 => ![3491641414329,119584663699,19438252561,618660617]
    | 16 => ![4100729665419,284740682719,56176147066,383865567]
    | 17 => ![2723486940419,122784770365,22281150377,517030719]
    | 18 => ![2658945121704,122469146819,22045552286,523207642]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 100624369, 100624369, 100624369, 65032369, 65032369, 65032369, 100624369, 65032369, 65032369, 65032369, 100624369, 60709408, 41806058, 97221142, 97299962, 151744844, 183545392],[5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 3937138, 3937138, 3937138, 6194893, 6194893, 6194893, 3937138, 6194893, 6194893, 6194893, 3937138, 6652255, 9747562, 4081095, 4077760, 2543577, 2073582]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 97166528, 97291067, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4083405, 4078137, 2543809, 2073698]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 97166528, 97291067, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4083405, 4078137, 2543809, 2073698]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 146811798, 146811798, 146811798, 89747451, 89747451, 89747451, 146811798, 89747451, 89747451, 89747451, 146811798, 83781580, 58349925, 105040974, 105572471, 153740785, 184910884],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2626488, 2626488, 2626488, 4438027, 4438027, 4438027, 2626488, 4438027, 4438027, 4438027, 2626488, 4768132, 6924796, 3758604, 3740112, 2510317, 2057079]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 156144761, 156144761, 156144761, 93340407, 93340407, 93340407, 156144761, 93340407, 93340407, 93340407, 156144761, 87135698, 61692897, 106621105, 106775087, 154144100, 185186805],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2470258, 2470258, 2470258, 4256438, 4256438, 4256438, 2470258, 4256438, 4256438, 4256438, 2470258, 4570026, 6538796, 3703627, 3698270, 2503596, 2053745]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 147255762, 147255762, 147255762, 89983865, 89983865, 89983865, 147255762, 89983865, 89983865, 89983865, 147255762, 84002279, 58508948, 105116140, 105651602, 153759971, 184924009],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2618382, 2618382, 2618382, 4426079, 4426079, 4426079, 2618382, 4426079, 4426079, 4426079, 2618382, 4754998, 6906109, 3755989, 3737359, 2509997, 2056921]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 164833023, 164833023, 164833023, 94858253, 94858253, 94858253, 164833023, 94858253, 94858253, 94858253, 164833023, 88552647, 64804944, 107283133, 107283133, 154519554, 185443666],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2325479, 2325479, 2325479, 4181045, 4181045, 4181045, 2325479, 4181045, 4181045, 4181045, 2325479, 4498413, 6218256, 3680594, 3680594, 2497340, 2050640]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 147408235, 147408235, 147408235, 90065058, 90065058, 90065058, 147408235, 90065058, 90065058, 90065058, 147408235, 84078075, 58563562, 105141954, 105678779, 153766560, 184928517],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2615841, 2615841, 2615841, 4421975, 4421975, 4421975, 2615841, 4421975, 4421975, 4421975, 2615841, 4750487, 6899808, 3755091, 3736413, 2509888, 2056866]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 160063188, 160063188, 160063188, 96803919, 96803919, 96803919, 160063188, 96803919, 96803919, 96803919, 160063188, 90368976, 63096437, 107284520, 107934377, 154313430, 185302650],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2404962, 2404962, 2404962, 4098743, 4098743, 4098743, 2404962, 4098743, 4098743, 4098743, 2404962, 4406615, 6393769, 3680546, 3657936, 2500775, 2052345]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 155691672, 155691672, 147137185, 82906996, 82906996, 82906996, 155691672, 82906996, 82906996, 82906996, 155691672, 77395837, 99426659, 103282868, 103282868, 158696505, 188301262],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2477808, 2477808, 2620357, 4820181, 4820181, 4820181, 2477808, 4820181, 4820181, 4820181, 2477808, 5177363, 3987801, 3824683, 3824683, 2427736, 2016104]⟩,
⟨0,284739902376,0,0,0,0,0,[202924353, 170456466, 250671239, 202924353, 202924353, 202924353, 202924353, 250671239, 202924353, 202924353, 202924353, 196646607, 196646607, 196646607, 202924353, 196646607, 196646607, 170456466, 170456466, 183574722, 114456225, 131560882, 141353225, 160509753, 189541768],[1839373, 2231772, 1445925, 1839373, 1839373, 1839373, 1839373, 1445925, 1839373, 1839373, 1839373, 1915244, 1915244, 1915244, 1839373, 1915244, 1915244, 2231772, 2231772, 2073228, 3431025, 2961613, 2746435, 2397521, 2001112]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 172220148, 172220148, 162757503, 91708537, 91708537, 91708537, 172220148, 91708537, 91708537, 91708537, 172220148, 85612305, 80472048, 106228876, 106228876, 156409718, 186736793],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2210457, 2210457, 2360065, 4338913, 4338913, 4338913, 2210457, 4338913, 4338913, 4338913, 2210457, 4659180, 4965093, 3717274, 3717274, 2465843, 2035012]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 170850390, 170850390, 161463006, 90979130, 90979130, 90979130, 146945235, 90979130, 90979130, 90979130, 129133695, 84931385, 78879449, 105984733, 105984733, 156217578, 183535855],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2227011, 2227011, 2381636, 4375778, 4375778, 4375778, 2623556, 4375778, 4375778, 4375778, 3014949, 4699704, 5074670, 3725768, 3725768, 2469045, 2073698]⟩,
⟨58839,126402814896,15723780925,0,0,0,0,[141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 162886790, 162886790, 162886790, 98307509, 98307509, 98307509, 162886790, 98307509, 98307509, 98307509, 162886790, 91772616, 64107823, 107762574, 108437651, 154435449, 185386128],[2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2357911, 2357911, 2357911, 4035141, 4035141, 4035141, 2357911, 4035141, 4035141, 4035141, 2357911, 4335674, 6289870, 3663913, 3640426, 2498741, 2051336]⟩]
private theorem success : checkAll pk2_29_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_0_0 lg mn ≤ 109089354238250117 := by decide +kernel
theorem cert : Cert pk2_29_8_0_0 ![5000000000000,1490000000000,0,0] 109089354238250117 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_0_0 109089354238250117 ≤ 111427488017358128 := by decide +kernel
end pk2_29_8_0_0_v

namespace pk2_29_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7791901190,3824732768,415576691],fun i => ([![0,0,0,0],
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
![422650337782,282979146860,5459075023,1904928211],
![6029120474122,218728094318,60225499952,0],
![43345917861666,0,0,0],
![0,924951791421,79503090372,0],
![39141097520010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2060310425420,126403600726,24412618246,470193571]
  | some i => match i.val with
    | 1 => ![379917954011,113882692188,9823265889,451680260]
    | 3 => ![375235368612,113882692188,9823265889,457173444]
    | 4 => ![375235368612,113882692188,9823265889,457173444]
    | 5 => ![1826965633568,121996596998,21647719565,534353699]
    | 7 => ![1962443050780,123679672425,22808244539,505448239]
    | 9 => ![1833410278390,122087294478,21724081514,532214191]
    | 10 => ![2088561803920,124512055795,23298508929,494675191]
    | 12 => ![1835623589380,122118443129,21750306835,531479407]
    | 13 => ![2019322792240,125579039640,23926958676,480865483]
    | 15 => ![3491641414330,119584600529,19438252547,598773719]
    | 16 => ![3789495834520,297892441457,59923295903,383865567]
    | 17 => ![2723486940420,122784771582,22281150415,517030719]
    | 18 => ![2658945121704,122469146819,22045551979,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79671320, 79671320, 79671320, 61759600, 61759600, 61759600, 79671320, 61759600, 61759600, 61759600, 79671320, 57654193, 38966569, 88738711, 88738711, 151690028, 183483935],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5019858, 5019858, 5019858, 6531101, 6531101, 6531101, 5019858, 6531101, 6531101, 6531101, 5019858, 7014359, 10470719, 4489009, 4489009, 2544490, 2074325]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 88684097, 88738711, 151676088, 183483935],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4491769, 4489009, 2544723, 2074325]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 88684097, 88738711, 151676088, 183483935],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4491769, 4489009, 2544723, 2074325]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 86526538, 86526538, 86526538, 115173298, 86526538, 86526538, 86526538, 115173298, 80774774, 55510436, 96558543, 97028577, 153685969, 184858964],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 4604771, 4604771, 4604771, 3406077, 4604771, 4604771, 4604771, 3406077, 4947077, 7290328, 4109123, 4089240, 2511230, 2057707]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 135191712, 135191712, 135191712, 90119494, 90119494, 90119494, 135191712, 90119494, 90119494, 90119494, 135191712, 84128892, 58853408, 98138674, 98231194, 154089284, 185134885],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2881829, 2881829, 2881829, 4419224, 4419224, 4419224, 2881829, 4419224, 4419224, 4419224, 2881829, 4747462, 6866371, 4042283, 4038369, 2504510, 2054372]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 86762952, 86762952, 86762952, 126302713, 86762952, 86762952, 86762952, 126302713, 80995473, 55669459, 96633709, 97107709, 153705155, 184872089],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 4590701, 4590701, 4590701, 3094264, 4590701, 4590701, 4590701, 3094264, 4933942, 7269857, 4105943, 4085893, 2510911, 2057548]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 143879974, 143879974, 143879974, 91637340, 91637340, 91637340, 143879974, 91637340, 91637340, 91637340, 143879974, 85545841, 61965455, 98739240, 98739240, 154464738, 185391746],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2690912, 2690912, 2690912, 4342511, 4342511, 4342511, 2690912, 4342511, 4342511, 4342511, 2690912, 4663135, 6509953, 4016879, 4016879, 2498253, 2051268]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 86844145, 86844145, 86844145, 115173298, 86844145, 86844145, 86844145, 126455186, 81071269, 55724073, 96659523, 97134885, 153711744, 184876597],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 4585869, 4585869, 4585869, 3406077, 4585869, 4585869, 4585869, 3089992, 4929431, 7262827, 4104851, 4084743, 2510801, 2057494]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 93583006, 93583006, 93583006, 139110139, 93583006, 93583006, 93583006, 139110139, 87362170, 60256948, 98802089, 99390483, 154258614, 185250730],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 4244177, 4244177, 4244177, 2795725, 4244177, 4244177, 4244177, 2795725, 4558580, 6704453, 4014220, 3989331, 2501688, 2052972]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 149643065, 149643065, 141420918, 79686083, 79686083, 79686083, 149643065, 79686083, 79686083, 79686083, 146945235, 74389031, 96587170, 94738974, 94738974, 158641689, 188249342],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2578600, 2578600, 2744948, 5018836, 5018836, 5018836, 2578600, 5018836, 5018836, 5018836, 2623556, 5389378, 4107912, 4186091, 4186091, 2428650, 2016732]⟩,
⟨0,297891661114,0,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 250671239, 202924353, 250671239, 170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 205026774, 202924353, 205026774, 205026774, 205026774, 170456466, 191397827, 103936881, 119448395, 136692387, 159528398, 188855970],[1839373, 1839373, 1839373, 2231772, 1445925, 1839373, 1445925, 2231772, 1839373, 1839373, 2231772, 2231772, 1839373, 1822048, 1839373, 1822048, 1822048, 1822048, 2231772, 1978680, 3797018, 3286301, 2848853, 2413874, 2009400]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 166171541, 166171541, 157041236, 88487624, 88487624, 88487624, 166171541, 88487624, 88487624, 88487624, 146945235, 82605499, 77632559, 97684982, 97684982, 156354902, 186684873],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2303175, 2303175, 2455319, 4501699, 4501699, 4501699, 2303175, 4501699, 4501699, 4501699, 2623556, 4838124, 5160977, 4061474, 4061474, 2466756, 2035639]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 164801783, 164801783, 155746740, 87758217, 87758217, 87758217, 146945235, 87758217, 87758217, 87758217, 129133695, 81924578, 76039960, 97440839, 97440839, 156162762, 186553423],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2326000, 2326000, 2476890, 4538564, 4538564, 4538564, 2623556, 4538564, 4538564, 4538564, 3014949, 4878648, 5271215, 4071801, 4071801, 2469958, 2037228]⟩,
⟨58839,126402814896,15723780925,0,0,0,0,[141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 95086596, 95086596, 95086596, 129133695, 95086596, 95086596, 95086596, 115173298, 88765810, 61268334, 99280143, 99893757, 154380633, 185334208],[2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 4171386, 4171386, 4171386, 3014949, 4171386, 4171386, 4171386, 3406077, 4487640, 6587775, 3993999, 3968043, 2499655, 2051963]⟩]
private theorem success : checkAll pk2_29_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_8_0 lg mn ≤ 107606626513960291 := by decide +kernel
theorem cert : Cert pk2_29_8_8_0 ![5000000000000,1490000000000,0,0] 107606626513960291 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_8_0 107606626513960291 ≤ 109944760293068302 := by decide +kernel
end pk2_29_8_8_0_v

namespace pk2_29_9_0_0_v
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
![233569003416,461836005842,654118552,850350607],
![6641314011986,0,72234953311,786227948],
![42637064435148,0,0,0],
![0,929914319250,52539561467,0],
![39148176997450,0,18757233290,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1926896444874,123719668398,22831799546,515761702]
  | some i => match i.val with
    | 1 => ![379918035611,113882570788,9823266257,451680862]
    | 3 => ![375235368612,113920904753,9814682870,457173505]
    | 4 => ![375235368612,113920904753,9814682870,457173505]
    | 5 => ![1826965633568,121996596998,21647719527,554894382]
    | 7 => ![1962443050780,123679672425,22808244355,505448239]
    | 9 => ![1833410278390,122087294478,21724081381,552370907]
    | 10 => ![2088561803920,124512055795,23298508709,494675191]
    | 12 => ![1835623589380,122118443129,21750306797,551504337]
    | 13 => ![2019322792240,125579039640,23926958746,480865483]
    | 15 => ![2904233917780,119584663699,19438252561,618660617]
    | 16 => ![3524231483220,245330703244,47863250602,316372939]
    | 17 => ![2226449623404,122784773103,22281150377,517030719]
    | 18 => ![2169438862384,122469146819,22045552286,523207642]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 100624369, 100624369, 100624369, 65032369, 65032369, 65032369, 100624369, 65032369, 65032369, 65032369, 100624369, 60709408, 41806058, 97221142, 97299962, 151744844, 183545392],[5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 3937138, 3937138, 3937138, 6194893, 6194893, 6194893, 3937138, 6194893, 6194893, 6194893, 3937138, 6652255, 9747562, 4081095, 4077760, 2543577, 2073582]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 97166528, 97291067, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4083405, 4078137, 2543809, 2073698]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 97166528, 97291067, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4083405, 4078137, 2543809, 2073698]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 146811798, 146811798, 146811798, 89747451, 89747451, 89747451, 146811798, 89747451, 89747451, 89747451, 146811798, 83781580, 58349925, 105040974, 105572471, 153740785, 184910884],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2626488, 2626488, 2626488, 4438027, 4438027, 4438027, 2626488, 4438027, 4438027, 4438027, 2626488, 4768132, 6924796, 3758604, 3740112, 2510317, 2057079]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 156144761, 156144761, 156144761, 93340407, 93340407, 93340407, 156144761, 93340407, 93340407, 93340407, 156144761, 87135698, 61692897, 106621105, 106775087, 154144100, 185186805],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2470258, 2470258, 2470258, 4256438, 4256438, 4256438, 2470258, 4256438, 4256438, 4256438, 2470258, 4570026, 6538796, 3703627, 3698270, 2503596, 2053745]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 147255762, 147255762, 147255762, 89983865, 89983865, 89983865, 147255762, 89983865, 89983865, 89983865, 146945235, 84002279, 58508948, 105116140, 105651602, 153759971, 184924009],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2618382, 2618382, 2618382, 4426079, 4426079, 4426079, 2618382, 4426079, 4426079, 4426079, 2623556, 4754998, 6906109, 3755989, 3737359, 2509997, 2056921]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 164833023, 164833023, 164833023, 94858253, 94858253, 94858253, 164833023, 94858253, 94858253, 94858253, 164833023, 88552647, 64804944, 107283133, 107283133, 154519554, 185443666],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2325479, 2325479, 2325479, 4181045, 4181045, 4181045, 2325479, 4181045, 4181045, 4181045, 2325479, 4498413, 6218256, 3680594, 3680594, 2497340, 2050640]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 147408235, 147408235, 147408235, 90065058, 90065058, 90065058, 147408235, 90065058, 90065058, 90065058, 147408235, 84078075, 58563562, 105141954, 105678779, 153766560, 184928517],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2615841, 2615841, 2615841, 4421975, 4421975, 4421975, 2615841, 4421975, 4421975, 4421975, 2615841, 4750487, 6899808, 3755091, 3736413, 2509888, 2056866]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 160063188, 160063188, 160063188, 96803919, 96803919, 96803919, 160063188, 96803919, 96803919, 96803919, 160063188, 90368976, 63096437, 107284520, 107934377, 154313430, 185302650],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2404962, 2404962, 2404962, 4098743, 4098743, 4098743, 2404962, 4098743, 4098743, 4098743, 2404962, 4406615, 6393769, 3680546, 3657936, 2500775, 2052345]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 155691672, 155691672, 147137185, 82906996, 82906996, 82906996, 155691672, 82906996, 82906996, 82906996, 155691672, 77395837, 84932074, 103282868, 103282868, 156947800, 187104913],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2477808, 2477808, 2620357, 4820181, 4820181, 4820181, 2477808, 4820181, 4820181, 4820181, 2477808, 5177363, 4699663, 3824683, 3824683, 2456876, 2030563]⟩,
⟨0,245329922901,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 242782547, 202924353, 202924353, 202924353, 202924353, 202924353, 250671239, 170910086, 170910086, 170910086, 170456466, 170910086, 170910086, 170910086, 250671239, 159549010, 100230837, 124836932, 132738824, 158793525, 188367637],[1839373, 1839373, 1839373, 1839373, 1510930, 1839373, 1839373, 1839373, 1839373, 1839373, 1445925, 2226290, 2226290, 2226290, 2231772, 2226290, 2226290, 2226290, 1445925, 2413531, 3953784, 3135331, 2935729, 2426120, 2015302]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 172220148, 172220148, 162757503, 91708537, 91708537, 91708537, 172220148, 91708537, 91708537, 91708537, 172220148, 85612305, 68207399, 106228876, 106228876, 154930044, 185724497],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2210457, 2210457, 2360065, 4338913, 4338913, 4338913, 2210457, 4338913, 4338913, 4338913, 2210457, 4659180, 5900234, 3717274, 3717274, 2490500, 2047246]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 170404609, 170404609, 161463006, 90979130, 90979130, 90979130, 170404609, 90979130, 90979130, 90979130, 129133695, 84931385, 66800629, 105984733, 105984733, 154760324, 185608385],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2232636, 2232636, 2381636, 4375778, 4375778, 4375778, 2232636, 4375778, 4375778, 4375778, 3014949, 4699704, 6028006, 3725768, 3725768, 2493328, 2048650]⟩,
⟨52591,123718879039,11846492515,0,0,0,0,[132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 153695982, 153695982, 153695982, 93413332, 93413332, 93413332, 153695982, 93413332, 93413332, 93413332, 129133695, 87203775, 60815769, 106206511, 106799497, 154038278, 185114409],[2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2511064, 2511064, 2511064, 4252752, 4252752, 4252752, 2511064, 4252752, 4252752, 4252752, 3014949, 4566586, 6639985, 3718052, 3697421, 2505360, 2054620]⟩]
private theorem success : checkAll pk2_29_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_0_0 lg mn ≤ 106702161291603400 := by decide +kernel
theorem cert : Cert pk2_29_9_0_0 ![5000000000000,1490000000000,0,0] 106702161291603400 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_0_0 106702161291603400 ≤ 108977804364138143 := by decide +kernel
end pk2_29_9_0_0_v

namespace pk2_29_9_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7753555698,3841482014,414417335],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![304154465580,11510870249,7340729899,0],
![0,0,0,0],
![0,240141633,0,0],
![0,79970601383,0,1134854348],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8625497443,0,0],
![0,0,0,300729966],
![233569003416,461836005842,0,850350607],
![6641314011986,0,72889071863,786227948],
![42637064435148,0,0,0],
![0,690471342754,52539561467,0],
![39148176997450,239442976496,18757233290,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1775204488374,121268085146,21034402126,575163242]
  | some i => match i.val with
    | 1 => ![379918035611,113882774038,9823266257,451680862]
    | 3 => ![375235368612,113920904752,9814682870,457173505]
    | 4 => ![375235368612,113920904752,9814682870,457173505]
    | 5 => ![1826965633568,121996596998,21647719527,554894382]
    | 7 => ![1962443050780,123679672425,22808244355,505448239]
    | 9 => ![1833410278390,122087294478,21724081381,552370907]
    | 10 => ![2088561803920,124512055795,23298508709,494675191]
    | 12 => ![1835623589380,122118443129,21750306797,551504337]
    | 13 => ![2019322792240,125579039640,23926958746,480865483]
    | 15 => ![2669679232420,119584663698,19438252561,618660617]
    | 16 => ![3294032971350,227365767979,44543870121,383865567]
    | 17 => ![2027980229956,122784770365,22281150377,517030719]
    | 18 => ![1973976574426,122469146819,22045552286,523207642]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 79446123, 100624369, 100624369, 100624369, 65032369, 65032369, 65032369, 100624369, 65032369, 65032369, 65032369, 100624369, 60709408, 41806058, 97221142, 97299962, 151744844, 183545392],[5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 5035445, 3937138, 3937138, 3937138, 6194893, 6194893, 6194893, 3937138, 6194893, 6194893, 6194893, 3937138, 6652255, 9747562, 4081095, 4077760, 2543577, 2073582]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 97166528, 97291067, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4083405, 4078137, 2543809, 2073698]⟩,
⟨50956,113920109880,9813674875,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60684601, 41690515, 97166528, 97291067, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655117, 9775617, 4083405, 4078137, 2543809, 2073698]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 146811798, 146811798, 146811798, 89747451, 89747451, 89747451, 129133695, 89747451, 89747451, 89747451, 146811798, 83781580, 58349925, 105040974, 105572471, 153740785, 184910884],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2626488, 2626488, 2626488, 4438027, 4438027, 4438027, 3014949, 4438027, 4438027, 4438027, 2626488, 4768132, 6924796, 3758604, 3740112, 2510317, 2057079]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 156144761, 156144761, 156144761, 93340407, 93340407, 93340407, 156144761, 93340407, 93340407, 93340407, 156144761, 87135698, 61692897, 106621105, 106775087, 154144100, 185186805],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2470258, 2470258, 2470258, 4256438, 4256438, 4256438, 2470258, 4256438, 4256438, 4256438, 2470258, 4570026, 6538796, 3703627, 3698270, 2503596, 2053745]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 147255762, 147255762, 147255762, 89983865, 89983865, 89983865, 147255762, 89983865, 89983865, 89983865, 103936881, 84002279, 58508948, 105116140, 105651602, 153759971, 184924009],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2618382, 2618382, 2618382, 4426079, 4426079, 4426079, 2618382, 4426079, 4426079, 4426079, 3797018, 4754998, 6906109, 3755989, 3737359, 2509997, 2056921]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 164833023, 164833023, 164833023, 94858253, 94858253, 94858253, 164833023, 94858253, 94858253, 94858253, 164833023, 88552647, 64804944, 107283133, 107283133, 154519554, 185443666],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2325479, 2325479, 2325479, 4181045, 4181045, 4181045, 2325479, 4181045, 4181045, 4181045, 2325479, 4498413, 6218256, 3680594, 3680594, 2497340, 2050640]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 147408235, 147408235, 147408235, 90065058, 90065058, 90065058, 146945235, 90065058, 90065058, 90065058, 147408235, 84078075, 58563562, 105141954, 105678779, 153766560, 184928517],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2615841, 2615841, 2615841, 4421975, 4421975, 4421975, 2623556, 4421975, 4421975, 4421975, 2615841, 4750487, 6899808, 3755091, 3736413, 2509888, 2056866]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 160063188, 160063188, 160063188, 96803919, 96803919, 96803919, 160063188, 96803919, 96803919, 96803919, 160063188, 90368976, 63096437, 107284520, 107934377, 154313430, 185302650],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2404962, 2404962, 2404962, 4098743, 4098743, 4098743, 2404962, 4098743, 4098743, 4098743, 2404962, 4406615, 6393769, 3680546, 3657936, 2500775, 2052345]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 155691672, 155691672, 147137185, 82906996, 82906996, 82906996, 155691672, 82906996, 82906996, 82906996, 155691672, 77395837, 79144315, 103282868, 103282868, 156249533, 186627205],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2477808, 2477808, 2620357, 4820181, 4820181, 4820181, 2477808, 4820181, 4820181, 4820181, 2477808, 5177363, 5056336, 3824683, 3824683, 2468512, 2036336]⟩,
⟨0,227364987636,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 226924286, 202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 160633366, 160633366, 160633366, 202924353, 160633366, 160633366, 160633366, 247877336, 149955425, 94550570, 122152025, 129299052, 158108227, 187898801],[1839373, 1839373, 1839373, 1839373, 1641607, 1839373, 1839373, 1839373, 2231772, 2231772, 1839373, 2395461, 2395461, 2395461, 1839373, 2395461, 2395461, 2395461, 1468947, 2573395, 4195275, 3210554, 3011315, 2437539, 2020968]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 160659595, 160659595, 160659595, 91708537, 91708537, 91708537, 160659595, 91708537, 91708537, 91708537, 160659595, 85612305, 63310064, 106228876, 106228876, 154339203, 185320282],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2395024, 2395024, 2395024, 4338913, 4338913, 4338913, 2395024, 4338913, 4338913, 4338913, 2395024, 4659180, 6371823, 3717274, 3717274, 2500345, 2052132]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 156939310, 156939310, 156939310, 90979130, 90979130, 90979130, 115173298, 90979130, 90979130, 90979130, 146945235, 84931385, 61977496, 105984733, 105984733, 154178435, 185210295],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2457018, 2457018, 2457018, 4375778, 4375778, 4375778, 3406077, 4375778, 4375778, 4375778, 2623556, 4699704, 6508716, 3725768, 3725768, 2503024, 2053461]⟩,
⟨45487,121267292951,7307507225,0,0,0,0,[122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 122292949, 143245998, 143245998, 143245998, 87848635, 87848635, 87848635, 143245998, 87848635, 87848635, 87848635, 129133695, 82008986, 57072691, 104437261, 104936909, 153586693, 184805464],[3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 3206606, 2704843, 2704843, 2704843, 4533994, 4533994, 4533994, 2704843, 4533994, 4533994, 4533994, 3014949, 4873625, 7089217, 3779608, 3762225, 2512885, 2058354]⟩]
private theorem success : checkAll pk2_29_9_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_1_0 lg mn ≤ 105701055774961356 := by decide +kernel
theorem cert : Cert pk2_29_9_1_0 ![5000000000000,1490000000000,0,0] 105701055774961356 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_1_0 105701055774961356 ≤ 107976698847496099 := by decide +kernel
end pk2_29_9_1_0_v

namespace pk2_29_9_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7791901190,3824732767,415576691],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9278269957,6300369399,46358142],
![0,0,0,0],
![0,0,0,0],
![0,49699464188,0,1195932000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6587587198,0,317422821],
![422650337782,501707241177,65684574974,960104731],
![6029120474122,0,0,944823480],
![43345917861666,0,0,0],
![0,924951791421,60748270661,0],
![39141097520010,0,18754819711,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1926896444874,123719668398,22831799225,504930691]
  | some i => match i.val with
    | 1 => ![379917954011,113882692189,9823266094,451680260]
    | 3 => ![375235368612,113882692189,9823265889,457173631]
    | 4 => ![375235368612,113882692189,9823265889,457173631]
    | 5 => ![1826965633568,121996596998,21647719565,534353699]
    | 7 => ![1962443050780,123679672425,22808244540,505448239]
    | 9 => ![1833410278390,122087294478,21724081515,532214191]
    | 10 => ![2088561803920,124512055795,23298508930,494675191]
    | 12 => ![1835623589380,122118443129,21750306835,531479407]
    | 13 => ![2019322792240,125579039640,23926958676,480865483]
    | 15 => ![2904233917780,119584600969,19438252547,598773719]
    | 16 => ![3415083026420,249942980986,49177363197,383865567]
    | 17 => ![2226449623404,122784770365,22281150415,517030719]
    | 18 => ![2169438862384,122469146819,22045551965,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79671320, 79671320, 79671320, 61759600, 61759600, 61759600, 79671320, 61759600, 61759600, 61759600, 79671320, 57654193, 38966569, 88738711, 88738711, 151690028, 183483935],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5019858, 5019858, 5019858, 6531101, 6531101, 6531101, 5019858, 6531101, 6531101, 6531101, 5019858, 7014359, 10470719, 4489009, 4489009, 2544490, 2074325]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 88684097, 88738711, 151676088, 183483935],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4491769, 4489009, 2544723, 2074325]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 88684097, 88738711, 151676088, 183483935],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 4491769, 4489009, 2544723, 2074325]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 86526538, 86526538, 86526538, 125858749, 86526538, 86526538, 86526538, 125858749, 80774774, 55510436, 96558543, 97028577, 153685969, 184858964],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 4604771, 4604771, 4604771, 3106703, 4604771, 4604771, 4604771, 3106703, 4947077, 7290328, 4109123, 4089240, 2511230, 2057707]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 135191712, 135191712, 135191712, 90119494, 90119494, 90119494, 135191712, 90119494, 90119494, 90119494, 129133695, 84128892, 58853408, 98138674, 98231194, 154089284, 185134885],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2881829, 2881829, 2881829, 4419224, 4419224, 4419224, 2881829, 4419224, 4419224, 4419224, 3014949, 4747462, 6866371, 4042283, 4038369, 2504510, 2054372]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 86762952, 86762952, 86762952, 126302713, 86762952, 86762952, 86762952, 126302713, 80995473, 55669459, 96633709, 97107709, 153705155, 184872089],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 4590701, 4590701, 4590701, 3094264, 4590701, 4590701, 4590701, 3094264, 4933942, 7269857, 4105943, 4085893, 2510911, 2057548]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 143879974, 143879974, 143879974, 91637340, 91637340, 91637340, 143879974, 91637340, 91637340, 91637340, 143879974, 85545841, 61965455, 98739240, 98739240, 154464738, 185391746],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2690912, 2690912, 2690912, 4342511, 4342511, 4342511, 2690912, 4342511, 4342511, 4342511, 2690912, 4663135, 6509953, 4016879, 4016879, 2498253, 2051268]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 86844145, 86844145, 86844145, 126455186, 86844145, 86844145, 86844145, 115173298, 81071269, 55724073, 96659523, 97134885, 153711744, 184876597],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 4585869, 4585869, 4585869, 3089992, 4585869, 4585869, 4585869, 3406077, 4929431, 7262827, 4104851, 4084743, 2510801, 2057494]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 93583006, 93583006, 93583006, 139110139, 93583006, 93583006, 93583006, 115173298, 87362170, 60256948, 98802089, 99390483, 154258614, 185250730],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 4244177, 4244177, 4244177, 2795725, 4244177, 4244177, 4244177, 3406077, 4558580, 6704453, 4014220, 3989331, 2501688, 2052972]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 149643065, 149643065, 141420918, 79686083, 79686083, 79686083, 149643065, 79686083, 79686083, 79686083, 129133695, 74389031, 82092585, 94738974, 94738974, 156892984, 187052993],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2578600, 2578600, 2744948, 5018836, 5018836, 5018836, 2578600, 5018836, 5018836, 5018836, 3014949, 5389378, 4868650, 4186091, 4186091, 2457790, 2031190]⟩,
⟨0,249942200643,0,0,0,0,0,[170456466, 235263351, 202924353, 235263351, 170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 171757633, 171757633, 171757633, 235263351, 171757633, 171757633, 171757633, 146945235, 160340218, 94698049, 115081452, 125556705, 158413775, 188093419],[2231772, 1572890, 1839373, 1572890, 2231772, 1839373, 1839373, 2231772, 2231772, 1839373, 1839373, 2216046, 2216046, 2216046, 1572890, 2216046, 2216046, 2216046, 2623556, 2400346, 4187822, 3409272, 3115165, 2432448, 2018616]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 153379003, 153379003, 153379003, 88487624, 88487624, 88487624, 146945235, 88487624, 88487624, 88487624, 146945235, 82605499, 65367910, 97684982, 97684982, 154875228, 185672577],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2516346, 2516346, 2516346, 4501699, 4501699, 4501699, 2623556, 4501699, 4501699, 4501699, 2623556, 4838124, 6160423, 4061474, 4061474, 2491413, 2047874]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 149451559, 149451559, 149451559, 87758217, 87758217, 87758217, 146945235, 87758217, 87758217, 87758217, 129133695, 81924578, 63961140, 97440839, 97440839, 154705508, 185556465],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2581791, 2581791, 2581791, 4538564, 4538564, 4538564, 2623556, 4538564, 4538564, 4538564, 3014949, 4878648, 6304939, 4071801, 4071801, 2494241, 2049277]⟩,
⟨52591,123718879039,11846492515,0,0,0,0,[132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 90192419, 90192419, 90192419, 115173298, 90192419, 90192419, 90192419, 132742933, 84196969, 57976280, 97724080, 98255603, 153983462, 185062489],[2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 4415538, 4415538, 4415538, 3406077, 4415538, 4415538, 4415538, 2935639, 4743411, 6972896, 4059820, 4037337, 2506273, 2055247]⟩]
private theorem success : checkAll pk2_29_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_8_0 lg mn ≤ 105218969717961591 := by decide +kernel
theorem cert : Cert pk2_29_9_8_0 ![5000000000000,1490000000000,0,0] 105218969717961591 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_8_0 105218969717961591 ≤ 107494612790496334 := by decide +kernel
end pk2_29_9_8_0_v

namespace pk2_4_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013808,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![897403822435,24171707812,10606281486,0],
![0,0,0,0],
![0,0,0,0],
![463395498074,118590924858,0,856573532],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11271238310,0,258555147],
![0,0,0,0],
![0,59083200869,96542084470,119180025],
![11775074039389,453338306009,0,1125944954],
![40003926329514,0,0,0],
![0,800744933509,37904208038,0],
![40386598359171,0,14817474039,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2228913933417,130304509287,26410401048,432325707]
  | some i => match i.val with
    | 1 => ![379918035609,113882886744,9823266001,451680263]
    | 3 => ![375235372409,114009587458,9794834143,457173444]
    | 4 => ![375235372409,114009598772,9794834143,457173444]
    | 5 => ![1826965659230,121996596998,21647719522,534353699]
    | 7 => ![1962443050778,123679696712,22808244342,505448239]
    | 9 => ![1833410278388,122087312438,21724081324,532214191]
    | 10 => ![2088561803918,124512059090,23298508662,494675191]
    | 12 => ![1835623589378,122118500576,21750306734,531479407]
    | 13 => ![2019322836242,125579057582,23926958714,480865483]
    | 15 => ![4118232140558,119584709342,19438252571,598774623]
    | 16 => ![5711009869358,174149174940,57733698008,383865567]
    | 17 => ![3405964319273,122784803372,22281150371,517030719]
    | 18 => ![3306713925417,122469150416,22045551910,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 141335747, 141335747, 133570047, 75262320, 75262320, 75262320, 141335747, 75262320, 75262320, 75262320, 141335747, 70259334, 62115881, 125234956, 125234956, 161639452, 192836877],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2746820, 2746820, 2917464, 5325042, 5325042, 5325042, 2746820, 5325042, 5325042, 5325042, 2746820, 5718334, 6494500, 3124180, 3124180, 2378696, 1961288]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 125205493, 125205493, 161625512, 192827340],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3125005, 3125005, 2378928, 1961403]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75153434, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 125205493, 125205493, 161625512, 192827340],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5332579, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3125005, 3125005, 2378928, 1961403]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 170456466, 170456466, 177219705, 95373531, 95373531, 95373531, 187523176, 95373531, 95373531, 95373531, 146945235, 93219558, 78659747, 131121851, 131302713, 163635393, 194202369],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2231772, 2231772, 2150033, 4159249, 4159249, 4159249, 2025508, 4159249, 4159249, 4159249, 2623556, 4262545, 5089877, 2971261, 2967286, 2345436, 1944785]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 194270413, 194270413, 183596215, 99426825, 99426825, 99426825, 170456466, 99426825, 99426825, 99426825, 194270413, 96573676, 82002719, 132309061, 133135242, 164038708, 194478290],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 1943962, 1943962, 2072968, 3987794, 3987794, 3987794, 2231772, 3987794, 3987794, 3987794, 1943962, 4108482, 4873998, 2945173, 2927018, 2338716, 1941450]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 187967140, 187967140, 177639275, 95566344, 95566344, 95566344, 146945235, 95566344, 95566344, 95566344, 170456466, 93440257, 78818770, 131178326, 131401471, 163654579, 194215494],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2020142, 2020142, 2144962, 4151093, 4151093, 4151093, 2623556, 4151093, 4151093, 4151093, 2231772, 4251391, 5078870, 2970020, 2965116, 2345117, 1944626]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 197120787, 197120787, 186289975, 103200126, 103200126, 103200126, 197120787, 103200126, 103200126, 103200126, 197120787, 97990625, 85114766, 133414261, 134041530, 164414162, 194735151],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 1909514, 1909514, 2040412, 3828183, 3828183, 3828183, 1909514, 3828183, 3828183, 3828183, 1909514, 4048545, 4688790, 2920887, 2907103, 2332459, 1938346]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 188119613, 188119613, 177783371, 95632563, 95632563, 95632563, 188119613, 95632563, 95632563, 95632563, 188119613, 93516053, 78873384, 131197721, 131435389, 163661168, 194220002],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2018300, 2018300, 2143221, 4148292, 4148292, 4148292, 2018300, 4148292, 4148292, 4148292, 2018300, 4247560, 5075090, 2969594, 2964371, 2345007, 1944572]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 200774566, 200774566, 189742997, 101128593, 101128593, 101128593, 200774566, 101128593, 101128593, 101128593, 170456466, 99806955, 83406259, 132807509, 135203264, 164208038, 194594135],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 1865355, 1865355, 1998680, 3915809, 3915809, 3915809, 1865355, 3915809, 3915809, 3915809, 2231772, 3971714, 4790469, 2934220, 2881575, 2335894, 1940050]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 174677437, 170456466, 146945235, 93017028, 93017028, 93017028, 174677437, 93017028, 93017028, 93017028, 174677437, 86833815, 135197931, 127299205, 127299205, 170456466, 198868899],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2180758, 2231772, 2623556, 4272781, 4272781, 4272781, 2180758, 4272781, 4272781, 4272781, 2180758, 4586484, 2881693, 3066346, 3066346, 2231772, 1888386]⟩,
⟨0,174148384155,0,0,0,0,0,[202924353, 170456466, 250671239, 250671239, 202924353, 250671239, 170456466, 202924353, 202924353, 202924353, 250671239, 211578779, 211578779, 211578779, 202924353, 211578779, 211578779, 211578779, 202924353, 197514294, 174500546, 165158377, 170862123, 175198146, 202112846],[1839373, 2231772, 1445925, 1445925, 1839373, 1445925, 2231772, 1839373, 1839373, 1839373, 1445925, 1768058, 1768058, 1768058, 1839373, 1768058, 1768058, 1768058, 1839373, 1904758, 2182896, 2320058, 2226869, 2174465, 1849181]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 191205913, 191205913, 180700094, 101818570, 101818570, 101818570, 191205913, 101818570, 101818570, 101818570, 191205913, 95050283, 117622356, 132160873, 132160873, 168336053, 197418252],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 1980999, 1980999, 2107970, 3886623, 3886623, 3886623, 1980999, 3886623, 3886623, 3886623, 1980999, 4172922, 3337462, 2948429, 2948429, 2267106, 1905918]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 189836155, 189836155, 179405597, 101089163, 101089163, 101089163, 146945235, 101089163, 101089163, 101089163, 129133695, 94369363, 115173298, 131817228, 131817228, 168040586, 197216113],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 1997554, 1997554, 2123615, 3917477, 3917477, 3917477, 2623556, 3917477, 3917477, 3917477, 3014949, 4204434, 3406077, 2955980, 2955980, 2272030, 1908361]⟩,
⟨66735,130303715712,20513948393,0,0,0,0,[153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 210635416, 202924353, 202924353, 107399266, 107399266, 107399266, 202924353, 107399266, 107399266, 107399266, 215213184, 106984534, 88578025, 134644189, 138402748, 164831988, 195021001],[2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 1775832, 1839373, 1839373, 3676553, 3676553, 3676553, 1839373, 3676553, 3676553, 3676553, 1738109, 3690983, 4497130, 2893860, 2811270, 2325497, 1934891]⟩]
private theorem success : checkAll pk2_4_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_0_0_0 lg mn ≤ 119365308560306013 := by decide +kernel
theorem cert : Cert pk2_4_0_0_0 ![5000000000000,1490000000000,0,0] 119365308560306013 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_0_0_0 119365308560306013 ≤ 121787587397241876 := by decide +kernel
end pk2_4_0_0_0_v

namespace pk2_4_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722740197347,24753903308,10354807927,0],
![776035718024,0,0,0],
![0,0,0,0],
![0,135588165536,0,892355758],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1294996881,0],
![0,5309137358,0,148464426],
![0,71185818554,11662709857,242872366],
![11921172415677,438438099179,84996230758,1087362913],
![40003926329514,0,0,0],
![0,803055704594,37875467321,0],
![40386598359171,0,14846214756,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1719067996641,120040444272,24718261121,463478168]
  | some i => match i.val with
    | 1 => ![379918035609,110417248581,10598993238,451680121]
    | 3 => ![375235371463,110550757911,10569040675,457173444]
    | 4 => ![375235371463,110550757911,10569040675,457173444]
    | 5 => ![1391689655267,111436925522,20010929931,595905680]
    | 7 => ![1581402726267,112900858553,20923696263,554638519]
    | 9 => ![1401735781418,111668705921,20155381379,590127856]
    | 10 => ![1761091541267,113556148523,21332253036,543191919]
    | 12 => ![1416971387501,112019989805,20374454167,582140712]
    | 13 => ![1551577506488,115165750847,22309936971,516398261]
    | 15 => ![3660458286175,110285719079,17807612970,656029595]
    | 16 => ![4817425293409,265020802268,50683191881,585846027]
    | 17 => ![2887586639018,111986460233,20353552069,570612331]
    | 18 => ![2713370329267,111557852567,20086325028,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 133136155, 133136155, 125820981, 70895966, 70895966, 70895966, 133136155, 70895966, 70895966, 70895966, 140665206, 69925994, 58510828, 125236532, 125236532, 161639452, 192836877],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 2926998, 2926998, 3107761, 5667622, 5667622, 5667622, 2926998, 5667622, 5667622, 5667622, 2761554, 5744886, 6905892, 3124135, 3124135, 2378696, 1961288]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 125205493, 125205493, 161625512, 192827340],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3125005, 3125005, 2378928, 1961403]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 125205493, 125205493, 161625512, 192827340],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3125005, 3125005, 2378928, 1961403]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 176544917, 176544917, 166844646, 86478740, 86478740, 86478740, 176544917, 86478740, 86478740, 86478740, 170456466, 86478740, 71323728, 129408298, 129408298, 163185269, 193894424],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2158188, 2158188, 2291958, 4607616, 4607616, 4607616, 2158188, 4607616, 4607616, 4607616, 2231772, 4607616, 5633548, 3008914, 3008914, 2352937, 1948507]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 181851698, 181851698, 171859846, 92154694, 92154694, 92154694, 181851698, 92154694, 92154694, 92154694, 189380749, 92154694, 76004996, 131002220, 131002220, 163750043, 194280805],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2094052, 2094052, 2214811, 4316364, 4316364, 4316364, 2094052, 4316364, 4316364, 4316364, 2003058, 4316364, 5273635, 2973889, 2973889, 2343526, 1943837]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 177384751, 177384751, 167638336, 86779306, 86779306, 86779306, 146945235, 86779306, 86779306, 86779306, 129133695, 86779306, 71571621, 129660547, 129660547, 163215177, 193914884],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2148038, 2148038, 2278733, 4589728, 4589728, 4589728, 2623556, 4589728, 4589728, 4589728, 3014949, 4589728, 5613802, 3003372, 3003372, 2352439, 1948259]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 184227028, 184227028, 174104663, 97530735, 97530735, 97530735, 184227028, 97530735, 97530735, 97530735, 191756079, 95323769, 80438911, 131715664, 131715664, 164284974, 194646770],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2065344, 2065344, 2187681, 4067999, 4067999, 4067999, 2065344, 4067999, 4067999, 4067999, 1974350, 4161354, 4967065, 2958212, 2958212, 2334612, 1939414]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 170456466, 170456466, 168842032, 87235138, 87235138, 87235138, 178658430, 87235138, 87235138, 87235138, 186187481, 87235138, 71947571, 130018399, 130043104, 163260533, 193945914],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2231772, 2231772, 2258674, 4565000, 4565000, 4565000, 2132645, 4565000, 4565000, 4565000, 2041651, 4565000, 5583855, 2995508, 2994965, 2351683, 1947884]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 170456466, 189911237, 179476553, 91262366, 91262366, 91262366, 189911237, 91262366, 91262366, 91262366, 197440288, 91262366, 75269045, 131197975, 133468217, 163661254, 194220061],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2231772, 1996646, 2122757, 4361463, 4361463, 4361463, 1996646, 4361463, 4361463, 4361463, 1905652, 4361463, 5324576, 2969588, 2919701, 2345005, 1944571]⟩,
⟨42118,110284881582,5378147717,0,0,0,0,[103532562, 103532562, 103532562, 103532562, 103532562, 103532562, 103532562, 103532562, 163734934, 163734934, 154738509, 87190053, 87190053, 87190053, 163734934, 87190053, 87190053, 87190053, 170456466, 85136948, 127306770, 125205493, 125205493, 169939366, 198515134],[3814121, 3814121, 3814121, 3814121, 3814121, 3814121, 3814121, 3814121, 2343778, 2343778, 2493691, 4567279, 4567279, 4567279, 2343778, 4567279, 4567279, 4567279, 2231772, 4687470, 3066134, 3125005, 3125005, 2240389, 1892662]⟩,
⟨0,265020021925,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671239, 202924353, 129133695, 115173298, 129133695, 188972031, 188972031, 188972031, 202924353, 188972031, 188972031, 188972031, 202924353, 180153072, 155855529, 159817143, 164758365, 173383643, 200871482],[1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1445925, 1839373, 3014949, 3406077, 3014949, 2007997, 2007997, 2007997, 1839373, 2007997, 2007997, 2007997, 1839373, 2114581, 2475078, 2409062, 2326723, 2196395, 1864184]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 178536906, 178536906, 168727186, 95072217, 95072217, 95072217, 170456466, 95072217, 95072217, 95072217, 186065957, 92495153, 108235762, 130006604, 130006604, 167638537, 196941057],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2134114, 2134114, 2260588, 4171994, 4171994, 4171994, 2231772, 4171994, 4171994, 4171994, 2043120, 4299157, 3647450, 2995767, 2995767, 2278729, 1911686]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 170456466, 170456466, 129133695, 94244889, 94244889, 94244889, 146945235, 94244889, 94244889, 94244889, 146945235, 91722821, 103936881, 129539957, 129539957, 167119897, 196586238],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2231772, 2231772, 3014949, 4210725, 4210725, 4210725, 2623556, 4210725, 4210725, 4210725, 2623556, 4338191, 3797018, 3006021, 3006021, 2287372, 1915974]⟩,
⟨66735,120039657543,22586041813,0,0,0,0,[143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 170456466, 170456466, 170456466, 96273452, 96273452, 96273452, 170456466, 96273452, 96273452, 96273452, 202924353, 96273452, 79401961, 132665722, 137851701, 164159871, 194561182],[2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2231772, 2231772, 2231772, 4121182, 4121182, 4121182, 2231772, 4121182, 4121182, 4121182, 1839373, 4121182, 5038502, 2937336, 2823378, 2336697, 1940448]⟩]
private theorem success : checkAll pk2_4_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_4_0_0 lg mn ≤ 113238033170639968 := by decide +kernel
theorem cert : Cert pk2_4_4_0_0 ![5000000000000,1490000000000,0,0] 113238033170639968 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_4_0_0 113238033170639968 ≤ 115660312007575831 := by decide +kernel
end pk2_4_4_0_0_v

namespace pk2_5_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![897403822435,24283516311,10606281486,0],
![463395498074,331101988,0,0],
![0,0,0,0],
![0,118148014372,0,856573532],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,258555147],
![0,11271238310,0,0],
![0,59083200869,96542084470,119180025],
![11775074039388,453645331436,0,1089676149],
![513105383766,0,0,0],
![39490820945749,800437908081,36104142410,0],
![40386598359171,0,16617539667,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2060310425417,126403608596,24412618378,499925093]
  | some i => match i.val with
    | 1 => ![379918035608,113882886744,9823266001,451680263]
    | 3 => ![375235372408,114009587457,9794834143,457173444]
    | 4 => ![375235372408,114009598771,9794834143,457173444]
    | 5 => ![1826965659231,121996672840,21647719522,543286403]
    | 7 => ![1962443050778,123679774642,22808244342,518111483]
    | 9 => ![1833410278388,122087390368,21724081324,542088838]
    | 10 => ![2088561803918,124512137020,23298508662,494675493]
    | 12 => ![1835623589378,122118460966,21750306734,541677748]
    | 13 => ![2019322836243,125579132086,23926958714,507541838]
    | 15 => ![3491641414328,119584623130,19438252554,598773903]
    | 16 => ![4745962753269,174149174940,48407758328,383865567]
    | 17 => ![2723486940417,122784770365,22281150371,517030719]
    | 18 => ![2658945116563,122469224920,22045551910,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 141335747, 141335747, 133570047, 75262320, 75262320, 75262320, 141335747, 75262320, 75262320, 75262320, 141335747, 70259334, 62115881, 125234956, 125234956, 161639452, 192836877],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2746820, 2746820, 2917464, 5325042, 5325042, 5325042, 2746820, 5325042, 5325042, 5325042, 2746820, 5718334, 6494500, 3124180, 3124180, 2378696, 1961288]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 125205493, 125205493, 161625512, 192827340],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3125005, 3125005, 2378928, 1961403]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75153434, 141170446, 70177161, 62000337, 125205493, 125205493, 161625512, 192827340],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5332579, 2750452, 5724879, 6506370, 3125005, 3125005, 2378928, 1961403]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 170456466, 170456466, 177219705, 95373531, 95373531, 95373531, 187523176, 95373531, 95373531, 95373531, 115173298, 93219558, 78659747, 131121851, 131637001, 163635393, 194202369],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2231772, 2231772, 2150033, 4159249, 4159249, 4159249, 2025508, 4159249, 4159249, 4159249, 3406077, 4262545, 5089877, 2971261, 2959941, 2345436, 1944785]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 194270413, 194270413, 183596215, 99426825, 99426825, 99426825, 194270413, 99426825, 99426825, 99426825, 194270413, 96573676, 82002719, 132309061, 133469530, 164038708, 194478290],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 1943962, 1943962, 2072968, 3987794, 3987794, 3987794, 1943962, 3987794, 3987794, 3987794, 1943962, 4108482, 4873998, 2945173, 2919673, 2338716, 1941450]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 187967140, 187967140, 177639275, 95566344, 95566344, 95566344, 187967140, 95566344, 95566344, 95566344, 187967140, 93440257, 78818770, 131178326, 131735759, 163654579, 194215494],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2020142, 2020142, 2144962, 4151093, 4151093, 4151093, 2020142, 4151093, 4151093, 4151093, 2020142, 4251391, 5078870, 2970020, 2957771, 2345117, 1944626]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 197120787, 197120787, 186289975, 103200126, 103200126, 103200126, 197120787, 103200126, 103200126, 103200126, 197120787, 97990625, 85114766, 133414261, 134375818, 164414162, 194735151],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 1909514, 1909514, 2040412, 3828183, 3828183, 3828183, 1909514, 3828183, 3828183, 3828183, 1909514, 4048545, 4688790, 2920887, 2899758, 2332459, 1938346]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 188119613, 188119613, 177783371, 95632563, 95632563, 95632563, 170456466, 95632563, 95632563, 95632563, 188119613, 93516053, 78873384, 131197721, 131769676, 163661168, 194220002],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2018300, 2018300, 2143221, 4148292, 4148292, 4148292, 2231772, 4148292, 4148292, 4148292, 2018300, 4247560, 5075090, 2969594, 2957025, 2345007, 1944572]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 200774566, 200774566, 189742997, 101128593, 101128593, 101128593, 200774566, 101128593, 101128593, 101128593, 170456466, 99806955, 83406259, 132807509, 135537551, 164208038, 194594135],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 1865355, 1865355, 1998680, 3915809, 3915809, 3915809, 1865355, 3915809, 3915809, 3915809, 2231772, 3971714, 4790469, 2934220, 2874230, 2335894, 1940050]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 174677437, 174677437, 165079776, 93017028, 93017028, 93017028, 174677437, 93017028, 93017028, 93017028, 174677437, 86833815, 119736481, 128640686, 128640686, 168591113, 197592747],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2180758, 2180758, 2321368, 4272781, 4272781, 4272781, 2180758, 4272781, 4272781, 4272781, 2180758, 4586484, 3278230, 3028761, 3028761, 2262856, 1903810]⟩,
⟨0,174148384155,0,0,0,0,0,[250671239, 202924353, 250671239, 170456466, 202924353, 202924353, 202924353, 250671239, 170456466, 250671239, 202924353, 182705901, 182705901, 182705901, 202924353, 182705901, 182705901, 182705901, 170456466, 170560711, 150687510, 156701509, 161197937, 172325212, 200147373],[1445925, 1839373, 1445925, 2231772, 1839373, 1839373, 1839373, 1445925, 2231772, 1445925, 1839373, 2083728, 2083728, 2083728, 1839373, 2083728, 2083728, 2083728, 2231772, 2230512, 2561196, 2460980, 2386053, 2209187, 1872935]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 191205913, 191205913, 180700094, 101818570, 101818570, 101818570, 170456466, 101818570, 101818570, 101818570, 191205913, 95050283, 100781870, 132495160, 132495160, 166304326, 196028278],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 1980999, 1980999, 2107970, 3886623, 3886623, 3886623, 2231772, 3886623, 3886623, 3886623, 1980999, 4172922, 3930475, 2941083, 2941083, 2300962, 1922717]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 189836155, 189836155, 179405597, 101089163, 101089163, 101089163, 146945235, 101089163, 101089163, 101089163, 170456466, 94369363, 99189271, 132151515, 132151515, 166112186, 192827340],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 1997554, 1997554, 2123615, 3917477, 3917477, 3917477, 2623556, 3917477, 3917477, 3917477, 2231772, 4204434, 3997842, 2948635, 2948635, 2304164, 1961403]⟩,
⟨58839,126402814896,15723780925,0,0,0,0,[141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 202924353, 203598168, 170456466, 102354879, 102354879, 102354879, 203598168, 102354879, 102354879, 102354879, 202924353, 101210595, 84417645, 133166688, 136332507, 164330057, 194677613],[2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 1839373, 1833821, 2231772, 3863937, 3863937, 3863937, 1833821, 3863937, 3863937, 3863937, 1839373, 3912340, 4730278, 2926327, 2856761, 2333861, 1939041]⟩]
private theorem success : checkAll pk2_5_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_5_0_0_0 lg mn ≤ 115847180643230590 := by decide +kernel
theorem cert : Cert pk2_5_0_0_0 ![5000000000000,1490000000000,0,0] 115847180643230590 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_5_0_0_0 115847180643230590 ≤ 118185314422338601 := by decide +kernel
end pk2_5_0_0_0_v
end
end Band78A1.Early80
