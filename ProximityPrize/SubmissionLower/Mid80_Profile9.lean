import ProximityPrize.SubmissionLower.Mid80_Profile5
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

abbrev HS10000 : Fin 5 → Shape := ![⟨547,760,167,16698⟩,⟨547,760,167,16698⟩,⟨621,864,190,10750⟩,⟨1420,1975,434,22786⟩,⟨4106,5710,1255,162596⟩]
abbrev M10000 : Mass := ![21445,306688,1434150,8942440]
def ML10000 : List Mass := [M10000,M1,M2,M2,M3,M4,M5,M5,M96,M96,M96,M97,M97,M97,M97,M97,M97,M97,M97,M97,M57,M58,M59,M59,M60]
abbrev HS10001 : Fin 5 → Shape := ![⟨547,760,167,13452⟩,⟨547,760,167,13452⟩,⟨621,864,190,10750⟩,⟨1420,1975,434,22786⟩,⟨4106,5710,1255,162596⟩]
def ML10001 : List Mass := [M159,M28,M29,M29,M30,M31,M32,M32,M96,M96,M96,M97,M97,M97,M97,M97,M97,M97,M97,M97,M57,M58,M59,M59,M60]
abbrev HS10002 : Fin 5 → Shape := ![⟨501,696,153,7614⟩,⟨621,864,190,10750⟩,⟨621,864,190,10750⟩,⟨1420,1975,434,22786⟩,⟨4106,5710,1255,162596⟩]
def ML10002 : List Mass := [M69,M196,M197,M197,M198,M199,M200,M201,M96,M96,M96,M97,M97,M97,M97,M97,M97,M97,M97,M97,M57,M58,M59,M59,M60]
abbrev HS10003 : Fin 5 → Shape := ![⟨501,696,153,7614⟩,⟨621,864,190,14494⟩,⟨621,864,190,14494⟩,⟨1420,1975,434,46538⟩,⟨4106,5710,1255,162596⟩]
def ML10003 : List Mass := [M69,M217,M185,M185,M186,M187,M188,M189,M153,M153,M153,M154,M154,M154,M154,M154,M154,M154,M154,M154,M219,M220,M235,M236,M237]
abbrev HS10004 : Fin 5 → Shape := ![⟨501,696,153,7614⟩,⟨621,864,190,10750⟩,⟨621,864,190,10750⟩,⟨1420,1975,434,46538⟩,⟨4106,5710,1255,162596⟩]
abbrev M10001 : Mass := ![275,6817,25755,132884]
abbrev M10002 : Mass := ![273,6817,25755,132884]
def ML10004 : List Mass := [M69,M196,M197,M197,M198,M199,M200,M201,M96,M96,M96,M97,M97,M97,M97,M97,M97,M97,M97,M97,M126,M127,M10001,M10001,M10002]
def ML10005 : List Mass := [M13,M202,M203,M203,M203,M203,M204,M204,M204,M204,M204,M204,M204,M204,M204,M204,M204,M204,M204,M204,M17,M17,M18,M19,M19,M20]
def ML10006 : List Mass := [M13,M205,M206,M206,M206,M206,M207,M207,M207,M207,M207,M207,M207,M207,M207,M207,M207,M207,M207,M207,M24,M24,M25,M26,M26,M27]
abbrev W10000 : List (Option (ℕ × ℕ × ℕ)) := [some (3, 1, 4),some (3, 1, 4),some (3, 1, 4),some (3, 1, 4),some (9, 1, 25),some (9, 1, 25),some (9, 1, 25),some (9, 1, 25),none,none,none,none,some (11, 1, 36),some (11, 1, 36),some (16590072, 1643376, 57674472),some (98878500, 9400356, 333887400),none,some (11, 1, 36),some (16424622, 1580712, 55942422),some (11, 1, 36),some (29, 1, 225),some (29, 1, 225),some (73334640, 4495920, 954534960),some (491920000, 32718400, 6904726400),some (15, 1, 64),some (15, 1, 64),some (12342408, 2026296, 111630912),some (68499000, 10150596, 565878204),some (0, 0, 0),some (0, 0, 0),some (0, 0, 0),some (0, 0, 0),none,none,none,none,none,none,none,none,none,none,none,some (0, 0, 0),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0, 0, 0),none,none,none,some (0, 0, 0),none,none,none,some (0, 0, 0),none,none,none,none,none,none,none,some (0, 0, 0),none,none,none]
abbrev HS10005 : Fin 5 → Shape := ![⟨547,760,167,8372⟩,⟨547,760,167,8372⟩,⟨621,864,190,10750⟩,⟨1420,1975,434,22786⟩,⟨4106,5710,1255,162596⟩]
def ML10007 : List Mass := [M158,M49,M50,M50,M51,M52,M53,M53,M96,M96,M96,M97,M97,M97,M97,M97,M97,M97,M97,M97,M57,M58,M59,M59,M60]

section Prof_pk1_12_12_12_0
def pk1_12_12_12_0 : Profile := ⟨HS10000, ML10000, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_12_12_12_0_seedTab (i : ℕ) : Mass := ML314.getD i (fun _ => 0)
private theorem pk1_12_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_12_12_12_0.cutWeight 0) i k = pk1_12_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_12_12_12_0.cutWeight 0) pk1_12_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_12_12_12_0_seedLimit_eq : pk1_12_12_12_0.seedLimit = 1677258692 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_12_12_12_0.cutWeight 0) pk1_12_12_12_0.history pk1_12_12_12_0_seedTab pk1_12_12_12_0_seedRun]; decide +kernel
private def pk1_12_12_12_0_pointTab (i : ℕ) : Mass := ML315.getD i (fun _ => 0)
private theorem pk1_12_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_12_12_12_0.cutWeight 2) i k = pk1_12_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_12_12_12_0.cutWeight 2) pk1_12_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_12_12_12_0_pointLimit_eq : pk1_12_12_12_0.pointLimit = 857351647200 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_12_12_12_0.cutWeight 2) (fun _ => pk1_12_12_12_0.initialMass) pk1_12_12_12_0_pointTab pk1_12_12_12_0_pointRun]; decide +kernel
theorem pk1_12_12_12_0_valid : pk1_12_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_12_12_12_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_12_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_12_12_12_0
section Prof_pk1_14_12_12_0
def pk1_14_12_12_0 : Profile := ⟨HS10001, ML10001, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_14_12_12_0_seedTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem pk1_14_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_12_12_0.cutWeight 0) i k = pk1_14_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_14_12_12_0.cutWeight 0) pk1_14_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_12_12_0_seedLimit_eq : pk1_14_12_12_0.seedLimit = 1365068650 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_12_12_0.cutWeight 0) pk1_14_12_12_0.history pk1_14_12_12_0_seedTab pk1_14_12_12_0_seedRun]; decide +kernel
private def pk1_14_12_12_0_pointTab (i : ℕ) : Mass := ML48.getD i (fun _ => 0)
private theorem pk1_14_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_12_12_0.cutWeight 2) i k = pk1_14_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_14_12_12_0.cutWeight 2) pk1_14_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_12_12_0_pointLimit_eq : pk1_14_12_12_0.pointLimit = 810648393960 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_12_12_0.cutWeight 2) (fun _ => pk1_14_12_12_0.initialMass) pk1_14_12_12_0_pointTab pk1_14_12_12_0_pointRun]; decide +kernel
theorem pk1_14_12_12_0_valid : pk1_14_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_12_12_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_12_12_0
section Prof_pk2_13_13_13_0
def pk2_13_13_13_0 : Profile := ⟨HS10002, ML10002, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_13_13_0_seedTab (i : ℕ) : Mass := ML449.getD i (fun _ => 0)
private theorem pk2_13_13_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_13_0.cutWeight 0) i k = pk2_13_13_13_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_13_0.cutWeight 0) pk2_13_13_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_13_0_seedLimit_eq : pk2_13_13_13_0.seedLimit = (46667487956107 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_13_0.cutWeight 0) pk2_13_13_13_0.history pk2_13_13_13_0_seedTab pk2_13_13_13_0_seedRun]; decide +kernel
private def pk2_13_13_13_0_pointTab (i : ℕ) : Mass := ML450.getD i (fun _ => 0)
private theorem pk2_13_13_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_13_0.cutWeight 2) i k = pk2_13_13_13_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_13_0.cutWeight 2) pk2_13_13_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_13_0_pointLimit_eq : pk2_13_13_13_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_13_0.cutWeight 2) (fun _ => pk2_13_13_13_0.initialMass) pk2_13_13_13_0_pointTab pk2_13_13_13_0_pointRun]; decide +kernel
theorem pk2_13_13_13_0_valid : pk2_13_13_13_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_13_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_13_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_13_0
section Prof_pk2_5_5_1_0
def pk2_5_5_1_0 : Profile := ⟨HS10003, ML10003, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_5_5_1_0_seedTab (i : ℕ) : Mass := ML653.getD i (fun _ => 0)
private theorem pk2_5_5_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_1_0.cutWeight 0) i k = pk2_5_5_1_0_seedTab i k := running_eq_table_fast 25 (pk2_5_5_1_0.cutWeight 0) pk2_5_5_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_5_1_0_seedLimit_eq : pk2_5_5_1_0.seedLimit = (11301496490 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_1_0.cutWeight 0) pk2_5_5_1_0.history pk2_5_5_1_0_seedTab pk2_5_5_1_0_seedRun]; decide +kernel
private def pk2_5_5_1_0_pointTab (i : ℕ) : Mass := ML654.getD i (fun _ => 0)
private theorem pk2_5_5_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_1_0.cutWeight 2) i k = pk2_5_5_1_0_pointTab i k := running_eq_table_fast 25 (pk2_5_5_1_0.cutWeight 2) pk2_5_5_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_5_1_0_pointLimit_eq : pk2_5_5_1_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_1_0.cutWeight 2) (fun _ => pk2_5_5_1_0.initialMass) pk2_5_5_1_0_pointTab pk2_5_5_1_0_pointRun]; decide +kernel
theorem pk2_5_5_1_0_valid : pk2_5_5_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_5_1_0 W83 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_5_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_5_1_0
section Prof_pk2_5_5_5_0
def pk2_5_5_5_0 : Profile := ⟨HS10004, ML10004, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_5_5_5_0_seedTab (i : ℕ) : Mass := ML10005.getD i (fun _ => 0)
private theorem pk2_5_5_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_5_0.cutWeight 0) i k = pk2_5_5_5_0_seedTab i k := running_eq_table_fast 25 (pk2_5_5_5_0.cutWeight 0) pk2_5_5_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_5_5_0_seedLimit_eq : pk2_5_5_5_0.seedLimit = (47754300526498 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_5_0.cutWeight 0) pk2_5_5_5_0.history pk2_5_5_5_0_seedTab pk2_5_5_5_0_seedRun]; decide +kernel
private def pk2_5_5_5_0_pointTab (i : ℕ) : Mass := ML10006.getD i (fun _ => 0)
private theorem pk2_5_5_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_5_0.cutWeight 2) i k = pk2_5_5_5_0_pointTab i k := running_eq_table_fast 25 (pk2_5_5_5_0.cutWeight 2) pk2_5_5_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_5_5_0_pointLimit_eq : pk2_5_5_5_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_5_0.cutWeight 2) (fun _ => pk2_5_5_5_0.initialMass) pk2_5_5_5_0_pointTab pk2_5_5_5_0_pointRun]; decide +kernel
theorem pk2_5_5_5_0_valid : pk2_5_5_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_5_5_0 W10000 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_5_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_5_5_0
section Prof_pk1_14_14_14_0
def pk1_14_14_14_0 : Profile := ⟨HS10005, ML10007, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_14_14_14_0_seedTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem pk1_14_14_14_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_14_0.cutWeight 0) i k = pk1_14_14_14_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_14_0.cutWeight 0) pk1_14_14_14_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_14_0_seedLimit_eq : pk1_14_14_14_0.seedLimit = 1099123435 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_14_0.cutWeight 0) pk1_14_14_14_0.history pk1_14_14_14_0_seedTab pk1_14_14_14_0_seedRun]; decide +kernel
private def pk1_14_14_14_0_pointTab (i : ℕ) : Mass := ML35.getD i (fun _ => 0)
private theorem pk1_14_14_14_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_14_0.cutWeight 2) i k = pk1_14_14_14_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_14_0.cutWeight 2) pk1_14_14_14_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_14_0_pointLimit_eq : pk1_14_14_14_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_14_0.cutWeight 2) (fun _ => pk1_14_14_14_0.initialMass) pk1_14_14_14_0_pointTab pk1_14_14_14_0_pointRun]; decide +kernel
theorem pk1_14_14_14_0_valid : pk1_14_14_14_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_14_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_14_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_14_0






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

private def quote90 (z x y q t f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![1338519965038,95737736321,16617081554,456014153]
private def vx3:Vec:=![1807852646605,105928267619,18080706584,417306554]
private def vx4:Vec:=![1084449304248,96917869424,19167021195,511242021]
private def vx5:Vec:=![1084449304249,96917869424,19167021112,511241537]
private def vx6:Vec:=![718212127114,77543387789,14326504429,532028776]
private def vx7:Vec:=![1608657345968,110083972067,21087696701,462457558]
private def rt0:Nat×Nat:=(170456489,1529432)
private def rt1:Nat×Nat:=(202924386,1260521)
private def rt2:Nat×Nat:=(146945252,1797921)
private def rt3:Nat×Nat:=(100879000,2690737)
private def rt4:Nat×Nat:=(129133709,2066143)
private def rt5:Nat×Nat:=(110987800,2433978)
private def rt6:Nat×Nat:=(108267600,2498837)
private def rt7:Nat×Nat:=(99503400,2730614)
private def rt8:Nat×Nat:=(250671290,990891)
private def rt9:Nat×Nat:=(56221375,4933340)
private def rt10:Nat×Nat:=(48510778,5738570)
private def rt11:Nat×Nat:=(57197840,4847197)
private def rt12:Nat×Nat:=(85787400,3185793)
private def rt13:Nat×Nat:=(55790989,4971309)
private def rt14:Nat×Nat:=(51066640,5445099)
private def rt15:Nat×Nat:=(86446050,3158930)
private def rt16:Nat×Nat:=(113520056,2373601)
private def rt17:Nat×Nat:=(115173309,2334183)
private def rt18:Nat×Nat:=(103864726,2604186)
private def rt19:Nat×Nat:=(46897133,5941121)
private def rt20:Nat×Nat:=(145896741,1813711)
private def rt21:Nat×Nat:=(42192205,6615745)
private def rt22:Nat×Nat:=(47119614,5912224)
private def rt23:Nat×Nat:=(96951714,2804582)
private def rt24:Nat×Nat:=(96344795,2822176)
private def rt25:Nat×Nat:=(87236519,3128345)
private def rt26:Nat×Nat:=(124513464,2154851)
private def rt27:Nat×Nat:=(111933515,2411429)
private def rt28:Nat×Nat:=(130651974,2043279)
private def rt29:Nat×Nat:=(113565841,2372510)
private def rt30:Nat×Nat:=(179136269,1457543)
private def rt31:Nat×Nat:=(137103688,1946124)
private def rt32:Nat×Nat:=(137103826,1946122)
private def rt33:Nat×Nat:=(131280914,2033808)
private def rt34:Nat×Nat:=(87458266,3120665)
private def rt35:Nat×Nat:=(113565979,2372506)
private def rt36:Nat×Nat:=(114118583,2359331)
private def rt37:Nat×Nat:=(114118721,2359327)
private def rt38:Nat×Nat:=(72982039,3770144)
private def rt39:Nat×Nat:=(113637495,2370801)
private def rt40:Nat×Nat:=(122454652,2194381)
private def rt41:Nat×Nat:=(113637633,2370798)
private def rt42:Nat×Nat:=(126889145,2109238)
private def rt43:Nat×Nat:=(95161553,2856476)
private def rt44:Nat×Nat:=(89431776,3052311)
private def rt45:Nat×Nat:=(103936890,2602094)
private def rt46:Nat×Nat:=(99404472,2733481)
private def rt47:Nat×Nat:=(52610033,5278340)
private def rt48:Nat×Nat:=(127294618,2101453)
private def rt49:Nat×Nat:=(51501169,5398149)
private def rt50:Nat×Nat:=(127225223,2102786)
private def rt51:Nat×Nat:=(44400114,6282030)
private def rt52:Nat×Nat:=(189589031,1370969)
private def rt53:Nat×Nat:=(127205141,2103171)
private def rt54:Nat×Nat:=(51419528,5406970)
private def rt55:Nat×Nat:=(151400836,1747040)
private def rt56:Nat×Nat:=(47732714,5832593)
private def rt57:Nat×Nat:=(143820806,1844972)
private def rt58:Nat×Nat:=(111933653,2411426)
private def rt59:Nat×Nat:=(112697047,2393224)
private def rt60:Nat×Nat:=(110808894,2438244)
private def rt61:Nat×Nat:=(165100183,1590599)
private def rt62:Nat×Nat:=(127107488,2105046)
private def rt63:Nat×Nat:=(66810429,4130380)
private def rt64:Nat×Nat:=(113815575,2366555)
private def rt65:Nat×Nat:=(124490274,2155297)
private def rt66:Nat×Nat:=(64210743,4303200)
private def rt67:Nat×Nat:=(161410423,1632735)
private def rt68:Nat×Nat:=(128421520,2079817)
private def rt69:Nat×Nat:=(107416810,2519122)
private def rt70:Nat×Nat:=(55404429,5005411)
private def rt71:Nat×Nat:=(86967603,3137659)
private def rt72:Nat×Nat:=(144436227,1835704)
private def rt73:Nat×Nat:=(104336375,2592569)
private def rt74:Nat×Nat:=(53815573,5160339)
private def rt75:Nat×Nat:=(107631182,2514011)
private def rt76:Nat×Nat:=(126992142,2107261)
private def rt77:Nat×Nat:=(42575870,6556766)
private def rt78:Nat×Nat:=(84830077,3224837)
private def rt79:Nat×Nat:=(123840401,2167774)
private def rt80:Nat×Nat:=(65325969,4224688)
private def rt81:Nat×Nat:=(161345153,1633480)
private def rt82:Nat×Nat:=(94698056,2869912)
private def rt83:Nat×Nat:=(94136084,2889376)
private def rt84:Nat×Nat:=(194864555,1327276)
private def rt85:Nat×Nat:=(161512265,1631572)
private def rt86:Nat×Nat:=(54817941,5062224)
private def rt87:Nat×Nat:=(126652449,2113783)
private def rt88:Nat×Nat:=(44628313,6249728)
private def rt89:Nat×Nat:=(85632847,3192096)
private def rt90:Nat×Nat:=(57747492,4798706)
private def rt91:Nat×Nat:=(62434994,4428213)
private def rt92:Nat×Nat:=(126860829,2109782)
private def rt93:Nat×Nat:=(53709078,5170763)
private def rt94:Nat×Nat:=(44277046,6299450)
private def rt95:Nat×Nat:=(85495456,3197699)
private def rt96:Nat×Nat:=(58743076,4714243)
private def rt97:Nat×Nat:=(106892231,2531630)
private def rt98:Nat×Nat:=(162196031,1623763)
private def rt99:Nat×Nat:=(44175398,6313839)
private def rt100:Nat×Nat:=(85455699,3199321)
private def rt101:Nat×Nat:=(48639013,5723347)
private def rt102:Nat×Nat:=(206802805,1238619)
private def rt103:Nat×Nat:=(98974225,2745953)
private def rt104:Nat×Nat:=(52506195,5289559)
private def rt105:Nat×Nat:=(242387251,1037672)
private def rt106:Nat×Nat:=(62258214,4440658)
private def rt107:Nat×Nat:=(60496322,4575634)
private def rt108:Nat×Nat:=(120427683,2233298)
private def rt109:Nat×Nat:=(126093585,2124513)
private def rt110:Nat×Nat:=(72968311,3770893)
private def rt111:Nat×Nat:=(97106294,2800101)
private def rt112:Nat×Nat:=(59909660,4622015)
private def rt113:Nat×Nat:=(48819381,5701934)
private def rt114:Nat×Nat:=(56195681,4935607)
private def rt115:Nat×Nat:=(138251268,1928843)
private def rt116:Nat×Nat:=(57022588,4862657)
private def rt117:Nat×Nat:=(114838128,2342174)
private def rt118:Nat×Nat:=(118853219,2263528)
private def rt119:Nat×Nat:=(67259140,4102450)
private def rt120:Nat×Nat:=(95743033,2839620)
private def rt121:Nat×Nat:=(56809713,4881437)
private def rt122:Nat×Nat:=(148187903,1783731)
private def rt123:Nat×Nat:=(48670605,5719596)
private def rt124:Nat×Nat:=(83184534,3291949)
private def rt125:Nat×Nat:=(120172456,2238199)
private def rt126:Nat×Nat:=(173113598,1507425)
private def rt127:Nat×Nat:=(112697185,2393221)
private def rt128:Nat×Nat:=(159090413,1659228)
private def rt129:Nat×Nat:=(109163317,2477480)
private def rt130:Nat×Nat:=(191000869,1359276)
private def rt131:Nat×Nat:=(181062026,1441593)
private def rt132:Nat×Nat:=(143858963,1844397)
private def rt133:Nat×Nat:=(151041366,1751145)
private def rt134:Nat×Nat:=(75402597,3642595)
private def rt135:Nat×Nat:=(155172704,1703967)
private def rt136:Nat×Nat:=(129439579,2061537)
private def rt137:Nat×Nat:=(111101811,2431260)
private def rt138:Nat×Nat:=(327800896,719879)
private def rt139:Nat×Nat:=(209521480,1223267)
private def rt140:Nat×Nat:=(201781705,1269985)
private def rt141:Nat×Nat:=(97530162,2787814)
private def rt142:Nat×Nat:=(43681091,6386865)
private def rt143:Nat×Nat:=(85262361,3207206)
private def rt144:Nat×Nat:=(43097224,6476620)
private def rt145:Nat×Nat:=(85033994,3216520)
private def rt146:Nat×Nat:=(84682035,3230874)
private def rt147:Nat×Nat:=(179883196,1451357)
private def rt148:Nat×Nat:=(236417902,1071381)
private def rt149:Nat×Nat:=(76676323,3582175)
private def rt150:Nat×Nat:=(176812282,1476791)
private def rt151:Nat×Nat:=(162464168,1620701)
private def rt152:Nat×Nat:=(112498308,2397963)
private def rt153:Nat×Nat:=(93425685,2913981)
private def rt154:Nat×Nat:=(156936272,1683828)
private def rt155:Nat×Nat:=(132691560,2012565)
private def rt156:Nat×Nat:=(111452771,2422892)
private def rt157:Nat×Nat:=(48187954,5776893)
private def rt158:Nat×Nat:=(152563013,1733769)
private def rt159:Nat×Nat:=(182263437,1431643)
private def rt160:Nat×Nat:=(187979436,1384301)
private def rt161:Nat×Nat:=(168589303,1550755)
private def rt162:Nat×Nat:=(145291105,1822831)
private def rt163:Nat×Nat:=(150986500,1751772)
private def rt164:Nat×Nat:=(134918620,1979029)
private def rt165:Nat×Nat:=(143504810,1849730)
private def rt166:Nat×Nat:=(134918758,1979026)
private def rt167:Nat×Nat:=(56837733,4878965)
private def rt168:Nat×Nat:=(109649291,2465893)
private def rt169:Nat×Nat:=(125561559,2134728)
private def rt170:Nat×Nat:=(174436514,1496468)
private def rt171:Nat×Nat:=(123881067,2166993)

namespace pk1_12_12_12_0_v
private def lg : Ledger := ⟨vx1,![1023401594640,52743908790,5042928470,238720898],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,125424859],
vx0,
![0,11231967498,6743179903,0],
vx0,
![0,85855182020,0,0],
![0,0,0,1676934314],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2521094083393,746273856293,57628641622,759209238],
![16907999857001,0,60015306022,0],
vx0,
![16895575865799,595125752547,173314,0],
![24369135476202,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![635935335965,51513250086,12004901819,249721133]
    | 3 => ![585363808968,51513487353,11046669467,249721464]
    | 4 => ![585363812012,51513487353,11046669467,249721464]
    | 5 => ![2105468503182,105928267619,18080706584,417306554]
    | 7 => vx3
    | 9 => ![1807852646605,105928267619,18319255067,417306554]
    | 10 => vx3
    | 12 => ![1807852646605,107291974210,20353630809,417306554]
    | 13 => vx3
    | 15 => ![2462647867607,105928267619,18080706584,417306554]
    | 16 => ![2890651035657,146478882164,48314443103,329999969]
    | 17 => ![1866603067606,105928267619,18080706584,417306554]
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt8,rt1,rt0,rt1,rt2,rt0,(116765907,2303605),rt2,rt0,(121382672,2214963),rt0,(226580987,1126931),rt1,rt2,rt2,(172398586,1513347),rt0,rt0,(62607874,4416042),rt144,rt145,(160175417,1646838),rt59,rt76] [rt24,rt24,rt24,rt24,rt24,rt24,(89725363,3042143),(89725363,3042143),(99373379,2734383),(99373379,2734383),(125215784,2141367),rt86,rt86,rt86,(125215784,2141367),rt86,rt86,rt86,(125215784,2141367),rt86,rt2,rt59,rt59,rt59,rt76],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt8,rt8,rt1,rt0,(247532228,1008618),(184937837,1409492),rt0,(110202672,2452698),rt0,rt0,(116493732,2308830),rt2,(217454965,1178466),rt1,rt0,rt1,(165454874,1586549),rt0,rt1,(60086210,4608057),rt77,rt78,(159090217,1659231),rt27,rt42] [rt24,rt24,rt24,rt24,rt24,rt24,rt146,rt146,rt24,rt24,rt125,rt47,rt47,rt47,rt125,rt47,rt47,rt47,rt125,rt47,rt0,rt27,rt27,rt27,rt42],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt8,rt0,rt2,rt1,rt2,(184937837,1409492),rt1,(110202672,2452698),rt0,rt2,(116493732,2308830),rt4,rt1,rt0,rt0,rt0,(165454874,1586549),(186501901,1396538),rt4,(60086210,4608057),rt77,rt78,(159090217,1659231),rt27,rt42] [rt24,rt24,rt24,rt24,rt24,rt24,rt146,rt146,rt24,rt24,rt125,rt47,rt47,rt47,rt125,rt47,rt47,rt47,rt125,rt47,rt0,rt27,rt27,rt27,rt42],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt1,rt2,rt1,rt2,rt2,rt0,rt0,rt79,rt2,rt1,rt87,rt0,rt1,rt1,rt0,rt4,rt147,rt2,rt2,rt80,(47696520,5837294),(86832912,3143152),rt81,rt16,(127900760,2089815)] [rt6,rt6,rt6,rt6,rt6,rt6,rt43,rt43,(126091058,2124562),(126091058,2124562),rt28,rt11,rt11,rt11,rt4,rt11,rt11,rt11,rt4,rt11,rt0,rt16,rt16,rt16,(127900760,2089815)],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt4,rt0,rt0,rt0,rt1,rt1,rt0,rt79,rt0,rt0,rt87,rt0,rt1,rt1,rt0,rt2,rt147,rt1,rt0,rt80,rt88,rt89,rt81,rt16,rt48] [rt6,rt6,rt6,rt6,rt6,rt6,rt43,rt43,rt6,rt6,rt28,rt11,rt11,rt11,rt28,rt11,rt11,rt11,rt28,rt11,rt2,rt16,rt16,rt16,rt48],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt1,rt2,rt0,rt0,rt0,rt1,rt0,(125474297,2136403),rt2,rt0,(127869534,2090415),rt0,(238689796,1058551),rt2,rt2,rt2,(181611811,1437040),rt0,rt4,(65953730,4183703),rt88,rt89,(161615310,1630395),rt16,rt48] [rt6,rt6,rt6,rt6,rt6,rt6,(96417073,2820081),(96417073,2820081),rt6,rt6,(131907494,2024373),rt90,rt90,rt90,(131907494,2024373),rt90,rt90,rt90,rt4,rt90,rt0,(113710134,2369069),(113710134,2369069),rt16,rt48],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt1,rt0,rt0,rt2,rt2,rt0,rt0,rt79,rt0,rt2,rt87,rt4,rt1,rt0,rt0,rt0,rt4,rt0,rt1,rt80,rt88,rt89,rt81,rt16,rt48] [rt6,rt6,rt6,rt6,rt6,rt6,rt43,rt43,rt6,rt6,rt28,rt11,rt11,rt11,rt4,rt11,rt11,rt11,rt28,rt11,rt2,rt16,rt16,rt16,rt48],
quote90 12055 107291193391 4147242780 186730486 1394645 0 0 [rt17,rt4,rt45,rt0,rt0,rt1,rt2,(139408377,1911418),rt0,rt17,rt45,rt0,rt2,rt0,rt2,rt0,rt45,rt4,rt17,(71307350,3861562),rt88,rt89,rt2,rt16,rt48] [rt6,rt6,rt6,rt6,rt6,rt6,(107124314,2526096),(107124314,2526096),rt6,rt6,(142614734,1863134),rt91,rt91,rt91,(142614734,1863134),rt91,rt91,rt91,(142614734,1863134),rt91,rt0,(115331151,2331152),(115331151,2331152),rt16,rt48],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt1,rt2,rt0,rt0,rt0,rt8,rt79,rt0,rt2,rt87,rt0,rt148,rt0,rt0,rt2,rt2,rt1,rt2,rt80,rt88,rt89,rt81,rt16,rt48] [rt6,rt6,rt6,rt6,rt6,rt6,rt43,rt43,rt6,rt6,rt28,rt11,rt11,rt11,rt28,rt11,rt11,rt11,rt28,rt11,rt0,rt16,rt16,rt16,rt48],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt8,rt1,rt1,rt2,rt0,rt2,rt1,rt79,rt1,rt4,rt87,rt0,rt148,rt1,rt0,rt0,rt0,rt0,rt2,rt80,(51378782,5411373),(88273151,3092441),rt81,rt16,(128628213,2075848)] [rt6,rt6,rt6,rt6,rt6,rt6,rt43,rt43,rt2,rt2,rt28,rt11,rt11,rt11,rt28,rt11,rt11,rt11,rt28,rt11,rt0,rt16,rt16,rt16,(128628213,2075848)],
quote90 0 146478088293 0 250671290 990891 0 0 [rt2,rt0,rt17,rt0,rt2,rt1,rt0,rt8,rt0,rt2,rt0,rt8,rt2,rt4,rt0,rt1,rt2,rt2,rt0,(144888435,1828895),(55791184,4971291),(89998970,3032666),(195584945,1321309),(116743534,2304034),(129499910,2060628)] [rt126,rt126,rt126,rt126,rt126,rt0,(196355161,1314930),(196355161,1314930),rt0,rt126,rt2,rt92,rt92,rt92,rt0,rt92,rt92,rt92,rt0,rt92,rt1,(137271179,1943602),(137271179,1943602),(116743534,2304034),(129499910,2060628)],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt2,rt2,rt1,rt1,rt0,rt1,rt1,rt79,rt2,rt0,rt87,rt0,rt148,rt4,rt0,rt4,rt2,rt2,(245780995,1018507),rt80,(45233989,6163992),(85869745,3182434),rt81,rt16,(127414272,2099156)] [rt6,rt6,rt6,rt6,rt6,rt6,rt43,rt43,(111786018,2414946),(111786018,2414946),rt28,rt11,rt11,rt11,rt28,rt11,rt11,rt11,rt4,rt11,rt4,rt16,rt16,rt16,(127414272,2099156)],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt2,rt2,rt0,rt0,rt0,rt0,rt79,rt4,rt1,rt87,rt1,rt148,rt1,rt0,rt0,rt147,rt0,rt0,rt80,rt88,rt89,rt81,rt16,rt48] [rt6,rt6,rt6,rt6,rt6,rt6,rt43,rt43,rt6,rt6,rt28,rt11,rt11,rt11,rt28,rt11,rt11,rt11,rt28,rt11,rt0,rt16,rt16,rt16,rt48],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt17,rt2,rt2,rt4,rt4,rt0,rt0,rt79,rt2,rt1,rt17,rt2,rt17,rt0,rt1,rt0,rt147,rt0,rt0,rt80,rt88,rt89,rt81,rt16,rt48] [rt6,rt6,rt6,rt6,rt6,rt6,rt43,rt43,rt6,rt6,rt28,rt11,rt11,rt11,rt28,rt11,rt11,rt11,rt28,rt11,(189982729,1367709),rt16,rt16,rt16,rt48]]
private theorem success : checkAll pk1_12_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_12_12_12_0 lg mn ≤ 104707433518448237 := by decide +kernel
theorem cert : Cert pk1_12_12_12_0 vx1 104707433518448237 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_12_12_12_0 104707433518448237 ≤ 107931352931581693 := by decide +kernel
end pk1_12_12_12_0_v
namespace pk1_14_12_12_0_v
private def lg : Ledger := ⟨vx1,![588141858073,42300503528,3521843132,272713145],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,158179729],
vx0,
![0,15199638531,7783018416,0],
vx0,
vx0,
![0,93352138247,0,1662184551],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2956353819960,474598703922,118125367783,0],
![16907999857001,270653930373,0,701123194],
![16945028558206,0,0,4133],
![0,361068772691,0,0],
![24319682783795,223613574594,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx2
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901819,249721230]
    | 3 => ![585363811289,51513487353,11046669221,249721240]
    | 4 => ![585363811289,51513487353,11046669221,249721240]
    | 5 => ![1582229779038,95737736321,16617081554,456014153]
    | 7 => vx2
    | 9 => vx2
    | 10 => vx2
    | 12 => ![1338519965038,95737736321,17742282014,456014153]
    | 13 => vx2
    | 15 => ![1963380459039,95737736321,16617081554,456014153]
    | 16 => ![2435646487083,150491387080,38608233269,367945783]
    | 17 => ![1472091219039,95737736321,16617081554,456014153]
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt1,rt0,rt2,rt0,rt2,(106347514,2544617),rt2,rt0,(118927331,2262105),rt1,(199816677,1286260),rt2,rt2,rt0,rt4,(141905514,1873814),rt0,(61341435,4508820),rt144,rt145,(160175614,1646836),rt59,rt76] [rt25,rt25,rt25,rt25,rt25,rt25,(81719651,3351693),(81719651,3351693),(90995908,2998137),(90995908,2998137),(113867624,2365314),rt93,rt93,rt93,(113867624,2365314),rt93,rt93,rt93,(113867624,2365314),rt93,(183464881,1421692),rt127,rt127,rt59,rt76],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,(264881988,940959),rt1,rt2,rt0,(167454098,1563718),rt1,(99784279,2722471),rt4,rt0,(114038391,2361243),rt0,(191561486,1354633),rt0,rt0,rt0,(161967578,1626372),(136042854,1962099),rt2,(58819771,4708180),rt77,rt78,rt128,rt27,rt42] [rt25,rt25,rt25,rt25,rt25,rt25,rt149,rt149,rt25,rt25,rt129,rt49,rt49,rt49,rt129,rt49,rt49,rt49,rt129,rt49,rt0,rt58,rt58,rt27,rt42],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt8,rt2,rt8,rt0,rt2,(167454098,1563718),rt0,(99784279,2722471),rt0,rt2,(114038391,2361243),rt0,(191561486,1354633),rt8,rt0,rt0,(161967578,1626372),rt4,rt0,(58819771,4708180),rt77,rt78,rt128,rt27,rt42] [rt25,rt25,rt25,rt25,rt25,rt25,rt149,rt149,rt25,rt25,rt129,rt49,rt49,rt49,rt129,rt49,rt49,rt49,rt129,rt49,rt0,rt58,rt58,rt27,rt42],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt1,rt0,rt0,rt4,rt130,rt1,rt64,rt0,rt0,rt65,rt0,(232381844,1094173),rt2,rt1,rt2,rt150,rt0,rt0,rt66,(46789520,5955098),(86478158,3157621),rt67,rt29,(127721577,2093256)] [rt7,rt7,rt7,rt7,rt7,rt7,rt34,rt34,(117620405,2287198),(117620405,2287198),rt68,rt9,rt9,rt9,rt68,rt9,rt9,rt9,rt68,rt9,rt0,rt35,rt35,rt29,(127721577,2093256)],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt2,rt0,rt0,rt130,rt0,rt64,rt1,rt2,rt65,rt0,(218498163,1172575),rt17,rt0,rt1,rt150,rt135,rt0,rt66,rt94,rt95,rt67,rt29,rt50] [rt7,rt7,rt7,rt7,rt7,rt7,rt34,rt34,rt7,rt7,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,(188487385,1380094),rt35,rt35,rt29,rt50],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt2,rt0,rt2,rt4,rt0,rt0,rt64,rt1,rt0,rt65,rt0,rt1,rt0,rt0,rt0,rt150,rt135,rt4,rt66,rt94,rt95,rt67,rt29,rt50] [rt7,rt7,rt7,rt7,rt7,rt7,rt34,rt34,rt7,rt7,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt2,rt35,rt35,rt29,rt50],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt4,rt0,rt0,rt1,rt130,rt0,rt64,rt1,rt1,rt65,rt0,rt1,rt0,rt2,rt1,rt2,rt135,rt0,rt66,rt94,rt95,rt67,rt29,rt50] [rt7,rt7,rt7,rt7,rt7,rt7,rt34,rt34,rt7,rt7,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt0,rt35,rt35,rt29,rt50],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt17,rt17,rt82,rt2,rt2,rt82,rt2,(121522427,2212279),rt2,rt2,rt4,rt1,rt4,rt2,rt2,rt2,rt4,rt4,rt17,(67171797,4107887),rt94,rt95,(162684716,1618183),rt29,rt50] [rt7,rt7,rt7,rt7,rt7,rt7,(93380373,2915550),(93380373,2915550),rt7,rt7,rt26,rt96,rt96,rt96,rt26,rt96,rt96,rt96,rt26,rt96,(188487385,1380094),(114462553,2351129),(114462553,2351129),rt29,rt50],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt2,rt2,rt2,rt1,rt130,rt0,rt64,rt1,rt1,rt65,rt4,(218498163,1172575),rt0,rt0,rt1,rt4,rt135,rt0,rt66,rt94,rt95,rt67,rt29,rt50] [rt7,rt7,rt7,rt7,rt7,rt7,rt34,rt34,rt7,rt7,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt2,rt35,rt35,rt29,rt50],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt0,rt2,rt0,rt2,rt0,rt1,rt64,rt1,rt4,rt65,rt1,rt1,rt0,rt1,rt0,rt4,rt0,rt0,rt66,(50718908,5482670),(88015056,3101380),rt67,rt29,(128497851,2078351)] [rt7,rt7,rt7,rt7,rt7,rt7,rt34,rt34,(145954531,1812841),(145954531,1812841),rt68,rt9,rt9,rt9,rt68,rt9,rt9,rt9,rt68,rt9,rt4,rt35,rt35,rt29,(128497851,2078351)],
quote90 0 150490601387 0 250671290 990891 0 0 [rt0,rt2,rt2,rt0,rt1,rt8,rt0,rt8,rt0,rt2,rt0,rt2,rt2,rt2,rt2,rt0,rt2,rt1,rt2,(122082194,2201532),(55587630,4989249),(89919354,3035424),(186315465,1398082),(116831974,2302336),(129459696,2061234)] [rt131,rt131,rt131,rt131,rt131,rt131,(203201169,1258958),rt1,rt0,rt0,rt2,rt97,rt97,rt97,rt1,rt97,rt97,rt97,rt0,rt97,rt1,(131088809,2036701),(131088809,2036701),(116831974,2302336),(129459696,2061234)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt4,rt0,rt0,rt2,rt4,rt130,rt2,rt64,rt4,rt2,rt65,rt1,(232381844,1094173),rt2,rt2,rt1,rt0,rt0,rt1,rt66,(45654071,6104528),(86034051,3175733),rt67,rt29,(127497262,2097562)] [rt7,rt7,rt7,rt7,rt7,rt7,rt34,rt34,(109432885,2471052),(109432885,2471052),rt68,rt9,rt9,rt9,rt68,rt9,rt9,rt9,rt68,rt9,rt4,rt35,rt35,rt29,(127497262,2097562)],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt0,rt0,rt0,rt130,rt0,rt64,rt0,rt1,rt65,rt1,rt1,rt1,rt1,rt0,rt150,rt2,rt0,rt66,rt94,rt95,rt67,rt29,rt50] [rt7,rt7,rt7,rt7,rt7,rt7,rt34,rt34,rt7,rt7,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt0,rt35,rt35,rt29,rt50],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt4,rt4,rt0,rt4,rt2,rt0,rt64,rt2,rt1,rt65,rt1,rt4,rt2,rt0,rt0,rt0,rt135,rt2,rt66,rt94,rt95,rt67,rt29,rt50] [rt7,rt7,rt7,rt7,rt7,rt7,rt34,rt34,rt7,rt7,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt0,rt35,rt35,rt29,rt50]]
private theorem success : checkAll pk1_14_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_12_12_0 lg mn ≤ 93397540752292051 := by decide +kernel
theorem cert : Cert pk1_14_12_12_0 vx1 93397540752292051 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_12_12_0 93397540752292051 ≤ 96476171726619675 := by decide +kernel
end pk1_14_12_12_0_v
namespace pk2_13_13_13_0_v
private def lg : Ledger := ⟨vx1,![343931239283,40709889848,5378091280,350476357],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![32096558840,4100793499,1886679773,0],
vx0,
vx0,
![0,119440618206,0,2271037592],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,65652704684,178686502],
![16907999857001,270653930373,56512753594,0],
![17140560037766,0,0,0],
![0,583091733605,0,0],
![24124151304235,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1084449304248,96917869424,19167021099,511242021]
  | some i => match i.val with
    | 1 => ![635935335964,51513246026,12004901819,249721207]
    | 3 => ![585363813149,51513487353,11046669243,249721356]
    | 4 => ![585363813149,51513487353,11046669243,249721356]
    | 5 => ![1323144806247,96917869424,19167021195,511242021]
    | 7 => vx4
    | 9 => vx4
    | 10 => vx4
    | 12 => ![1084449304248,96917869424,19167021099,511242021]
    | 13 => vx4
    | 15 => ![1836142588247,96917872789,19222675278,511240894]
    | 16 => ![2223130164500,152700245494,41068157612,423413356]
    | 17 => ![1351720515247,96917869424,19167021195,511242021]
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt2,rt1,rt0,(171305305,1522402),rt0,(119061543,2259528),rt1,(218973506,1169891),(98314625,2765074),rt1,(165191463,1589557),rt0,rt2,rt2,(139635272,1908001),(117315430,2293054),(189081260,1375175),(50709618,5483674),rt144,rt145,(160175614,1646836),rt59,rt76] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt83,rt83,rt83,rt51,rt51,rt51,rt83,rt51,rt51,rt51,rt83,rt51,rt0,rt127,rt127,rt59,rt76],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt8,rt8,rt1,rt0,rt8,rt151,rt1,rt152,rt1,rt0,rt153,rt0,rt154,rt1,rt2,rt2,rt155,rt156,(179632213,1453435),rt157,rt77,rt78,rt128,rt27,rt42] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt44,rt44,rt44,rt21,rt21,rt21,rt44,rt21,rt21,rt21,rt44,rt21,rt0,rt58,rt58,rt27,rt42],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt2,rt1,rt0,rt1,rt151,rt1,rt152,rt0,rt0,rt153,rt0,rt154,rt2,rt2,rt4,rt155,rt156,(179632213,1453435),rt157,rt77,rt78,rt128,rt27,rt42] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt44,rt44,rt44,rt21,rt21,rt21,rt44,rt21,rt21,rt21,rt44,rt21,rt0,rt58,rt58,rt27,rt42],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt0,rt2,rt0,rt0,rt0,rt1,rt1,rt33,rt0,rt1,rt69,rt4,(200511376,1280507),rt2,rt0,rt0,rt158,(157111190,1681830),rt0,rt70,(46636174,5975015),(86418180,3160067),rt98,rt36,(127691283,2093837)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt60,rt60,rt60,rt10,rt10,rt10,rt60,rt10,rt10,rt10,rt60,rt10,rt0,rt37,rt37,rt36,(127691283,2093837)],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt0,rt2,rt2,rt2,rt2,rt52,rt0,rt33,rt2,rt0,rt69,rt0,rt159,rt2,rt160,rt4,rt158,rt136,rt2,rt70,rt99,rt100,rt98,rt36,rt53] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt10,rt10,rt10,rt18,rt10,rt10,rt10,rt18,rt10,rt0,rt37,rt37,rt36,rt53],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt0,rt2,rt0,rt2,rt2,rt52,rt8,rt33,rt0,rt0,rt69,rt2,rt159,rt1,rt160,rt2,rt158,rt136,rt0,rt70,rt99,rt100,rt98,rt36,rt53] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt10,rt10,rt10,rt18,rt10,rt10,rt10,rt18,rt10,(188054669,1383677),rt37,rt37,rt36,rt53],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt1,rt1,rt0,rt4,rt52,rt0,rt33,rt2,rt0,rt69,rt1,rt159,rt2,rt0,rt2,rt2,rt136,rt1,rt70,rt99,rt100,rt98,rt36,rt53] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt10,rt10,rt10,rt18,rt10,rt10,rt10,rt18,rt10,(188054669,1383677),rt37,rt37,rt36,rt53],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt71,rt2,rt4,rt4,rt4,rt52,rt2,rt33,rt1,rt2,rt69,rt2,rt17,rt1,rt17,rt0,rt4,rt82,rt17,rt70,rt99,rt100,rt2,rt36,rt53] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt10,rt10,rt10,rt18,rt10,rt10,rt10,rt18,rt10,rt0,rt37,rt37,rt36,rt53],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt2,rt0,rt2,rt0,rt52,rt8,rt33,rt1,(239246554,1055407),rt69,rt1,rt159,rt1,rt0,rt1,rt2,rt136,rt1,rt70,rt99,rt100,rt98,rt36,rt53] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt10,rt10,rt10,rt18,rt10,rt10,rt10,rt18,rt10,(188054669,1383677),rt37,rt37,rt36,rt53],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt2,rt0,rt1,rt2,rt0,(220950223,1158728),rt0,(131662108,2028068),rt0,rt0,(107700760,2512352),rt1,(201041417,1276117),rt2,rt2,rt1,(152966305,1729163),rt0,rt0,(55550888,4992490),(51924813,5352376),(88486720,3085044),(162259059,1623044),(114162929,2358273),(128736085,2073777)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt137,rt137,rt137,rt101,rt101,rt101,rt137,rt101,rt101,rt101,rt137,rt101,rt0,(114163067,2358270),(114163067,2358270),(114162929,2358273),(128736085,2073777)],
quote90 0 152699463548 0 250671290 990891 0 0 [rt0,rt4,rt0,rt4,rt2,rt8,rt0,rt1,rt0,rt2,rt0,rt2,rt8,rt0,rt0,rt1,rt2,rt0,rt4,(113038999,2385071),(55914376,4960423),(90047154,3030998),(186999130,1392420),(117508422,2289348),(129524247,2060262)] [rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt0,rt0,rt0,rt0,rt103,rt103,rt103,rt1,rt103,rt103,rt103,rt0,rt103,rt2,(131569826,2029457),(131569826,2029457),(117508422,2289348),(129524247,2060262)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt0,rt0,rt1,rt0,rt1,rt0,rt33,rt1,rt0,rt69,rt4,(200511376,1280507),rt0,rt0,rt0,rt158,rt2,rt0,rt70,(46930771,5936752),(86533405,3155367),rt98,rt36,(127749482,2092720)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt60,rt60,rt60,rt10,rt10,rt10,rt60,rt10,rt10,rt10,rt60,rt10,(199784291,1286528),rt37,rt37,rt36,(127749482,2092720)],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt0,rt2,rt0,rt1,rt52,rt8,rt33,rt1,rt0,rt69,rt1,rt0,rt1,rt160,rt0,rt2,rt136,rt0,rt70,rt99,rt100,rt98,rt36,rt53] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt10,rt10,rt10,rt18,rt10,rt10,rt10,rt18,rt10,rt4,rt37,rt37,rt36,rt53],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt17,rt17,rt45,rt2,rt2,rt52,rt1,rt33,rt0,rt0,rt69,rt0,rt17,rt1,rt160,rt0,rt4,rt4,rt0,rt70,rt99,rt100,rt4,rt36,rt53] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt10,rt10,rt10,rt18,rt10,rt10,rt10,rt18,rt10,rt2,rt37,rt37,rt36,rt53]]
private theorem success : checkAll pk2_13_13_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_13_0 lg mn ≤ 86361825621629256 := by decide +kernel
theorem cert : Cert pk2_13_13_13_0 vx1 86361825621629256 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_13_0 86361825621629256 ≤ 89195800312696099 := by decide +kernel
end pk2_13_13_13_0_v
namespace pk2_5_5_1_0_v
private def lg : Ledger := ⟨vx1,![819854348243,54481825271,7374171184,283150308],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![987743905315,224871991308,23427418149,0],
![0,0,721413669,0],
vx0,
![0,0,0,1813755457],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,139771001780,0],
vx0,
![3271742198476,609916175991,0,0],
![23997922259001,0,0,0],
vx0,
![19142108896460,603698591058,0,0],
![25329636574541,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1608657345968,110083972067,21087697115,462457558]
  | some i => match i.val with
    | 1 => ![635935335964,51513266662,12004901505,249721136]
    | 3 => ![585363813338,51513266662,11046669174,249721190]
    | 4 => ![585363813338,51513266662,11046669174,249721190]
    | 5 => ![1909629010958,110083972067,21087697115,462457558]
    | 7 => ![1608657345968,110083972067,21087696746,462457558]
    | 9 => vx7
    | 10 => ![1608657345968,110083972067,21087697115,462457558]
    | 12 => ![1608657345968,110083972067,22247152440,462457558]
    | 13 => vx7
    | 15 => ![2408055398541,110083972067,21087697115,462457558]
    | 16 => ![3531389074207,155041028212,38555648578,375635403]
    | 17 => ![1800332005208,110083972067,21087697115,462457558]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt0,rt4,(222747895,1148576),rt1,(132733323,2011937),rt1,rt8,rt4,rt2,rt0,rt2,rt1,rt2,rt2,rt2,rt0,(142148537,1870154),(58920366,4700227),(119811281,2245133),(207586458,1234194),(145441655,1820564),(151089497,1750596)] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt161,rt161,rt161,rt104,rt104,rt104,rt161,rt104,rt104,rt104,rt4,rt104,(122808791,2187581),rt132,rt132,(145441655,1820564),(151089497,1750596)],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt8,rt1,rt1,rt0,rt0,(211733730,1210774),rt1,(126170088,2123044),rt1,rt8,rt2,rt2,rt1,rt2,rt0,rt1,rt1,rt1,rt1,(139206634,1914456),(58399012,4741445),(119607364,2249049),(206501257,1240322),rt162,rt163] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt61,rt61,rt61,rt54,rt54,rt54,rt61,rt54,rt54,rt54,rt61,rt54,(121722124,2208445),rt132,rt132,rt162,rt163],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt2,rt0,rt1,rt2,rt1,rt8,(126170088,2123044),rt2,rt8,rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt1,rt0,(139206634,1914456),(58399012,4741445),(119607364,2249049),(206501257,1240322),rt162,rt163] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt61,rt61,rt61,rt54,rt54,rt54,rt61,rt54,rt54,rt54,rt61,rt54,(121722124,2208445),rt132,rt132,rt162,rt163],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt0,rt0,rt0,rt1,rt8,rt105,rt0,rt72,rt0,rt2,rt1,rt2,rt0,rt0,rt4,rt1,rt138,rt4,rt8,(168549900,1551205),(63599123,4346258),(121641278,2209997),rt139,(146792730,1800218),(152013813,1740040)] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,(199901530,1285557),rt2,rt106,rt106,rt106,rt0,rt106,rt106,rt106,rt2,rt106,(132560809,2014534),rt20,rt20,(146792730,1800218),(152013813,1740040)],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt0,rt1,rt2,rt8,rt105,rt0,rt72,rt0,rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt138,rt0,rt0,rt133,rt107,rt108,rt1,rt20,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt30,rt30,rt2,rt13,rt13,rt13,rt30,rt13,rt13,rt13,rt30,rt13,rt109,rt20,rt20,rt20,rt55],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt0,rt0,rt2,rt1,rt0,rt105,rt0,rt72,rt0,rt1,rt1,rt2,rt0,rt0,rt2,rt2,rt0,rt4,rt1,rt133,rt107,rt108,rt1,rt20,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt30,rt30,rt30,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt109,rt20,rt20,rt20,rt55],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt0,rt1,rt2,rt1,rt1,rt105,rt8,rt72,rt1,rt1,rt1,rt0,rt2,rt4,rt8,rt2,rt1,rt1,rt0,rt133,rt107,rt108,rt139,rt20,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt30,rt30,rt30,rt13,rt13,rt13,rt30,rt13,rt13,rt13,rt4,rt13,rt109,rt20,rt20,rt20,rt55],
quote90 12055 110083071808 4015984393 202924386 1260521 0 0 [rt17,rt4,rt4,rt2,rt4,rt0,rt17,(152377705,1735885),rt0,rt4,rt2,rt2,rt45,rt0,rt45,rt2,rt17,rt2,rt2,rt45,rt107,rt108,rt1,rt20,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt2,rt13,rt13,rt13,rt71,rt13,rt13,rt13,rt4,rt13,rt109,rt20,rt20,rt20,rt55],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt4,rt2,rt0,rt4,rt2,rt105,rt8,rt72,rt2,rt8,rt0,rt4,rt2,rt0,rt138,rt0,rt2,rt0,rt1,rt133,rt107,rt108,rt1,rt20,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt30,rt30,rt30,rt13,rt13,rt13,rt30,rt13,rt13,rt13,rt2,rt13,rt109,rt20,rt20,rt20,rt55],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt0,rt2,rt1,rt0,rt0,rt105,rt0,rt72,rt2,rt1,rt1,rt1,rt1,rt2,rt8,rt2,rt0,rt0,rt1,(197545042,1305075),(68737540,4010430),(123651062,2171410),rt139,(147416090,1792545),(153028938,1728448)] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,(234290001,1083397),(234290001,1083397),(234290001,1083397),rt110,rt110,rt110,rt0,rt110,rt110,rt110,rt1,rt110,(143270906,1853253),rt20,rt20,(147416090,1792545),(153028938,1728448)],
quote90 0 155040241478 0 250671290 990891 0 0 [rt0,rt0,rt8,rt8,rt0,rt1,rt2,(264079730,943778),rt1,rt8,rt0,rt0,rt1,rt1,rt8,rt1,rt1,rt0,rt0,rt8,(80318298,3409417),(128180633,2084442),(229303984,1111554),(151620689,1744530),(155316787,1702322)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt8,rt8,rt8,rt111,rt111,rt111,rt8,rt111,rt111,rt111,rt0,rt111,(167408890,1564234),(161334915,1633597),(161334915,1633597),(151620689,1744530),(155316787,1702322)],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt8,rt1,rt0,rt4,rt17,rt105,rt2,rt72,rt0,rt1,rt1,rt0,rt4,rt2,rt1,rt2,rt0,rt2,rt0,(162191728,1623812),(62472350,4425583),(121200565,2218459),rt139,(146467354,1805118),(151791212,1742582)] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt2,rt0,rt112,rt112,rt112,(192360688,1348013),rt112,rt112,rt112,rt4,rt112,(130212256,2049901),rt20,rt20,(146467354,1805118),(151791212,1742582)],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt0,rt0,rt0,rt8,rt1,rt8,rt72,rt2,rt8,rt0,rt4,rt0,rt0,rt1,rt2,rt0,rt1,rt2,rt133,rt107,rt108,rt1,rt20,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt30,rt30,rt30,rt13,rt13,rt13,rt30,rt13,rt13,rt13,rt30,rt13,rt109,rt20,rt20,rt20,rt55],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt82,rt45,rt17,rt2,rt8,rt1,rt0,rt72,rt1,rt1,rt4,rt1,rt2,rt0,rt1,rt1,rt0,rt0,rt0,rt133,rt107,rt108,rt139,rt20,rt55] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt2,rt2,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt109,rt20,rt20,rt20,rt55]]
private theorem success : checkAll pk2_5_5_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_5_5_1_0 lg mn ≤ 109549979945504855 := by decide +kernel
theorem cert : Cert pk2_5_5_1_0 vx1 109549979945504855 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_5_5_1_0 109549979945504855 ≤ 112383954636571698 := by decide +kernel
end pk2_5_5_1_0_v
namespace pk2_5_5_5_0_v
private def lg : Ledger := ⟨vx1,![343931239283,40709889848,5378091280,350476357],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1252142113573,58098501734,22130883868,0],
![39947941754,0,1217541413,0],
![0,194671687874,0,0],
![0,0,0,1931149793],
vx0,
vx0,
![0,0,129550019545,0],
vx0,
vx0,
vx0,
vx0,
vx0,
![3154651813424,920844445243,0,0],
![22948664819000,0,0,0],
vx0,
![17574644266316,0,0,0],
![24561516198685,264872123506,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1084449304249,96917869424,19167020954,511241537]
  | some i => match i.val with
    | 1 => ![635935335965,51513246026,12004901819,249721207]
    | 3 => ![585363812710,51513563246,11046669198,249721207]
    | 4 => ![585363812710,51513563246,11046669198,249721207]
    | 5 => ![1323144806248,96917869424,19167021112,511241537]
    | 7 => vx5
    | 9 => vx5
    | 10 => vx5
    | 12 => vx5
    | 13 => ![1084449304249,96917869424,19167020954,511241537]
    | 15 => ![1838015904249,97165329520,19167021112,511241537]
    | 16 => ![3163599386248,109247157790,24535416185,430399457]
    | 17 => ![1351720515248,96917869424,19167021112,511241537]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt0,rt0,rt1,(171305305,1522402),rt0,(119061543,2259528),rt1,rt0,rt2,rt1,rt4,rt0,rt1,rt0,rt2,rt1,rt0,(132167329,2020460),(55944414,4957773),(114416423,2352229),(192844138,1344009),(135682152,1967531),(143607807,1848179)] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt2,rt0,rt1,rt113,rt113,rt113,rt4,rt113,rt113,rt113,rt0,rt113,(116605960,2306676),(135682290,1967529),(135682290,1967529),(135682152,1967531),(143607807,1848179)],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt8,rt1,rt2,rt1,rt151,(231334608,1100087),rt152,rt2,rt1,rt1,rt0,rt0,rt0,rt0,rt2,rt4,rt2,rt0,(129225427,2064761),(55423060,5003767),(114212506,2357091),(191758937,1352997),rt164,rt165] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt0,rt4,rt0,rt56,rt56,rt56,rt0,rt56,rt56,rt56,rt2,rt56,(115519293,2327540),rt166,rt166,rt164,rt165],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt2,rt0,rt1,rt151,(231334608,1100087),rt152,rt2,rt1,rt2,rt1,rt0,rt1,rt1,rt2,rt1,rt1,rt0,(129225427,2064761),(55423060,5003767),(114212506,2357091),(191758937,1352997),rt164,rt165] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt1,rt2,rt0,rt56,rt56,rt56,rt1,rt56,rt56,rt56,rt1,rt56,(115519293,2327540),rt166,rt166,rt164,rt165],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt0,rt0,rt1,rt1,rt0,(220310519,1162340),rt1,rt33,rt2,rt2,rt0,rt0,rt138,rt2,rt0,rt1,rt8,rt2,rt1,(152136976,1738634),(59483364,4655717),(115800609,2322138),rt84,rt31,(144306948,1837651)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt4,rt0,rt114,rt114,rt114,rt0,rt114,rt114,rt114,rt1,rt114,(123982260,2165051),rt32,rt32,rt31,(144306948,1837651)],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt0,rt1,rt1,rt2,rt1,rt52,rt0,rt33,rt2,rt0,rt0,rt2,rt138,rt1,rt2,rt0,rt1,rt0,rt1,rt115,rt116,rt117,rt84,rt31,rt57] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt0,rt4,rt0,rt14,rt14,rt14,rt1,rt14,rt14,rt14,rt1,rt14,rt118,rt32,rt32,rt31,rt57],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt2,rt4,rt2,rt0,rt2,rt52,rt8,rt33,rt4,rt2,rt2,rt4,rt2,rt0,rt4,rt0,rt1,rt0,rt2,rt115,rt116,rt117,rt84,rt31,rt57] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt0,rt0,rt2,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt2,rt14,rt118,rt32,rt32,rt31,rt57],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt2,rt2,rt2,rt1,rt1,rt52,rt2,rt33,rt4,rt0,rt1,rt0,rt0,rt0,rt0,rt2,rt0,rt2,rt1,rt115,rt116,rt117,rt84,rt31,rt57] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt1,rt2,rt0,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt0,rt14,rt118,rt32,rt32,rt31,rt57],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt2,rt0,rt0,rt2,rt0,rt52,rt8,rt33,rt4,rt0,rt2,rt1,rt2,rt2,rt1,rt1,rt1,rt2,rt0,rt115,rt116,rt117,rt84,rt31,rt57] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt4,(221073424,1158032),rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt1,rt14,rt118,rt32,rt32,rt31,rt57],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt2,rt0,rt0,rt0,rt52,rt0,rt33,rt45,rt4,rt0,rt45,rt0,rt17,rt82,rt1,rt2,rt0,rt1,rt115,rt116,rt117,rt0,rt31,rt57] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt4,rt17,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt2,rt14,rt118,rt32,rt32,rt31,rt57],
quote90 12055 97164548701 4516892958 170456489 1529432 0 0 [rt0,rt0,rt1,rt4,rt1,(220310519,1162340),rt1,rt33,rt0,rt0,rt1,rt0,rt1,rt4,rt4,rt1,rt0,rt0,rt2,(182088767,1433089),(64791316,4262327),(117876703,2282277),rt84,rt31,(145355565,1821860)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt0,rt2,rt1,rt119,rt119,rt119,rt1,rt119,rt119,rt119,rt0,rt119,(135045719,1977115),rt32,rt32,rt31,(145355565,1821860)],
quote90 12055 109246367043 677242135 225095486 1135319 0 0 [rt0,rt1,rt17,rt1,rt2,rt1,rt1,(168050740,1556905),rt0,rt1,rt0,rt4,rt0,rt1,rt1,rt0,rt0,rt1,rt2,rt8,(78457124,3497702),(123221797,2179651),(200944277,1276921),(141381293,1881708),(148055328,1785245)] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt1,rt8,rt120,rt120,rt120,rt1,rt120,rt120,rt120,rt0,rt120,(163529612,1608534),(141381432,1881706),(141381432,1881706),(141381293,1881708),(148055328,1785245)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt0,rt2,rt0,rt0,rt0,(220310519,1162340),rt8,rt33,rt0,rt2,rt2,rt1,rt0,rt1,rt1,rt0,rt0,rt1,rt1,(153799329,1719650),(59777961,4632427),(115915834,2319926),rt84,rt31,(144365147,1836775)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt0,rt0,rt1,rt121,rt121,rt121,rt0,rt121,rt121,rt121,rt0,rt121,(124596292,2153261),rt32,rt32,rt31,(144365147,1836775)],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt2,rt0,rt4,rt8,rt52,rt8,rt33,rt0,rt2,rt0,rt0,rt4,rt2,rt1,rt1,rt8,rt0,rt1,rt115,rt116,rt117,rt84,rt31,rt57] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt1,rt4,rt4,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt2,rt14,rt118,rt32,rt32,rt31,rt57],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt45,rt4,rt45,rt45,rt4,rt52,rt4,rt33,rt0,rt1,rt45,rt0,rt17,rt1,rt0,rt0,rt1,rt2,rt2,rt115,rt116,rt117,rt0,rt31,rt57] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt1,rt0,rt0,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt0,rt14,rt118,rt32,rt32,rt31,rt57]]
private theorem success : checkAll pk2_5_5_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_5_5_5_0 lg mn ≤ 96324551091912155 := by decide +kernel
theorem cert : Cert pk2_5_5_5_0 vx1 96324551091912155 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_5_5_5_0 96324551091912155 ≤ 99158525782978998 := by decide +kernel
end pk2_5_5_5_0_v
namespace pk1_14_14_14_0_v
private def lg : Ledger := ⟨vx1,![25641829913,23328747909,1141339892,379893564],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,15915512977,0,297389453],
vx0,
![350385968210,0,6123431161,0],
vx0,
![0,125007040666,0,0],
![0,0,0,1944230933],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,731853613047,66946141022,201708038],
![16907999857000,0,55219317256,0],
![17026905558652,0,0,4133],
![0,361068772691,0,0],
![24237805783349,204641818975,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124878,77543387789,14326504535,532028776]
  | some i => match i.val with
    | 1 => ![635935335965,51513247379,12004901819,249721244]
    | 3 => ![585363813149,51513487355,11046669243,249721355]
    | 4 => ![585363813149,51513487355,11046669243,249721355]
    | 5 => ![888100506878,77543387789,14326504535,532028776]
    | 7 => vx6
    | 9 => vx6
    | 10 => vx6
    | 12 => vx6
    | 13 => ![760936551040,77543387789,14326504535,532028776]
    | 15 => ![1265409542879,77840270320,14999634755,523990133]
    | 16 => ![1545057033878,118627640135,29978679873,463766448]
    | 17 => ![940742580878,77543387789,14326504535,532028776]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt4,rt8,rt1,(202249824,1266108),(115660304,2324832),(185158283,1407666),(89839345,3038195),rt2,rt1,(98314625,2765074),rt0,(165191463,1589557),rt2,rt0,rt1,(139635272,1908001),(117315430,2293054),rt0,(50709618,5483674),rt144,rt145,(160175614,1646836),rt59,rt76] [rt38,rt38,rt38,rt38,rt38,rt38,(61542040,4492960),(61542040,4492960),(115387209,2330076),(115387209,2330076),rt83,rt51,rt51,rt51,rt83,rt51,rt51,rt51,rt83,rt51,rt2,rt127,rt127,rt59,rt76],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,(210691599,1216659),(244206889,1027396),(199284291,1290670),(187507789,1388207),(106819167,2533372),(171662053,1519447),(82971976,3300618),rt0,rt1,rt153,rt0,rt154,rt1,rt2,rt1,rt155,rt156,rt2,rt157,rt77,rt78,rt128,rt27,rt42] [rt38,rt38,rt38,rt38,rt38,rt38,rt167,rt167,rt168,rt168,rt44,rt21,rt21,rt21,rt44,rt21,rt21,rt21,rt44,rt21,rt0,rt58,rt58,rt27,rt42],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt8,rt2,(244206889,1027396),(199284291,1290670),(187507789,1388207),(106819167,2533372),rt0,(82971976,3300618),rt1,rt4,rt153,rt2,rt154,rt0,(163494967,1608930),rt2,rt155,rt156,(179632213,1453435),rt157,rt77,rt78,rt128,rt27,rt42] [rt38,rt38,rt38,rt38,rt38,rt38,rt167,rt167,rt168,rt168,rt44,rt21,rt21,rt21,rt44,rt21,rt21,rt21,rt44,rt21,rt0,rt58,rt58,rt27,rt42],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt1,rt4,rt1,rt0,(155262284,1702944),rt0,(98126691,2770522),rt0,rt4,rt73,rt2,(194761231,1328131),rt2,(182588675,1428949),rt2,rt122,(143575960,1848659),rt0,rt74,(45432516,6135890),(85947394,3179267),rt85,rt39,(127453493,2098403)] [rt12,rt12,rt12,rt12,rt12,rt12,rt134,rt134,rt40,rt40,rt75,rt22,rt22,rt22,rt75,rt22,rt22,rt22,rt75,rt22,rt2,rt41,rt41,rt39,(127453493,2098403)],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt2,rt1,rt0,rt0,rt169,rt140,rt141,rt1,rt0,rt73,rt0,rt170,rt0,rt0,rt0,rt122,rt171,rt4,rt74,rt142,rt143,rt85,rt39,rt62] [rt12,rt12,rt12,rt12,rt12,rt12,rt63,rt63,rt40,rt40,rt46,rt19,rt19,rt19,rt46,rt19,rt19,rt19,rt46,rt19,rt0,rt41,rt41,rt39,rt62],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt1,rt1,(234250528,1083620),rt1,rt169,rt140,rt141,rt1,rt4,rt73,rt1,rt170,rt0,rt4,rt2,rt122,rt171,(199663319,1287530),rt74,rt142,rt143,rt85,rt39,rt62] [rt12,rt12,rt12,rt12,rt12,rt12,rt63,rt63,rt40,rt40,rt46,rt19,rt19,rt19,rt46,rt19,rt19,rt19,rt46,rt19,rt4,rt41,rt41,rt39,rt62],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt1,rt1,rt0,rt2,rt4,rt169,rt140,rt141,rt0,rt0,rt73,rt0,rt170,rt0,(182588675,1428949),rt0,rt122,rt171,(199663319,1287530),rt74,rt142,rt143,rt85,rt39,rt62] [rt12,rt12,rt12,rt12,rt12,rt12,rt63,rt63,rt40,rt40,rt46,rt19,rt19,rt19,rt46,rt19,rt19,rt19,rt46,rt19,rt4,rt41,rt41,rt39,rt62],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt2,rt0,rt4,rt4,rt2,rt82,rt0,rt141,rt2,rt4,rt73,rt1,rt17,rt2,rt4,rt1,rt17,rt17,rt17,rt74,rt142,rt143,rt85,rt39,rt62] [rt12,rt12,rt12,rt12,rt12,rt12,rt63,rt63,rt40,rt40,rt46,rt19,rt19,rt19,rt46,rt19,rt19,rt19,rt46,rt19,rt4,rt41,rt41,rt39,rt62],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt0,(304131313,803047),rt1,(220407716,1161792),(133030864,2007456),rt0,(98126691,2770522),rt0,rt4,rt73,rt0,(181410792,1438704),rt1,rt2,rt4,rt122,(128834049,2071896),rt0,rt74,(44121549,6321462),(85434637,3200180),rt85,rt39,(127194503,2103375)] [rt12,rt12,rt12,rt12,rt12,rt12,(70784794,3890088),(70784794,3890088),rt40,rt40,(103378838,2618271),rt22,rt22,rt22,(103378838,2618271),rt22,rt22,rt22,(103378838,2618271),rt22,rt0,rt41,rt41,rt39,(127194503,2103375)],
quote90 12055 77839484370 5445641824 137611257 1938481 0 0 [rt2,rt0,rt1,rt0,rt1,rt0,rt0,(102737172,2636872),rt0,rt1,(107770713,2510684),rt2,(201171996,1275035),rt0,rt0,rt0,rt2,rt2,rt0,(55586969,4989307),(49322302,5642231),(87468802,3120300),(162274587,1622866),(113906128,2364396),(128221943,2083649)] [rt71,rt71,rt71,rt71,rt71,rt71,(78945388,3474541),(78945388,3474541),(126485373,2116991),(126485373,2116991),(111173973,2429539),rt123,rt123,rt123,(111173973,2429539),rt123,rt123,rt123,(111173973,2429539),rt123,rt1,(114173992,2358009),(114173992,2358009),(113906128,2364396),(128221943,2083649)],
quote90 5328 118626852359 70490037 207390180 1235302 0 0 [rt2,rt1,rt4,rt2,rt2,rt1,rt0,rt4,rt1,rt1,rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt0,rt4,(95005509,2861000),(52205264,5322074),(88596413,3081245),(179238398,1456697),(116099002,2316409),(128791490,2072713)] [(179513002,1454423),(179513002,1454423),rt0,(179513002,1454423),rt0,rt2,(143726218,1846396),(143726218,1846396),rt1,rt0,(176320261,1480866),rt124,rt124,rt124,rt0,rt124,rt124,rt124,rt0,rt124,rt1,(126109486,2124208),(126109486,2124208),(116099002,2316409),(128791490,2072713)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt4,rt1,rt8,(242822054,1035216),(220407716,1161792),(164465451,1597847),rt140,(98126691,2770522),rt4,rt1,rt73,rt4,(194761231,1328131),rt4,rt2,rt8,rt122,(149678686,1766707),(202474555,1264247),rt74,(45975218,6060861),(86159661,3170610),rt85,rt39,(127560707,2096344)] [rt12,rt12,rt12,rt12,rt12,rt12,rt134,rt134,rt40,rt40,rt75,rt22,rt22,rt22,rt75,rt22,rt22,rt22,rt75,rt22,rt0,rt41,rt41,rt39,(127560707,2096344)],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt1,rt8,rt1,(220407716,1161792),rt169,rt140,rt141,rt2,rt2,rt73,rt1,rt170,rt1,rt0,rt2,rt122,rt171,rt2,rt74,rt142,rt143,rt85,rt39,rt62] [rt12,rt12,rt12,rt12,rt12,rt12,rt63,rt63,rt40,rt40,rt46,rt19,rt19,rt19,rt46,rt19,rt19,rt19,rt46,rt19,rt0,rt41,rt41,rt39,rt62],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt17,rt45,rt4,rt2,rt17,rt71,rt0,rt82,rt0,rt4,rt73,rt0,rt82,rt8,rt2,rt2,rt4,(137405639,1941577),(202474555,1264247),rt74,(44883802,6213562),(85732776,3188021),rt2,rt39,(127345091,2100484)] [rt12,rt12,rt12,rt12,rt12,rt12,rt134,rt134,rt40,rt40,rt75,rt22,rt22,rt22,rt75,rt22,rt22,rt22,rt75,rt22,rt0,rt41,rt41,rt39,(127345091,2100484)]]
private theorem success : checkAll pk1_14_14_14_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_14_0 lg mn ≤ 78637007881858798 := by decide +kernel
theorem cert : Cert pk1_14_14_14_0 vx1 78637007881858798 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_14_0 78637007881858798 ≤ 81499630844579230 := by decide +kernel
end pk1_14_14_14_0_v





end
end Band78A1.Early80
