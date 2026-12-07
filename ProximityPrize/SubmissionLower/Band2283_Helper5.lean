import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.Z6969FastCeil
import ProximityPrize.SubmissionLower.Z6969Pack0589

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-!
# `Band2283_Helper5` — `K = 5` Multi-Helper Ladder + 2 Auxiliary Banks for `[2283, 2315]` (`69.72`, `A = 179711`)

Certifies all 5 main Order-1 `TransitionBanks` helpers across `2283 ≤ h ≤ 33793`:
- `H 0` (`r_h = 0`):  `bank100` `(325, 453, 98, U = 6571)`
- `H 1` (`r_h = 2`):  `bank110` `(354, 491, 109, U = 8040)`
- `H 2` (`r_h = 6`):  `bank146` `(506, 701, 157, U = 10414)`
- `H 3` (`r_h = 20`): `bank224` `(1200, 1673, 368, U = 19198)`
- `H 4` (`r_h = 60`): `bank256` `(2387, 3322, 747, U = 44049)`

Plus 2 standalone auxiliary Order-1 helpers (`helper_not_two`, `nonzero`, `cutoff_fit`):
- `Aux1` (`r = 3`):  `bank133` `(400, 558, 120, U = 8593)`
- `Aux4` (`r = 70`): `bank258` `(2600, 3623, 798, U = 49483)`
-/

namespace Koala6972.Band2283.Helper5

section Computable
open _root_.Lower6960 _root_.Research6969
open Lower6960.HelperSource
open Research6969.TransitionArithmetic (value value_eq)
open Research6966.FarSourceArithmetic (Request)
open P1_7 (Bank)

inductive HelperTest where
  | twoSlopes | seedBoundary | mixedBoundary | jetBoundary

def HelperTest.slope : HelperTest → ℕ
  | .twoSlopes => 2
  | _ => 1

def HelperTest.excess : HelperTest → ℕ
  | .mixedBoundary => 1
  | .jetBoundary => 7
  | _ => 0

def HelperTest.seed : HelperTest → ℕ
  | .seedBoundary => 80
  | .mixedBoundary => 80
  | _ => 1

def helperReserve (k : Fin 5) : ℕ :=
  match k with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 20
  | ⟨4, _⟩ => 60

def helperU (k : Fin 5) : ℕ :=
  match k with
  | ⟨0, _⟩ => 6571
  | ⟨1, _⟩ => 8040
  | ⟨2, _⟩ => 10414
  | ⟨3, _⟩ => 19198
  | ⟨4, _⟩ => 44049

def testCap (k : Fin 5) (_t : HelperTest) : ℕ := helperU k

def bankAt (k : Fin 5) (u : ℕ) : Bank :=
  match k with
  | ⟨0, _⟩ => Research6969.TransitionBanks.bank100 u
  | ⟨1, _⟩ => Research6969.TransitionBanks.bank110 u
  | ⟨2, _⟩ => Research6969.TransitionBanks.bank146 u
  | ⟨3, _⟩ => Research6969.TransitionBanks.bank224 u
  | ⟨4, _⟩ => Research6969.TransitionBanks.bank256 u

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ :=
  cutoffCount (helperBank k).shape 179711 h (helperReserve k) - 1

theorem bankAt_ok (k : Fin 5) (u : ℕ) : P3_7_1.BankOK (bankAt k u) := by
  fin_cases k
  · exact Research6969.TransitionBanks.rank100 u
  · exact Research6969.TransitionBanks.rank110 u
  · exact Research6969.TransitionBanks.rank146 u
  · exact Research6969.TransitionBanks.rank224 u
  · exact Research6969.TransitionBanks.rank256 u

theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) :=
  bankAt_ok k (helperU k)

private def helperReq (k : Fin 5) (t : HelperTest) : Request :=
  ⟨bankAt k (testCap k t), helperReserve k, t.slope, t.excess, t.seed⟩

private theorem req_val_eq (k : Fin 5) (t : HelperTest) (h : ℕ) (hi : h ≤ 2350) :
    value (helperReq k t) h =
      surplus (bankAt k (testCap k t)) 179711 h (helperReserve k) t.slope t.excess t.seed :=
  value_eq (helperReq k t) h (by fin_cases k <;> cases t <;> decide)
    (by
      have hJ : (helperReq k t).bank.shape.J ≤ 747 := by fin_cases k <;> cases t <;> decide
      omega)

private theorem v_0_two_83 : value (helperReq 0 .twoSlopes) 2283 = 2706869416276 := by decide +kernel
private theorem v_0_two_84 : value (helperReq 0 .twoSlopes) 2284 = 163027046586913 := by decide +kernel
private theorem v_0_seed_83 : value (helperReq 0 .seedBoundary) 2283 = 9424988442569664 := by decide +kernel
private theorem v_0_seed_84 : value (helperReq 0 .seedBoundary) 2284 = 9589548312706556 := by decide +kernel
private theorem v_0_mix_83 : value (helperReq 0 .mixedBoundary) 2283 = 12978769816290696 := by decide +kernel
private theorem v_0_mix_84 : value (helperReq 0 .mixedBoundary) 2284 = 13145505168943444 := by decide +kernel
private theorem v_0_jet_83 : value (helperReq 0 .jetBoundary) 2283 = 6323610651489762 := by decide +kernel
private theorem v_0_jet_84 : value (helperReq 0 .jetBoundary) 2284 = 6487430910334012 := by decide +kernel

private theorem v_1_two_83 : value (helperReq 1 .twoSlopes) 2283 = 5190901374505 := by decide +kernel
private theorem v_1_two_84 : value (helperReq 1 .twoSlopes) 2284 = 314945021389075 := by decide +kernel
private theorem v_1_seed_83 : value (helperReq 1 .seedBoundary) 2283 = 7018827855192127 := by decide +kernel
private theorem v_1_seed_84 : value (helperReq 1 .seedBoundary) 2284 = 7331644155517357 := by decide +kernel
private theorem v_1_mix_83 : value (helperReq 1 .mixedBoundary) 2283 = 15692443509942319 := by decide +kernel
private theorem v_1_mix_84 : value (helperReq 1 .mixedBoundary) 2284 = 16009068962680747 := by decide +kernel
private theorem v_1_jet_83 : value (helperReq 1 .jetBoundary) 2283 = 16383934417513747 := by decide +kernel
private theorem v_1_jet_84 : value (helperReq 1 .jetBoundary) 2284 = 16700862757202491 := by decide +kernel

private theorem v_2_two_83 : value (helperReq 2 .twoSlopes) 2283 = 26551065115356 := by decide +kernel
private theorem v_2_two_84 : value (helperReq 2 .twoSlopes) 2284 = 1495992333769608 := by decide +kernel
private theorem v_2_seed_83 : value (helperReq 2 .seedBoundary) 2283 = 96277484433956100 := by decide +kernel
private theorem v_2_seed_84 : value (helperReq 2 .seedBoundary) 2284 = 97789085550778920 := by decide +kernel
private theorem v_2_mix_83 : value (helperReq 2 .mixedBoundary) 2283 = 133329784590838500 := by decide +kernel
private theorem v_2_mix_84 : value (helperReq 2 .mixedBoundary) 2284 = 134857615361694120 := by decide +kernel
private theorem v_2_jet_83 : value (helperReq 2 .jetBoundary) 2283 = 85582547537525046 := by decide +kernel
private theorem v_2_jet_84 : value (helperReq 2 .jetBoundary) 2284 = 87089464056495728 := by decide +kernel

private theorem v_3_two_83 : value (helperReq 3 .twoSlopes) 2283 = 237190885967714 := by decide +kernel
private theorem v_3_two_84 : value (helperReq 3 .twoSlopes) 2284 = 63513595762953644 := by decide +kernel
private theorem v_3_seed_83 : value (helperReq 3 .seedBoundary) 2283 = 10200831154298903274 := by decide +kernel
private theorem v_3_seed_84 : value (helperReq 3 .seedBoundary) 2284 = 10268662955320224872 := by decide +kernel
private theorem v_3_mix_83 : value (helperReq 3 .mixedBoundary) 2283 = 11270495467659122994 := by decide +kernel
private theorem v_3_mix_84 : value (helperReq 3 .mixedBoundary) 2284 = 11339009357090791112 := by decide +kernel
private theorem v_3_jet_83 : value (helperReq 3 .jetBoundary) 2283 = 3108391040680215330 := by decide +kernel
private theorem v_3_jet_84 : value (helperReq 3 .jetBoundary) 2284 = 3173329763915221640 := by decide +kernel

private theorem v_4_two_83 : value (helperReq 4 .twoSlopes) 2283 = 14571608618825810 := by decide +kernel
private theorem v_4_two_84 : value (helperReq 4 .twoSlopes) 2284 = 2628639710443070516 := by decide +kernel
private theorem v_4_seed_83 : value (helperReq 4 .seedBoundary) 2283 = 306503574159414211340 := by decide +kernel
private theorem v_4_seed_84 : value (helperReq 4 .seedBoundary) 2284 = 309252970763862422740 := by decide +kernel
private theorem v_4_mix_83 : value (helperReq 4 .mixedBoundary) 2283 = 365214074190953103100 := by decide +kernel
private theorem v_4_mix_84 : value (helperReq 4 .mixedBoundary) 2284 = 367991741222098247250 := by decide +kernel
private theorem v_4_jet_83 : value (helperReq 4 .jetBoundary) 2283 = 162672271089844112206 := by decide +kernel
private theorem v_4_jet_84 : value (helperReq 4 .jetBoundary) 2284 = 165361220730230995738 := by decide +kernel

private theorem helper_pos_mono (k : Fin 5) (t : HelperTest) :
    0 < value (helperReq k t) 2283 ∧
      value (helperReq k t) 2283 ≤ value (helperReq k t) 2284 := by
  fin_cases k <;> cases t
  · exact ⟨by change 0 < value (helperReq 0 .twoSlopes) 2283; rw [v_0_two_83]; decide,
           by change value (helperReq 0 .twoSlopes) 2283 ≤ value (helperReq 0 .twoSlopes) 2284; rw [v_0_two_83, v_0_two_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 0 .seedBoundary) 2283; rw [v_0_seed_83]; decide,
           by change value (helperReq 0 .seedBoundary) 2283 ≤ value (helperReq 0 .seedBoundary) 2284; rw [v_0_seed_83, v_0_seed_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 0 .mixedBoundary) 2283; rw [v_0_mix_83]; decide,
           by change value (helperReq 0 .mixedBoundary) 2283 ≤ value (helperReq 0 .mixedBoundary) 2284; rw [v_0_mix_83, v_0_mix_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 0 .jetBoundary) 2283; rw [v_0_jet_83]; decide,
           by change value (helperReq 0 .jetBoundary) 2283 ≤ value (helperReq 0 .jetBoundary) 2284; rw [v_0_jet_83, v_0_jet_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 1 .twoSlopes) 2283; rw [v_1_two_83]; decide,
           by change value (helperReq 1 .twoSlopes) 2283 ≤ value (helperReq 1 .twoSlopes) 2284; rw [v_1_two_83, v_1_two_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 1 .seedBoundary) 2283; rw [v_1_seed_83]; decide,
           by change value (helperReq 1 .seedBoundary) 2283 ≤ value (helperReq 1 .seedBoundary) 2284; rw [v_1_seed_83, v_1_seed_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 1 .mixedBoundary) 2283; rw [v_1_mix_83]; decide,
           by change value (helperReq 1 .mixedBoundary) 2283 ≤ value (helperReq 1 .mixedBoundary) 2284; rw [v_1_mix_83, v_1_mix_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 1 .jetBoundary) 2283; rw [v_1_jet_83]; decide,
           by change value (helperReq 1 .jetBoundary) 2283 ≤ value (helperReq 1 .jetBoundary) 2284; rw [v_1_jet_83, v_1_jet_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 2 .twoSlopes) 2283; rw [v_2_two_83]; decide,
           by change value (helperReq 2 .twoSlopes) 2283 ≤ value (helperReq 2 .twoSlopes) 2284; rw [v_2_two_83, v_2_two_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 2 .seedBoundary) 2283; rw [v_2_seed_83]; decide,
           by change value (helperReq 2 .seedBoundary) 2283 ≤ value (helperReq 2 .seedBoundary) 2284; rw [v_2_seed_83, v_2_seed_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 2 .mixedBoundary) 2283; rw [v_2_mix_83]; decide,
           by change value (helperReq 2 .mixedBoundary) 2283 ≤ value (helperReq 2 .mixedBoundary) 2284; rw [v_2_mix_83, v_2_mix_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 2 .jetBoundary) 2283; rw [v_2_jet_83]; decide,
           by change value (helperReq 2 .jetBoundary) 2283 ≤ value (helperReq 2 .jetBoundary) 2284; rw [v_2_jet_83, v_2_jet_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 3 .twoSlopes) 2283; rw [v_3_two_83]; decide,
           by change value (helperReq 3 .twoSlopes) 2283 ≤ value (helperReq 3 .twoSlopes) 2284; rw [v_3_two_83, v_3_two_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 3 .seedBoundary) 2283; rw [v_3_seed_83]; decide,
           by change value (helperReq 3 .seedBoundary) 2283 ≤ value (helperReq 3 .seedBoundary) 2284; rw [v_3_seed_83, v_3_seed_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 3 .mixedBoundary) 2283; rw [v_3_mix_83]; decide,
           by change value (helperReq 3 .mixedBoundary) 2283 ≤ value (helperReq 3 .mixedBoundary) 2284; rw [v_3_mix_83, v_3_mix_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 3 .jetBoundary) 2283; rw [v_3_jet_83]; decide,
           by change value (helperReq 3 .jetBoundary) 2283 ≤ value (helperReq 3 .jetBoundary) 2284; rw [v_3_jet_83, v_3_jet_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 4 .twoSlopes) 2283; rw [v_4_two_83]; decide,
           by change value (helperReq 4 .twoSlopes) 2283 ≤ value (helperReq 4 .twoSlopes) 2284; rw [v_4_two_83, v_4_two_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 4 .seedBoundary) 2283; rw [v_4_seed_83]; decide,
           by change value (helperReq 4 .seedBoundary) 2283 ≤ value (helperReq 4 .seedBoundary) 2284; rw [v_4_seed_83, v_4_seed_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 4 .mixedBoundary) 2283; rw [v_4_mix_83]; decide,
           by change value (helperReq 4 .mixedBoundary) 2283 ≤ value (helperReq 4 .mixedBoundary) 2284; rw [v_4_mix_83, v_4_mix_84]; decide⟩
  · exact ⟨by change 0 < value (helperReq 4 .jetBoundary) 2283; rw [v_4_jet_83]; decide,
           by change value (helperReq 4 .jetBoundary) 2283 ≤ value (helperReq 4 .jetBoundary) 2284; rw [v_4_jet_83, v_4_jet_84]; decide⟩

theorem helper_surplus (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 33793) :
    P1_7.debit h (bankAt k (testCap k t)) <
      gain (bankAt k (testCap k t)).shape 179711 h (helperReserve k) t.slope t.excess t.seed := by
  have ⟨hpos, hmono⟩ := helper_pos_mono k t
  rw [req_val_eq k t 2283 (by decide)] at hpos hmono
  rw [req_val_eq k t 2284 (by decide)] at hmono
  exact surplus_positive _ 179711 2283 _ (helperReserve k) t.slope t.excess t.seed lo (by omega) hpos hmono

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 33793) :
    WidthGuard (helperBank k) 179711 h (helperReserve k) := by
  fin_cases k
  · exact width_at_height _ _ 2283 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2283 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2283 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2283 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2283 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)

theorem helper_test_width (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 33793) :
    WidthGuard (bankAt k (testCap k t)) 179711 h (helperReserve k) :=
  helper_width k lo hi

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 33793) :
    helperCutoff k h + 2 * h * helperReserve k < (helperBank k).shape.m * 179711 :=
  Lower6960.FreeSource.buffered_fit (helperBank k) 179711 h (helperReserve k) (helper_width k lo hi)

/-! ### Standalone Auxiliary Helpers (`Aux1 = bank133 8593 @ r=3`, `Aux4 = bank258 49483 @ r=70`) -/

def auxBank1At (u : ℕ) : Bank := Research6969.TransitionBanks.bank133 u
def auxBank4At (u : ℕ) : Bank := Research6969.TransitionBanks.bank258 u
def aux1U : ℕ := 8593
def aux4U : ℕ := 49483
def aux1Reserve : ℕ := 3
def aux4Reserve : ℕ := 70
def auxBank1 : Bank := auxBank1At aux1U
def auxBank4 : Bank := auxBank4At aux4U
def aux1Cutoff (h : ℕ) : ℕ := cutoffCount auxBank1.shape 179711 h aux1Reserve - 1
def aux4Cutoff (h : ℕ) : ℕ := cutoffCount auxBank4.shape 179711 h aux4Reserve - 1

theorem auxBank1At_ok (u : ℕ) : P3_7_1.BankOK (auxBank1At u) := Research6969.TransitionBanks.rank133 u
theorem auxBank4At_ok (u : ℕ) : P3_7_1.BankOK (auxBank4At u) := Research6969.TransitionBanks.rank258 u
theorem aux1_bank_ok : P3_7_1.BankOK auxBank1 := auxBank1At_ok aux1U
theorem aux4_bank_ok : P3_7_1.BankOK auxBank4 := auxBank4At_ok aux4U

private def reqAux1Two : Request := ⟨auxBank1, aux1Reserve, 2, 0, 1⟩
private def reqAux4Two : Request := ⟨auxBank4, aux4Reserve, 2, 0, 1⟩

private theorem v_aux1_two_83 : value reqAux1Two 2283 = 8373749612978 := by decide +kernel
private theorem v_aux1_two_84 : value reqAux1Two 2284 = 505365312884497 := by decide +kernel
private theorem v_aux4_two_83 : value reqAux4Two 2283 = 5491774869857448 := by decide +kernel
private theorem v_aux4_two_84 : value reqAux4Two 2284 = 4194347822035057034 := by decide +kernel

theorem aux1_surplus {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 33793) :
    P1_7.debit h auxBank1 < gain auxBank1.shape 179711 h aux1Reserve 2 0 1 := by
  have h83 : 0 < value reqAux1Two 2283 := by rw [v_aux1_two_83]; decide
  have hmono : value reqAux1Two 2283 ≤ value reqAux1Two 2284 := by rw [v_aux1_two_83, v_aux1_two_84]; decide
  rw [value_eq reqAux1Two 2283 (by decide) (by decide)] at h83 hmono
  rw [value_eq reqAux1Two 2284 (by decide) (by decide)] at hmono
  exact surplus_positive _ 179711 2283 _ aux1Reserve 2 0 1 lo (by omega) h83 hmono

theorem aux4_surplus {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 33793) :
    P1_7.debit h auxBank4 < gain auxBank4.shape 179711 h aux4Reserve 2 0 1 := by
  have h83 : 0 < value reqAux4Two 2283 := by rw [v_aux4_two_83]; decide
  have hmono : value reqAux4Two 2283 ≤ value reqAux4Two 2284 := by rw [v_aux4_two_83, v_aux4_two_84]; decide
  rw [value_eq reqAux4Two 2283 (by decide) (by decide)] at h83 hmono
  rw [value_eq reqAux4Two 2284 (by decide) (by decide)] at hmono
  exact surplus_positive _ 179711 2283 _ aux4Reserve 2 0 1 lo (by omega) h83 hmono

theorem aux1_width {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 33793) :
    WidthGuard auxBank1 179711 h aux1Reserve :=
  width_at_height _ _ 2283 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)

theorem aux4_width {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 33793) :
    WidthGuard auxBank4 179711 h aux4Reserve :=
  width_at_height _ _ 2283 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)

theorem aux1_cutoff_fit {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 33793) :
    aux1Cutoff h + 2 * h * aux1Reserve < auxBank1.shape.m * 179711 :=
  Lower6960.FreeSource.buffered_fit auxBank1 179711 h aux1Reserve (aux1_width lo hi)

theorem aux4_cutoff_fit {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 33793) :
    aux4Cutoff h + 2 * h * aux4Reserve < auxBank4.shape.m * 179711 :=
  Lower6960.FreeSource.buffered_fit auxBank4 179711 h aux4Reserve (aux4_width lo hi)

end Computable

noncomputable section
open Finset Polynomial
open K1_14 (Jet L)
open K1_14_1 (PoleData CRTLift evaluated evaluated_mono evaluated_shape)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree jetDegree jetDegree_le)
open _root_.Lower6960 _root_.Research6969 Research6966
open Lower6960.HelperSource (crt_avoiding_row crt_supply nonzero_of_supply cutoffCount)

theorem helper_avoids (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2283 ≤ h) (hi : h ≤ 33793) (t : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : t.slope ≤ G.natDegree) (seed : t.seed ≤ seedDegree G)
    (excess : G.natDegree + t.excess ≤ jetDegree G) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q :=
  crt_avoiding_row Crt word (helperBank k) 179711 (helperReserve k) t.slope t.excess t.seed
    (by omega) (by omega) (by cases t <;> decide)
    (helper_bank_ok k).nodes (helper_bank_ok k).moment.1 (helper_bank_ok k).moment.2
    (by fin_cases k <;> decide) (helper_width k lo hi) (helper_surplus k t lo hi)
    irr seeded slope seed excess

theorem helper_nonzero (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2283 ≤ h) (hi : h ≤ 33793) :
    ∃ P ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), P ≠ 0 := by
  have sup := crt_supply Crt word (helperBank k) 179711 (helperReserve k) 2 0 1
    (by omega) (by omega) (by decide) (helper_bank_ok k).nodes (helper_bank_ok k).moment.1
    (helper_bank_ok k).moment.2 (helper_width k lo hi) (helper_surplus k .twoSlopes lo hi)
  exact nonzero_of_supply Crt word (helperBank k).shape _ (lt_of_le_of_lt (Nat.zero_le _) sup)

private theorem shape_lower_bound {G : Jet} (nz : G ≠ 0) : G.natDegree ≤ jetDegree G := by
  have coeff : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have cap := (jetDegree_le G _).1 le_rfl _ _ coeff
  omega

theorem helper_common_caps (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2283 ≤ h) (hi : h ≤ 33793) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : 0 < G.natDegree)
    (common : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), G ∣ Q) :
    G.natDegree = 1 ∧ 1 ≤ jetDegree G ∧ jetDegree G ≤ 7 ∧
      1 ≤ seedDegree G ∧ seedDegree G ≤ 79 := by
  have sb : 1 ≤ seedDegree G := by
    obtain ⟨j, i, hs⟩ := seeded
    have ge := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
    omega
  have jb := shape_lower_bound irr.ne_zero
  have not_test (t : HelperTest) (a : t.slope ≤ G.natDegree)
      (b : t.seed ≤ seedDegree G) (c : G.natDegree + t.excess ≤ jetDegree G) : False := by
    obtain ⟨Q, hQ, avoid⟩ := helper_avoids k Crt word lo hi t irr seeded a b c
    exact avoid (common Q hQ)
  have linear : G.natDegree = 1 := by
    by_contra! bad
    exact not_test .twoSlopes (by change 2 ≤ G.natDegree; omega) sb
      (by simpa [HelperTest.excess] using jb)
  refine ⟨linear, by omega, ?_, sb, ?_⟩
  · by_contra! bad
    exact not_test .jetBoundary (by change 1 ≤ G.natDegree; omega) sb
      (by change G.natDegree + 7 ≤ jetDegree G; omega)
  · by_contra! bad
    exact not_test .seedBoundary (by change 1 ≤ G.natDegree; omega)
      (by change 80 ≤ seedDegree G; omega) (by simpa [HelperTest.excess] using jb)

theorem helper_not_two (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2283 ≤ h) (hi : h ≤ 33793) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), G ∣ Q)
    (allH : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), H ∣ Q) : False := by
  have supply := crt_supply Crt word (helperBank k) 179711 (helperReserve k) 2 0 1
    (by omega) (by omega) (by decide) (helper_bank_ok k).nodes (helper_bank_ok k).moment.1
    (helper_bank_ok k).moment.2 (helper_width k lo hi) (helper_surplus k .twoSlopes lo hi)
  obtain ⟨P, hP, np⟩ := helper_nonzero k Crt word lo hi
  have hpc (j i : ℕ) : ((P.coeff j).coeff i).totalDegree ≤ (helperBank k).shape.U := by
    by_cases zero : ((P.coeff j).coeff i) = 0
    · simp [zero]
    · exact (evaluated_shape Crt word hP j i zero).2.2
  have hUsmall : (helperBank k).shape.U < K1.p := by fin_cases k <;> decide
  exact HelperPrefix.not_two_common (helperBank k).shape h
    (cutoffCount (helperBank k).shape 179711 h (helperReserve k))
    (by omega) (evaluated Crt word (helperBank k).shape) G H P g i cop gs hs gu hu np hP
    hUsmall hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word (helperBank k).shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH

theorem aux1_nonzero {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2283 ≤ h) (hi : h ≤ 33793) :
    ∃ P ∈ evaluated Crt word auxBank1.shape (aux1Cutoff h), P ≠ 0 := by
  have sup := crt_supply Crt word auxBank1 179711 aux1Reserve 2 0 1
    (by omega) (by omega) (by decide) aux1_bank_ok.nodes aux1_bank_ok.moment.1
    aux1_bank_ok.moment.2 (aux1_width lo hi) (aux1_surplus lo hi)
  exact nonzero_of_supply Crt word auxBank1.shape _ (lt_of_le_of_lt (Nat.zero_le _) sup)

theorem aux4_nonzero {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2283 ≤ h) (hi : h ≤ 33793) :
    ∃ P ∈ evaluated Crt word auxBank4.shape (aux4Cutoff h), P ≠ 0 := by
  have sup := crt_supply Crt word auxBank4 179711 aux4Reserve 2 0 1
    (by omega) (by omega) (by decide) aux4_bank_ok.nodes aux4_bank_ok.moment.1
    aux4_bank_ok.moment.2 (aux4_width lo hi) (aux4_surplus lo hi)
  exact nonzero_of_supply Crt word auxBank4.shape _ (lt_of_le_of_lt (Nat.zero_le _) sup)

theorem aux1_not_two {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2283 ≤ h) (hi : h ≤ 33793) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word auxBank1.shape (aux1Cutoff h), G ∣ Q)
    (allH : ∀ Q ∈ evaluated Crt word auxBank1.shape (aux1Cutoff h), H ∣ Q) : False := by
  have supply := crt_supply Crt word auxBank1 179711 aux1Reserve 2 0 1
    (by omega) (by omega) (by decide) aux1_bank_ok.nodes aux1_bank_ok.moment.1
    aux1_bank_ok.moment.2 (aux1_width lo hi) (aux1_surplus lo hi)
  obtain ⟨P, hP, np⟩ := aux1_nonzero Crt word lo hi
  have hpc (j i : ℕ) : ((P.coeff j).coeff i).totalDegree ≤ auxBank1.shape.U := by
    by_cases zero : ((P.coeff j).coeff i) = 0
    · simp [zero]
    · exact (evaluated_shape Crt word hP j i zero).2.2
  exact HelperPrefix.not_two_common auxBank1.shape h
    (cutoffCount auxBank1.shape 179711 h aux1Reserve)
    (by omega) (evaluated Crt word auxBank1.shape) G H P g i cop gs hs gu hu np hP
    (by decide) hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word auxBank1.shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH

theorem aux4_not_two {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2283 ≤ h) (hi : h ≤ 33793) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word auxBank4.shape (aux4Cutoff h), G ∣ Q)
    (allH : ∀ Q ∈ evaluated Crt word auxBank4.shape (aux4Cutoff h), H ∣ Q) : False := by
  have supply := crt_supply Crt word auxBank4 179711 aux4Reserve 2 0 1
    (by omega) (by omega) (by decide) aux4_bank_ok.nodes aux4_bank_ok.moment.1
    aux4_bank_ok.moment.2 (aux4_width lo hi) (aux4_surplus lo hi)
  obtain ⟨P, hP, np⟩ := aux4_nonzero Crt word lo hi
  have hpc (j i : ℕ) : ((P.coeff j).coeff i).totalDegree ≤ auxBank4.shape.U := by
    by_cases zero : ((P.coeff j).coeff i) = 0
    · simp [zero]
    · exact (evaluated_shape Crt word hP j i zero).2.2
  exact HelperPrefix.not_two_common auxBank4.shape h
    (cutoffCount auxBank4.shape 179711 h aux4Reserve)
    (by omega) (evaluated Crt word auxBank4.shape) G H P g i cop gs hs gu hu np hP
    (by decide) hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word auxBank4.shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH

end
end Koala6972.Band2283.Helper5
