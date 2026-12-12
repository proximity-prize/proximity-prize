import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-!
# `Band2371_Helper5` — `K = 5` Multi-Helper Ladder for `[2371, 2428]` (`69.77`, `A = 179662`)

Certifies all 5 main Order-1 `TransitionBanks` helpers across `2371 ≤ h ≤ 33911`:
- `H 0` (`r_h = 0`):  `bank92`  `(310, 430, 95, U = 6548)`
- `H 1` (`r_h = 2`):  `bank110` `(354, 491, 109, U = 8005)`
- `H 2` (`r_h = 6`):  `bank145` `(483, 670, 149, U = 10527)`
- `H 3` (`r_h = 20`): `bank208` `(886, 1229, 274, U = 19768)`
- `H 4` (`r_h = 60`): `bank247` `(2100, 2928, 645, U = 45516)`
-/

namespace Koala6977.Band2371.Helper5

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
  | ⟨0, _⟩ => 6548
  | ⟨1, _⟩ => 8005
  | ⟨2, _⟩ => 10527
  | ⟨3, _⟩ => 19768
  | ⟨4, _⟩ => 45516

def testCap (k : Fin 5) (_t : HelperTest) : ℕ := helperU k

def bankAt (k : Fin 5) (u : ℕ) : Bank :=
  match k with
  | ⟨0, _⟩ => Research6969.TransitionBanks.bank92 u
  | ⟨1, _⟩ => Research6969.TransitionBanks.bank110 u
  | ⟨2, _⟩ => Research6969.TransitionBanks.bank145 u
  | ⟨3, _⟩ => Research6969.TransitionBanks.bank208 u
  | ⟨4, _⟩ => Research6969.TransitionBanks.bank247 u

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ :=
  cutoffCount (helperBank k).shape 179662 h (helperReserve k) - 1

private theorem bank_ok_fast (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega,
    ZPoleFast.certified_of_fast b j P jb pole, small⟩

theorem bankAt_ok (k : Fin 5) (u : ℕ) : P3_7_1.BankOK (bankAt k u) := by
  fin_cases k
  · exact Research6969.TransitionBanks.rank92 u
  · exact Research6969.TransitionBanks.rank110 u
  · exact bank_ok_fast 483 670 149 u 3473185177600 5707728199 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact bank_ok_fast 886 1229 274 u 21383938048000 64382650838 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact bank_ok_fast 2100 2928 645 u 282396798484480 2046887686018 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) :=
  bankAt_ok k (helperU k)

private def helperReq (k : Fin 5) (t : HelperTest) : Request :=
  ⟨bankAt k (testCap k t), helperReserve k, t.slope, t.excess, t.seed⟩

private theorem req_val_eq (k : Fin 5) (t : HelperTest) (h : ℕ) (hi : h ≤ 2450) :
    value (helperReq k t) h =
      surplus (bankAt k (testCap k t)) 179662 h (helperReserve k) t.slope t.excess t.seed :=
  value_eq (helperReq k t) h (by fin_cases k <;> cases t <;> decide)
    (by
      have hJ : (helperReq k t).bank.shape.J ≤ 645 := by fin_cases k <;> cases t <;> decide
      omega)

private theorem v_0_two_88 : value (helperReq 0 .twoSlopes) 2371 = 628651160980 := _root_.ZVol.value_ofFast (helperReq 0 .twoSlopes) 179662 2371 628651160980 (by decide +kernel)
private theorem v_0_two_89 : value (helperReq 0 .twoSlopes) 2372 = 140296385441360 := _root_.ZVol.value_ofFast (helperReq 0 .twoSlopes) 179662 2372 140296385441360 (by decide +kernel)
private theorem v_0_seed_88 : value (helperReq 0 .seedBoundary) 2371 = 7095585906405335 := _root_.ZVol.value_ofFast (helperReq 0 .seedBoundary) 179662 2371 7095585906405335 (by decide +kernel)
private theorem v_0_seed_89 : value (helperReq 0 .seedBoundary) 2372 = 7238245141392595 := _root_.ZVol.value_ofFast (helperReq 0 .seedBoundary) 179662 2372 7238245141392595 (by decide +kernel)
private theorem v_0_mix_88 : value (helperReq 0 .mixedBoundary) 2371 = 10687937256771960 := _root_.ZVol.value_ofFast (helperReq 0 .mixedBoundary) 179662 2371 10687937256771960 (by decide +kernel)
private theorem v_0_mix_89 : value (helperReq 0 .mixedBoundary) 2372 = 10832112502062720 := _root_.ZVol.value_ofFast (helperReq 0 .mixedBoundary) 179662 2372 10832112502062720 (by decide +kernel)
private theorem v_0_jet_88 : value (helperReq 0 .jetBoundary) 2371 = 7278009147157692 := _root_.ZVol.value_ofFast (helperReq 0 .jetBoundary) 179662 2371 7278009147157692 (by decide +kernel)
private theorem v_0_jet_89 : value (helperReq 0 .jetBoundary) 2372 = 7420746211044144 := _root_.ZVol.value_ofFast (helperReq 0 .jetBoundary) 179662 2372 7420746211044144 (by decide +kernel)
private theorem v_1_two_88 : value (helperReq 1 .twoSlopes) 2371 = 1364763434335 := _root_.ZVol.value_ofFast (helperReq 1 .twoSlopes) 179662 2371 1364763434335 (by decide +kernel)
private theorem v_1_two_89 : value (helperReq 1 .twoSlopes) 2372 = 308314887665225 := _root_.ZVol.value_ofFast (helperReq 1 .twoSlopes) 179662 2372 308314887665225 (by decide +kernel)
private theorem v_1_seed_88 : value (helperReq 1 .seedBoundary) 2371 = 7770680121343288 := _root_.ZVol.value_ofFast (helperReq 1 .seedBoundary) 179662 2371 7770680121343288 (by decide +kernel)
private theorem v_1_seed_89 : value (helperReq 1 .seedBoundary) 2372 = 8080901257875821 := _root_.ZVol.value_ofFast (helperReq 1 .seedBoundary) 179662 2372 8080901257875821 (by decide +kernel)
private theorem v_1_mix_88 : value (helperReq 1 .mixedBoundary) 2371 = 16645304334954853 := _root_.ZVol.value_ofFast (helperReq 1 .mixedBoundary) 179662 2371 16645304334954853 (by decide +kernel)
private theorem v_1_mix_89 : value (helperReq 1 .mixedBoundary) 2372 = 16959274256558801 := _root_.ZVol.value_ofFast (helperReq 1 .mixedBoundary) 179662 2372 16959274256558801 (by decide +kernel)
private theorem v_1_jet_88 : value (helperReq 1 .jetBoundary) 2371 = 16863258114012079 := _root_.ZVol.value_ofFast (helperReq 1 .jetBoundary) 179662 2371 16863258114012079 (by decide +kernel)
private theorem v_1_jet_89 : value (helperReq 1 .jetBoundary) 2372 = 17177319960449033 := _root_.ZVol.value_ofFast (helperReq 1 .jetBoundary) 179662 2372 17177319960449033 (by decide +kernel)
private theorem v_2_two_88 : value (helperReq 2 .twoSlopes) 2371 = 6213839840606 := _root_.ZVol.value_ofFast (helperReq 2 .twoSlopes) 179662 2371 6213839840606 (by decide +kernel)
private theorem v_2_two_89 : value (helperReq 2 .twoSlopes) 2372 = 1315024071445192 := _root_.ZVol.value_ofFast (helperReq 2 .twoSlopes) 179662 2372 1315024071445192 (by decide +kernel)
private theorem v_2_seed_88 : value (helperReq 2 .seedBoundary) 2371 = 54071349373337216 := _root_.ZVol.value_ofFast (helperReq 2 .seedBoundary) 179662 2371 54071349373337216 (by decide +kernel)
private theorem v_2_seed_89 : value (helperReq 2 .seedBoundary) 2372 = 55402936049321632 := _root_.ZVol.value_ofFast (helperReq 2 .seedBoundary) 179662 2372 55402936049321632 (by decide +kernel)
private theorem v_2_mix_88 : value (helperReq 2 .mixedBoundary) 2371 = 90998555441369456 := _root_.ZVol.value_ofFast (helperReq 2 .mixedBoundary) 179662 2371 90998555441369456 (by decide +kernel)
private theorem v_2_mix_89 : value (helperReq 2 .mixedBoundary) 2372 = 92345742873143392 := _root_.ZVol.value_ofFast (helperReq 2 .mixedBoundary) 179662 2372 92345742873143392 (by decide +kernel)
private theorem v_2_jet_88 : value (helperReq 2 .jetBoundary) 2371 = 74025116218236860 := _root_.ZVol.value_ofFast (helperReq 2 .jetBoundary) 179662 2371 74025116218236860 (by decide +kernel)
private theorem v_2_jet_89 : value (helperReq 2 .jetBoundary) 2372 = 75365144881886320 := _root_.ZVol.value_ofFast (helperReq 2 .jetBoundary) 179662 2372 75365144881886320 (by decide +kernel)
private theorem v_3_two_88 : value (helperReq 3 .twoSlopes) 2371 = 31888431852517 := _root_.ZVol.value_ofFast (helperReq 3 .twoSlopes) 179662 2371 31888431852517 (by decide +kernel)
private theorem v_3_two_89 : value (helperReq 3 .twoSlopes) 2372 = 27441045489719669 := _root_.ZVol.value_ofFast (helperReq 3 .twoSlopes) 179662 2372 27441045489719669 (by decide +kernel)
private theorem v_3_seed_88 : value (helperReq 3 .seedBoundary) 2371 = 889287130965311581 := _root_.ZVol.value_ofFast (helperReq 3 .seedBoundary) 179662 2371 889287130965311581 (by decide +kernel)
private theorem v_3_seed_89 : value (helperReq 3 .seedBoundary) 2372 = 917070628447978967 := _root_.ZVol.value_ofFast (helperReq 3 .seedBoundary) 179662 2372 917070628447978967 (by decide +kernel)
private theorem v_3_mix_88 : value (helperReq 3 .mixedBoundary) 2371 = 1719902466024879091 := _root_.ZVol.value_ofFast (helperReq 3 .mixedBoundary) 179662 2371 1719902466024879091 (by decide +kernel)
private theorem v_3_mix_89 : value (helperReq 3 .mixedBoundary) 2372 = 1748037000804211037 := _root_.ZVol.value_ofFast (helperReq 3 .mixedBoundary) 179662 2372 1748037000804211037 (by decide +kernel)
private theorem v_3_jet_88 : value (helperReq 3 .jetBoundary) 2371 = 1614726356335396261 := _root_.ZVol.value_ofFast (helperReq 3 .jetBoundary) 179662 2371 1614726356335396261 (by decide +kernel)
private theorem v_3_jet_89 : value (helperReq 3 .jetBoundary) 2372 = 1642816531726415477 := _root_.ZVol.value_ofFast (helperReq 3 .jetBoundary) 179662 2372 1642816531726415477 (by decide +kernel)
private theorem v_4_two_88 : value (helperReq 4 .twoSlopes) 2371 = 1522810390381803 := _root_.ZVol.value_ofFast (helperReq 4 .twoSlopes) 179662 2371 1522810390381803 (by decide +kernel)
private theorem v_4_two_89 : value (helperReq 4 .twoSlopes) 2372 = 1885206315275362968 := _root_.ZVol.value_ofFast (helperReq 4 .twoSlopes) 179662 2372 1885206315275362968 (by decide +kernel)
private theorem v_4_seed_88 : value (helperReq 4 .seedBoundary) 2371 = 79209147495846890359 := _root_.ZVol.value_ofFast (helperReq 4 .seedBoundary) 179662 2371 79209147495846890359 (by decide +kernel)
private theorem v_4_seed_89 : value (helperReq 4 .seedBoundary) 2372 = 81127112646158235479 := _root_.ZVol.value_ofFast (helperReq 4 .seedBoundary) 179662 2372 81127112646158235479 (by decide +kernel)
private theorem v_4_mix_88 : value (helperReq 4 .mixedBoundary) 2371 = 132989801701678076468 := _root_.ZVol.value_ofFast (helperReq 4 .mixedBoundary) 179662 2371 132989801701678076468 (by decide +kernel)
private theorem v_4_mix_89 : value (helperReq 4 .mixedBoundary) 2372 = 134938288366895207044 := _root_.ZVol.value_ofFast (helperReq 4 .mixedBoundary) 179662 2372 134938288366895207044 (by decide +kernel)
private theorem v_4_jet_88 : value (helperReq 4 .jetBoundary) 2371 = 98196053283444559234 := _root_.ZVol.value_ofFast (helperReq 4 .jetBoundary) 179662 2371 98196053283444559234 (by decide +kernel)
private theorem v_4_jet_89 : value (helperReq 4 .jetBoundary) 2372 = 100129865234018824556 := _root_.ZVol.value_ofFast (helperReq 4 .jetBoundary) 179662 2372 100129865234018824556 (by decide +kernel)

private theorem helper_pos_mono (k : Fin 5) (t : HelperTest) :
    0 < value (helperReq k t) 2371 ∧ value (helperReq k t) 2371 ≤ value (helperReq k t) 2372 := by
  fin_cases k <;> cases t
  · exact ⟨by change 0 < value (helperReq 0 .twoSlopes) 2371; rw [v_0_two_88]; decide,
           by change value (helperReq 0 .twoSlopes) 2371 ≤ value (helperReq 0 .twoSlopes) 2372; rw [v_0_two_88, v_0_two_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 0 .seedBoundary) 2371; rw [v_0_seed_88]; decide,
           by change value (helperReq 0 .seedBoundary) 2371 ≤ value (helperReq 0 .seedBoundary) 2372; rw [v_0_seed_88, v_0_seed_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 0 .mixedBoundary) 2371; rw [v_0_mix_88]; decide,
           by change value (helperReq 0 .mixedBoundary) 2371 ≤ value (helperReq 0 .mixedBoundary) 2372; rw [v_0_mix_88, v_0_mix_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 0 .jetBoundary) 2371; rw [v_0_jet_88]; decide,
           by change value (helperReq 0 .jetBoundary) 2371 ≤ value (helperReq 0 .jetBoundary) 2372; rw [v_0_jet_88, v_0_jet_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 1 .twoSlopes) 2371; rw [v_1_two_88]; decide,
           by change value (helperReq 1 .twoSlopes) 2371 ≤ value (helperReq 1 .twoSlopes) 2372; rw [v_1_two_88, v_1_two_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 1 .seedBoundary) 2371; rw [v_1_seed_88]; decide,
           by change value (helperReq 1 .seedBoundary) 2371 ≤ value (helperReq 1 .seedBoundary) 2372; rw [v_1_seed_88, v_1_seed_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 1 .mixedBoundary) 2371; rw [v_1_mix_88]; decide,
           by change value (helperReq 1 .mixedBoundary) 2371 ≤ value (helperReq 1 .mixedBoundary) 2372; rw [v_1_mix_88, v_1_mix_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 1 .jetBoundary) 2371; rw [v_1_jet_88]; decide,
           by change value (helperReq 1 .jetBoundary) 2371 ≤ value (helperReq 1 .jetBoundary) 2372; rw [v_1_jet_88, v_1_jet_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 2 .twoSlopes) 2371; rw [v_2_two_88]; decide,
           by change value (helperReq 2 .twoSlopes) 2371 ≤ value (helperReq 2 .twoSlopes) 2372; rw [v_2_two_88, v_2_two_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 2 .seedBoundary) 2371; rw [v_2_seed_88]; decide,
           by change value (helperReq 2 .seedBoundary) 2371 ≤ value (helperReq 2 .seedBoundary) 2372; rw [v_2_seed_88, v_2_seed_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 2 .mixedBoundary) 2371; rw [v_2_mix_88]; decide,
           by change value (helperReq 2 .mixedBoundary) 2371 ≤ value (helperReq 2 .mixedBoundary) 2372; rw [v_2_mix_88, v_2_mix_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 2 .jetBoundary) 2371; rw [v_2_jet_88]; decide,
           by change value (helperReq 2 .jetBoundary) 2371 ≤ value (helperReq 2 .jetBoundary) 2372; rw [v_2_jet_88, v_2_jet_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 3 .twoSlopes) 2371; rw [v_3_two_88]; decide,
           by change value (helperReq 3 .twoSlopes) 2371 ≤ value (helperReq 3 .twoSlopes) 2372; rw [v_3_two_88, v_3_two_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 3 .seedBoundary) 2371; rw [v_3_seed_88]; decide,
           by change value (helperReq 3 .seedBoundary) 2371 ≤ value (helperReq 3 .seedBoundary) 2372; rw [v_3_seed_88, v_3_seed_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 3 .mixedBoundary) 2371; rw [v_3_mix_88]; decide,
           by change value (helperReq 3 .mixedBoundary) 2371 ≤ value (helperReq 3 .mixedBoundary) 2372; rw [v_3_mix_88, v_3_mix_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 3 .jetBoundary) 2371; rw [v_3_jet_88]; decide,
           by change value (helperReq 3 .jetBoundary) 2371 ≤ value (helperReq 3 .jetBoundary) 2372; rw [v_3_jet_88, v_3_jet_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 4 .twoSlopes) 2371; rw [v_4_two_88]; decide,
           by change value (helperReq 4 .twoSlopes) 2371 ≤ value (helperReq 4 .twoSlopes) 2372; rw [v_4_two_88, v_4_two_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 4 .seedBoundary) 2371; rw [v_4_seed_88]; decide,
           by change value (helperReq 4 .seedBoundary) 2371 ≤ value (helperReq 4 .seedBoundary) 2372; rw [v_4_seed_88, v_4_seed_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 4 .mixedBoundary) 2371; rw [v_4_mix_88]; decide,
           by change value (helperReq 4 .mixedBoundary) 2371 ≤ value (helperReq 4 .mixedBoundary) 2372; rw [v_4_mix_88, v_4_mix_89]; decide⟩
  · exact ⟨by change 0 < value (helperReq 4 .jetBoundary) 2371; rw [v_4_jet_88]; decide,
           by change value (helperReq 4 .jetBoundary) 2371 ≤ value (helperReq 4 .jetBoundary) 2372; rw [v_4_jet_88, v_4_jet_89]; decide⟩

theorem helper_surplus (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 33911) :
    P1_7.debit h (bankAt k (testCap k t)) <
      gain (bankAt k (testCap k t)).shape 179662 h (helperReserve k) t.slope t.excess t.seed := by
  have ⟨hpos, hmono⟩ := helper_pos_mono k t
  rw [req_val_eq k t 2371 (by decide)] at hpos hmono
  rw [req_val_eq k t 2372 (by decide)] at hmono
  exact surplus_positive _ 179662 2371 _ (helperReserve k) t.slope t.excess t.seed lo (by omega) hpos hmono

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 33911) :
    WidthGuard (helperBank k) 179662 h (helperReserve k) := by
  fin_cases k
  · exact width_at_height _ _ 2371 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2371 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2371 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2371 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2371 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)

theorem helper_test_width (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 33911) :
    WidthGuard (bankAt k (testCap k t)) 179662 h (helperReserve k) :=
  helper_width k lo hi

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 33911) :
    helperCutoff k h + 2 * h * helperReserve k < (helperBank k).shape.m * 179662 :=
  Lower6960.FreeSource.buffered_fit (helperBank k) 179662 h (helperReserve k) (helper_width k lo hi)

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
    (lo : 2371 ≤ h) (hi : h ≤ 33911) (t : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : t.slope ≤ G.natDegree) (seed : t.seed ≤ seedDegree G)
    (excess : G.natDegree + t.excess ≤ jetDegree G) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q :=
  crt_avoiding_row Crt word (helperBank k) 179662 (helperReserve k) t.slope t.excess t.seed
    (by omega) (by omega) (by cases t <;> decide)
    (helper_bank_ok k).nodes (helper_bank_ok k).moment.1 (helper_bank_ok k).moment.2
    (by fin_cases k <;> decide) (helper_width k lo hi) (helper_surplus k t lo hi)
    irr seeded slope seed excess

theorem helper_nonzero (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2371 ≤ h) (hi : h ≤ 33911) :
    ∃ P ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), P ≠ 0 := by
  have sup := crt_supply Crt word (helperBank k) 179662 (helperReserve k) 2 0 1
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
    (lo : 2371 ≤ h) (hi : h ≤ 33911) {G : Jet} (irr : Irreducible G)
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
    (lo : 2371 ≤ h) (hi : h ≤ 33911) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), G ∣ Q)
    (allH : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), H ∣ Q) : False := by
  have supply := crt_supply Crt word (helperBank k) 179662 (helperReserve k) 2 0 1
    (by omega) (by omega) (by decide) (helper_bank_ok k).nodes (helper_bank_ok k).moment.1
    (helper_bank_ok k).moment.2 (helper_width k lo hi) (helper_surplus k .twoSlopes lo hi)
  obtain ⟨P, hP, np⟩ := helper_nonzero k Crt word lo hi
  have hpc (j i : ℕ) : ((P.coeff j).coeff i).totalDegree ≤ (helperBank k).shape.U := by
    by_cases zero : ((P.coeff j).coeff i) = 0
    · simp [zero]
    · exact (evaluated_shape Crt word hP j i zero).2.2
  have hUsmall : (helperBank k).shape.U < K1.p := by fin_cases k <;> decide
  exact HelperPrefix.not_two_common (helperBank k).shape h
    (cutoffCount (helperBank k).shape 179662 h (helperReserve k))
    (by omega) (evaluated Crt word (helperBank k).shape) G H P g i cop gs hs gu hu np hP
    hUsmall hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word (helperBank k).shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH

end
end Koala6977.Band2371.Helper5
