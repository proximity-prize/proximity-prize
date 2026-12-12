import ProximityPrize.SubmissionLower.Band2351_ZPack0558
import ProximityPrize.SubmissionLower.Band2351_ZPack0589
import ProximityPrize.SubmissionLower.Band2351_ZPoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-!
# `Band2351_Helper5` — `K = 5` Multi-Helper Ladder for `[2371, 2428]` (`69.77`, `A = 179662`)

Certifies all 5 main Order-1 `TransitionBanks` helpers across `2371 ≤ h ≤ 33911`:
- `H 0` (`r_h = 0`):  `bank92`  `(310, 430, 95, U = 6626)`
- `H 1` (`r_h = 2`):  `bank110` `(354, 491, 109, U = 8095)`
- `H 2` (`r_h = 6`):  `bank145` `(483, 670, 149, U = 10612)`
- `H 3` (`r_h = 20`): `bank208` `(886, 1229, 274, U = 19862)`
- `H 4` (`r_h = 60`): `bank247` `(2100, 2928, 645, U = 45634)`
-/

namespace Koala6976.Band2351.Helper5
open B2351

section Computable
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969
open _root_.Lower6960.HelperSource
open Research6969.TransitionArithmetic (value value_eq)
open _root_.Research6966.FarSourceArithmetic (Request)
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
  | ⟨0, _⟩ => 6626
  | ⟨1, _⟩ => 8095
  | ⟨2, _⟩ => 10612
  | ⟨3, _⟩ => 19862
  | ⟨4, _⟩ => 45634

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
  · exact bank_ok_fast 310 430 95 u 918657433600 970134630 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact bank_ok_fast 354 491 109 u 1370293534720 1651411016 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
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

private theorem v_0_two_88 : value (helperReq 0 .twoSlopes) 2371 = 358751306015308 := _root_.B2351.ZVol.value_ofFast (helperReq 0 .twoSlopes) 179662 2371 358751306015308 (by decide +kernel)
private theorem v_0_two_89 : value (helperReq 0 .twoSlopes) 2372 = 501916577717456 := _root_.B2351.ZVol.value_ofFast (helperReq 0 .twoSlopes) 179662 2372 501916577717456 (by decide +kernel)
private theorem v_0_seed_88 : value (helperReq 0 .seedBoundary) 2371 = 6949620113255014 := _root_.B2351.ZVol.value_ofFast (helperReq 0 .seedBoundary) 179662 2371 6949620113255014 (by decide +kernel)
private theorem v_0_seed_89 : value (helperReq 0 .seedBoundary) 2372 = 7095564009366998 := _root_.B2351.ZVol.value_ofFast (helperReq 0 .seedBoundary) 179662 2372 7095564009366998 (by decide +kernel)
private theorem v_0_mix_88 : value (helperReq 0 .mixedBoundary) 2371 = 10692960730921808 := _root_.B2351.ZVol.value_ofFast (helperReq 0 .mixedBoundary) 179662 2371 10692960730921808 (by decide +kernel)
private theorem v_0_mix_89 : value (helperReq 0 .mixedBoundary) 2372 = 10840484589475456 := _root_.B2351.ZVol.value_ofFast (helperReq 0 .mixedBoundary) 179662 2372 10840484589475456 (by decide +kernel)
private theorem v_0_jet_88 : value (helperReq 0 .jetBoundary) 2371 = 7811043226336332 := _root_.B2351.ZVol.value_ofFast (helperReq 0 .jetBoundary) 179662 2371 7811043226336332 (by decide +kernel)
private theorem v_0_jet_89 : value (helperReq 0 .jetBoundary) 2372 = 7957351598806224 := _root_.B2351.ZVol.value_ofFast (helperReq 0 .jetBoundary) 179662 2372 7957351598806224 (by decide +kernel)
private theorem v_1_two_88 : value (helperReq 1 .twoSlopes) 2371 = 704241868226380 := _root_.B2351.ZVol.value_ofFast (helperReq 1 .twoSlopes) 179662 2371 704241868226380 (by decide +kernel)
private theorem v_1_two_89 : value (helperReq 1 .twoSlopes) 2372 = 1018427983247840 := _root_.B2351.ZVol.value_ofFast (helperReq 1 .twoSlopes) 179662 2372 1018427983247840 (by decide +kernel)
private theorem v_1_seed_88 : value (helperReq 1 .seedBoundary) 2371 = 7210182218521720 := _root_.B2351.ZVol.value_ofFast (helperReq 1 .seedBoundary) 179662 2371 7210182218521720 (by decide +kernel)
private theorem v_1_seed_89 : value (helperReq 1 .seedBoundary) 2372 = 7527105603894320 := _root_.B2351.ZVol.value_ofFast (helperReq 1 .seedBoundary) 179662 2372 7527105603894320 (by decide +kernel)
private theorem v_1_mix_88 : value (helperReq 1 .mixedBoundary) 2371 = 16430882812507360 := _root_.B2351.ZVol.value_ofFast (helperReq 1 .mixedBoundary) 179662 2371 16430882812507360 (by decide +kernel)
private theorem v_1_mix_89 : value (helperReq 1 .mixedBoundary) 2372 = 16751701842309200 := _root_.B2351.ZVol.value_ofFast (helperReq 1 .mixedBoundary) 179662 2372 16751701842309200 (by decide +kernel)
private theorem v_1_jet_88 : value (helperReq 1 .jetBoundary) 2371 = 17948483106271714 := _root_.B2351.ZVol.value_ofFast (helperReq 1 .jetBoundary) 179662 2371 17948483106271714 (by decide +kernel)
private theorem v_1_jet_89 : value (helperReq 1 .jetBoundary) 2372 = 18269942203679528 := _root_.B2351.ZVol.value_ofFast (helperReq 1 .jetBoundary) 179662 2372 18269942203679528 (by decide +kernel)
private theorem v_2_two_88 : value (helperReq 2 .twoSlopes) 2371 = 2293459366841426 := _root_.B2351.ZVol.value_ofFast (helperReq 2 .twoSlopes) 179662 2371 2293459366841426 (by decide +kernel)
private theorem v_2_two_89 : value (helperReq 2 .twoSlopes) 2372 = 3624452438018182 := _root_.B2351.ZVol.value_ofFast (helperReq 2 .twoSlopes) 179662 2372 3624452438018182 (by decide +kernel)
private theorem v_2_seed_88 : value (helperReq 2 .seedBoundary) 2371 = 52752589916598324 := _root_.B2351.ZVol.value_ofFast (helperReq 2 .seedBoundary) 179662 2371 52752589916598324 (by decide +kernel)
private theorem v_2_seed_89 : value (helperReq 2 .seedBoundary) 2372 = 54104835909834538 := _root_.B2351.ZVol.value_ofFast (helperReq 2 .seedBoundary) 179662 2372 54104835909834538 (by decide +kernel)
private theorem v_2_mix_88 : value (helperReq 2 .mixedBoundary) 2371 = 90720179010497830 := _root_.B2351.ZVol.value_ofFast (helperReq 2 .mixedBoundary) 179662 2371 90720179010497830 (by decide +kernel)
private theorem v_2_mix_89 : value (helperReq 2 .mixedBoundary) 2372 = 92088467197509110 := _root_.B2351.ZVol.value_ofFast (helperReq 2 .mixedBoundary) 179662 2372 92088467197509110 (by decide +kernel)
private theorem v_2_jet_88 : value (helperReq 2 .jetBoundary) 2371 = 77516038615920130 := _root_.B2351.ZVol.value_ofFast (helperReq 2 .jetBoundary) 179662 2371 77516038615920130 (by decide +kernel)
private theorem v_2_jet_89 : value (helperReq 2 .jetBoundary) 2372 = 78878757785472710 := _root_.B2351.ZVol.value_ofFast (helperReq 2 .jetBoundary) 179662 2372 78878757785472710 (by decide +kernel)
private theorem v_3_two_88 : value (helperReq 3 .twoSlopes) 2371 = 28469492667760268 := _root_.B2351.ZVol.value_ofFast (helperReq 3 .twoSlopes) 179662 2371 28469492667760268 (by decide +kernel)
private theorem v_3_two_89 : value (helperReq 3 .twoSlopes) 2372 = 56151913263724276 := _root_.B2351.ZVol.value_ofFast (helperReq 3 .twoSlopes) 179662 2372 56151913263724276 (by decide +kernel)
private theorem v_3_seed_88 : value (helperReq 3 .seedBoundary) 2371 = 868938076834185424 := _root_.B2351.ZVol.value_ofFast (helperReq 3 .seedBoundary) 179662 2371 868938076834185424 (by decide +kernel)
private theorem v_3_seed_89 : value (helperReq 3 .seedBoundary) 2372 = 896974225725735268 := _root_.B2351.ZVol.value_ofFast (helperReq 3 .seedBoundary) 179662 2372 896974225725735268 (by decide +kernel)
private theorem v_3_mix_88 : value (helperReq 3 .mixedBoundary) 2371 = 1713202555050385976 := _root_.B2351.ZVol.value_ofFast (helperReq 3 .mixedBoundary) 179662 2371 1713202555050385976 (by decide +kernel)
private theorem v_3_mix_89 : value (helperReq 3 .mixedBoundary) 2372 = 1741595533665068932 := _root_.B2351.ZVol.value_ofFast (helperReq 3 .mixedBoundary) 179662 2372 1741595533665068932 (by decide +kernel)
private theorem v_3_jet_88 : value (helperReq 3 .jetBoundary) 2371 = 1658601879237491886 := _root_.B2351.ZVol.value_ofFast (helperReq 3 .jetBoundary) 179662 2371 1658601879237491886 (by decide +kernel)
private theorem v_3_jet_89 : value (helperReq 3 .jetBoundary) 2372 = 1686971829309023052 := _root_.B2351.ZVol.value_ofFast (helperReq 3 .jetBoundary) 179662 2372 1686971829309023052 (by decide +kernel)
private theorem v_4_two_88 : value (helperReq 4 .twoSlopes) 2371 = 1134501468530597176 := _root_.B2351.ZVol.value_ofFast (helperReq 4 .twoSlopes) 179662 2371 1134501468530597176 (by decide +kernel)
private theorem v_4_two_89 : value (helperReq 4 .twoSlopes) 2372 = 3028441916620394556 := _root_.B2351.ZVol.value_ofFast (helperReq 4 .twoSlopes) 179662 2372 3028441916620394556 (by decide +kernel)
private theorem v_4_seed_88 : value (helperReq 4 .seedBoundary) 2371 = 78595507083930390490 := _root_.B2351.ZVol.value_ofFast (helperReq 4 .seedBoundary) 179662 2371 78595507083930390490 (by decide +kernel)
private theorem v_4_seed_89 : value (helperReq 4 .seedBoundary) 2372 = 80522981506561361230 := _root_.B2351.ZVol.value_ofFast (helperReq 4 .seedBoundary) 179662 2372 80522981506561361230 (by decide +kernel)
private theorem v_4_mix_88 : value (helperReq 4 .mixedBoundary) 2371 = 132858722220709684240 := _root_.B2351.ZVol.value_ofFast (helperReq 4 .mixedBoundary) 179662 2371 132858722220709684240 (by decide +kernel)
private theorem v_4_mix_89 : value (helperReq 4 .mixedBoundary) 2372 = 134816978052805918760 := _root_.B2351.ZVol.value_ofFast (helperReq 4 .mixedBoundary) 179662 2372 134816978052805918760 (by decide +kernel)
private theorem v_4_jet_88 : value (helperReq 4 .jetBoundary) 2371 = 99840254515478562956 := _root_.B2351.ZVol.value_ofFast (helperReq 4 .jetBoundary) 179662 2371 99840254515478562956 (by decide +kernel)
private theorem v_4_jet_89 : value (helperReq 4 .jetBoundary) 2372 = 101784584380596631672 := _root_.B2351.ZVol.value_ofFast (helperReq 4 .jetBoundary) 179662 2372 101784584380596631672 (by decide +kernel)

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
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open _root_.Lower6960.HelperSource (crt_avoiding_row crt_supply nonzero_of_supply cutoffCount)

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
end Koala6976.Band2351.Helper5
