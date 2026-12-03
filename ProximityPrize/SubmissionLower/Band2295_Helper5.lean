import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.Z6969FastCeil
import ProximityPrize.SubmissionLower.Z6969Pack0589

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-!
# `Band2295_Helper5` — `K = 5` Multi-Helper Ladder for `[2295, 2325]`

Certifies all 5 already-kernel-proved Order-1 `TransitionBanks` helpers across `2295 ≤ h ≤ 33775`:
- `H 0` (`r_h = 0`):  `bank100` `(325, 453, 98, U = 5829)` (`U_seed = 4371`)
- `H 1` (`r_h = 2`):  `bank120` `(384, 532, 120, U = 7094)` (`U_seed = 5320`)
- `H 2` (`r_h = 6`):  `bank146` `(506, 701, 157, U = 9219)` (`U_seed = 6914`)
- `H 3` (`r_h = 20`): `bank224` `(1200, 1673, 368, U = 17492)`
- `H 4` (`r_h = 60`): `bank256` `(2387, 3322, 747, U = 39591)`

For every `k : Fin 5`, proves `helper_surplus`, `helper_width`, `helper_avoids`, `helper_nonzero`,
`helper_common_caps`, and `helper_not_two`, ready for the 21-stage `K = 5` Multi-Helper Ladder
in `Band2295_Wide*.lean`.
-/

namespace Koala6971.Band2295.Helper5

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
  | .seedBoundary => 57
  | .mixedBoundary => 57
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
  | ⟨0, _⟩ => 5829
  | ⟨1, _⟩ => 7094
  | ⟨2, _⟩ => 9219
  | ⟨3, _⟩ => 17492
  | ⟨4, _⟩ => 39591

def testCap (k : Fin 5) (t : HelperTest) : ℕ :=
  match k, t with
  | ⟨0, _⟩, .seedBoundary => 4371
  | ⟨1, _⟩, .seedBoundary => 5320
  | ⟨2, _⟩, .seedBoundary => 6914
  | k, _ => helperU k

def bankAt (k : Fin 5) (u : ℕ) : Bank :=
  match k with
  | ⟨0, _⟩ => Research6969.TransitionBanks.bank100 u
  | ⟨1, _⟩ => Research6969.TransitionBanks.bank120 u
  | ⟨2, _⟩ => Research6969.TransitionBanks.bank146 u
  | ⟨3, _⟩ => Research6969.TransitionBanks.bank224 u
  | ⟨4, _⟩ => Research6969.TransitionBanks.bank256 u

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ :=
  cutoffCount (helperBank k).shape 179720 h (helperReserve k) - 1

theorem bankAt_ok (k : Fin 5) (u : ℕ) : P3_7_1.BankOK (bankAt k u) := by
  fin_cases k
  · exact Research6969.TransitionBanks.rank100 u
  · exact Research6969.TransitionBanks.rank120 u
  · exact Research6969.TransitionBanks.rank146 u
  · exact Research6969.TransitionBanks.rank224 u
  · exact Research6969.TransitionBanks.rank256 u

theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) :=
  bankAt_ok k (helperU k)

private def helperReq (k : Fin 5) (t : HelperTest) : Request :=
  ⟨bankAt k (testCap k t), helperReserve k, t.slope, t.excess, t.seed⟩

private theorem req_val_eq (k : Fin 5) (t : HelperTest) (h : ℕ) (hi : h ≤ 2335) :
    value (helperReq k t) h =
      surplus (bankAt k (testCap k t)) 179720 h (helperReserve k) t.slope t.excess t.seed :=
  value_eq (helperReq k t) h (by fin_cases k <;> cases t <;> decide)
    (by
      have hJ : (helperReq k t).bank.shape.J ≤ 747 := by fin_cases k <;> cases t <;> decide
      omega)

-- Exact kernel-verified surplus values at h = 2295 and h = 2296 for all 5 × 4 = 20 tests
private theorem v_0_two_95 : value (helperReq 0 .twoSlopes) 2295 = 3783668974425 := by decide +kernel
private theorem v_0_two_96 : value (helperReq 0 .twoSlopes) 2296 = 128476415625890 := by decide +kernel
private theorem v_0_seed_95 : value (helperReq 0 .seedBoundary) 2295 = 100972326945942 := by decide +kernel
private theorem v_0_seed_96 : value (helperReq 0 .seedBoundary) 2296 = 171201697536490 := by decide +kernel
private theorem v_0_mix_95 : value (helperReq 0 .mixedBoundary) 2295 = 593040498263235 := by decide +kernel
private theorem v_0_mix_96 : value (helperReq 0 .mixedBoundary) 2296 = 718507181350805 := by decide +kernel
private theorem v_0_jet_95 : value (helperReq 0 .jetBoundary) 2295 = 5011372938861225 := by decide +kernel
private theorem v_0_jet_96 : value (helperReq 0 .jetBoundary) 2296 = 5138764821269317 := by decide +kernel

private theorem v_1_two_95 : value (helperReq 1 .twoSlopes) 2295 = 6030040737450 := by decide +kernel
private theorem v_1_two_96 : value (helperReq 1 .twoSlopes) 2296 = 310661013126984 := by decide +kernel
private theorem v_1_seed_95 : value (helperReq 1 .seedBoundary) 2295 = 1623478965652752 := by decide +kernel
private theorem v_1_seed_96 : value (helperReq 1 .seedBoundary) 2296 = 1795531757480870 := by decide +kernel
private theorem v_1_mix_95 : value (helperReq 1 .mixedBoundary) 2295 = 2567819109603000 := by decide +kernel
private theorem v_1_mix_96 : value (helperReq 1 .mixedBoundary) 2296 = 2873566329952824 := by decide +kernel
private theorem v_1_jet_95 : value (helperReq 1 .jetBoundary) 2295 = 18947074683636660 := by decide +kernel
private theorem v_1_jet_96 : value (helperReq 1 .jetBoundary) 2296 = 19259958834519832 := by decide +kernel

private theorem v_2_two_95 : value (helperReq 2 .twoSlopes) 2295 = 2845838386130 := by decide +kernel
private theorem v_2_two_96 : value (helperReq 2 .twoSlopes) 2296 = 1140105006996962 := by decide +kernel
private theorem v_2_seed_95 : value (helperReq 2 .seedBoundary) 2295 = 6262832912715300 := by decide +kernel
private theorem v_2_seed_96 : value (helperReq 2 .seedBoundary) 2296 = 6905292525805086 := by decide +kernel
private theorem v_2_mix_95 : value (helperReq 2 .mixedBoundary) 2295 = 11484165215004080 := by decide +kernel
private theorem v_2_mix_96 : value (helperReq 2 .mixedBoundary) 2296 = 12626427137155922 := by decide +kernel
private theorem v_2_jet_95 : value (helperReq 2 .jetBoundary) 2295 = 67346552057540180 := by decide +kernel
private theorem v_2_jet_96 : value (helperReq 2 .jetBoundary) 2296 = 68513154888991602 := by decide +kernel

private theorem v_3_two_95 : value (helperReq 3 .twoSlopes) 2295 = 168634003470236 := by decide +kernel
private theorem v_3_two_96 : value (helperReq 3 .twoSlopes) 2296 = 52045766376958277 := by decide +kernel
private theorem v_3_seed_95 : value (helperReq 3 .seedBoundary) 2295 = 3304804524248877804 := by decide +kernel
private theorem v_3_seed_96 : value (helperReq 3 .seedBoundary) 2296 = 3358154392346503215 := by decide +kernel
private theorem v_3_mix_95 : value (helperReq 3 .mixedBoundary) 2295 = 4624214934550618674 := by decide +kernel
private theorem v_3_mix_96 : value (helperReq 3 .mixedBoundary) 2296 = 4678338640780905555 := by decide +kernel
private theorem v_3_jet_95 : value (helperReq 3 .jetBoundary) 2295 = 2596783457040217794 := by decide +kernel
private theorem v_3_jet_96 : value (helperReq 3 .jetBoundary) 2296 = 2650023750862003411 := by decide +kernel

private theorem v_4_two_95 : value (helperReq 4 .twoSlopes) 2295 = 4093944960626334 := by decide +kernel
private theorem v_4_two_96 : value (helperReq 4 .twoSlopes) 2296 = 2088949984239287176 := by decide +kernel
private theorem v_4_seed_95 : value (helperReq 4 .seedBoundary) 2295 = 35941504755465716070 := by decide +kernel
private theorem v_4_seed_96 : value (helperReq 4 .seedBoundary) 2296 = 38041751430265693285 := by decide +kernel
private theorem v_4_mix_95 : value (helperReq 4 .mixedBoundary) 2295 = 103424881167886136362 := by decide +kernel
private theorem v_4_mix_96 : value (helperReq 4 .mixedBoundary) 2296 = 105557376348532588704 := by decide +kernel
private theorem v_4_jet_95 : value (helperReq 4 .jetBoundary) 2295 = 132038773897527639952 := by decide +kernel
private theorem v_4_jet_96 : value (helperReq 4 .jetBoundary) 2296 = 134183737005289404496 := by decide +kernel

private theorem helper_pos_mono (k : Fin 5) (t : HelperTest) :
    0 < value (helperReq k t) 2295 ∧
      value (helperReq k t) 2295 ≤ value (helperReq k t) 2296 := by
  fin_cases k <;> cases t
  · exact ⟨by change 0 < value (helperReq 0 .twoSlopes) 2295; rw [v_0_two_95]; decide,
           by change value (helperReq 0 .twoSlopes) 2295 ≤ value (helperReq 0 .twoSlopes) 2296; rw [v_0_two_95, v_0_two_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 0 .seedBoundary) 2295; rw [v_0_seed_95]; decide,
           by change value (helperReq 0 .seedBoundary) 2295 ≤ value (helperReq 0 .seedBoundary) 2296; rw [v_0_seed_95, v_0_seed_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 0 .mixedBoundary) 2295; rw [v_0_mix_95]; decide,
           by change value (helperReq 0 .mixedBoundary) 2295 ≤ value (helperReq 0 .mixedBoundary) 2296; rw [v_0_mix_95, v_0_mix_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 0 .jetBoundary) 2295; rw [v_0_jet_95]; decide,
           by change value (helperReq 0 .jetBoundary) 2295 ≤ value (helperReq 0 .jetBoundary) 2296; rw [v_0_jet_95, v_0_jet_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 1 .twoSlopes) 2295; rw [v_1_two_95]; decide,
           by change value (helperReq 1 .twoSlopes) 2295 ≤ value (helperReq 1 .twoSlopes) 2296; rw [v_1_two_95, v_1_two_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 1 .seedBoundary) 2295; rw [v_1_seed_95]; decide,
           by change value (helperReq 1 .seedBoundary) 2295 ≤ value (helperReq 1 .seedBoundary) 2296; rw [v_1_seed_95, v_1_seed_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 1 .mixedBoundary) 2295; rw [v_1_mix_95]; decide,
           by change value (helperReq 1 .mixedBoundary) 2295 ≤ value (helperReq 1 .mixedBoundary) 2296; rw [v_1_mix_95, v_1_mix_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 1 .jetBoundary) 2295; rw [v_1_jet_95]; decide,
           by change value (helperReq 1 .jetBoundary) 2295 ≤ value (helperReq 1 .jetBoundary) 2296; rw [v_1_jet_95, v_1_jet_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 2 .twoSlopes) 2295; rw [v_2_two_95]; decide,
           by change value (helperReq 2 .twoSlopes) 2295 ≤ value (helperReq 2 .twoSlopes) 2296; rw [v_2_two_95, v_2_two_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 2 .seedBoundary) 2295; rw [v_2_seed_95]; decide,
           by change value (helperReq 2 .seedBoundary) 2295 ≤ value (helperReq 2 .seedBoundary) 2296; rw [v_2_seed_95, v_2_seed_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 2 .mixedBoundary) 2295; rw [v_2_mix_95]; decide,
           by change value (helperReq 2 .mixedBoundary) 2295 ≤ value (helperReq 2 .mixedBoundary) 2296; rw [v_2_mix_95, v_2_mix_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 2 .jetBoundary) 2295; rw [v_2_jet_95]; decide,
           by change value (helperReq 2 .jetBoundary) 2295 ≤ value (helperReq 2 .jetBoundary) 2296; rw [v_2_jet_95, v_2_jet_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 3 .twoSlopes) 2295; rw [v_3_two_95]; decide,
           by change value (helperReq 3 .twoSlopes) 2295 ≤ value (helperReq 3 .twoSlopes) 2296; rw [v_3_two_95, v_3_two_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 3 .seedBoundary) 2295; rw [v_3_seed_95]; decide,
           by change value (helperReq 3 .seedBoundary) 2295 ≤ value (helperReq 3 .seedBoundary) 2296; rw [v_3_seed_95, v_3_seed_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 3 .mixedBoundary) 2295; rw [v_3_mix_95]; decide,
           by change value (helperReq 3 .mixedBoundary) 2295 ≤ value (helperReq 3 .mixedBoundary) 2296; rw [v_3_mix_95, v_3_mix_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 3 .jetBoundary) 2295; rw [v_3_jet_95]; decide,
           by change value (helperReq 3 .jetBoundary) 2295 ≤ value (helperReq 3 .jetBoundary) 2296; rw [v_3_jet_95, v_3_jet_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 4 .twoSlopes) 2295; rw [v_4_two_95]; decide,
           by change value (helperReq 4 .twoSlopes) 2295 ≤ value (helperReq 4 .twoSlopes) 2296; rw [v_4_two_95, v_4_two_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 4 .seedBoundary) 2295; rw [v_4_seed_95]; decide,
           by change value (helperReq 4 .seedBoundary) 2295 ≤ value (helperReq 4 .seedBoundary) 2296; rw [v_4_seed_95, v_4_seed_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 4 .mixedBoundary) 2295; rw [v_4_mix_95]; decide,
           by change value (helperReq 4 .mixedBoundary) 2295 ≤ value (helperReq 4 .mixedBoundary) 2296; rw [v_4_mix_95, v_4_mix_96]; decide⟩
  · exact ⟨by change 0 < value (helperReq 4 .jetBoundary) 2295; rw [v_4_jet_95]; decide,
           by change value (helperReq 4 .jetBoundary) 2295 ≤ value (helperReq 4 .jetBoundary) 2296; rw [v_4_jet_95, v_4_jet_96]; decide⟩

theorem helper_surplus (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 33775) :
    P1_7.debit h (bankAt k (testCap k t)) <
      gain (bankAt k (testCap k t)).shape 179720 h (helperReserve k) t.slope t.excess t.seed := by
  have ⟨hpos, hmono⟩ := helper_pos_mono k t
  rw [req_val_eq k t 2295 (by decide)] at hpos hmono
  rw [req_val_eq k t 2296 (by decide)] at hmono
  exact surplus_positive _ 179720 2295 _ (helperReserve k) t.slope t.excess t.seed lo (by omega) hpos hmono

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 33775) :
    WidthGuard (helperBank k) 179720 h (helperReserve k) := by
  fin_cases k
  · exact width_at_height _ _ 2295 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2295 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2295 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2295 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2295 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)

theorem helper_test_width (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 33775) :
    WidthGuard (bankAt k (testCap k t)) 179720 h (helperReserve k) := by
  have hw := helper_width k lo hi
  fin_cases k <;> cases t <;> exact hw

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 33775) :
    helperCutoff k h + 2 * h * helperReserve k < (helperBank k).shape.m * 179720 :=
  Lower6960.FreeSource.buffered_fit (helperBank k) 179720 h (helperReserve k) (helper_width k lo hi)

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
    (lo : 2295 ≤ h) (hi : h ≤ 33775) (t : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : t.slope ≤ G.natDegree) (seed : t.seed ≤ seedDegree G)
    (excess : G.natDegree + t.excess ≤ jetDegree G) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q := by
  obtain ⟨Q, inside, avoids⟩ := crt_avoiding_row Crt word (bankAt k (testCap k t)) 179720
    (helperReserve k) t.slope t.excess t.seed (by omega) (by omega) (by cases t <;> decide)
    (bankAt_ok k (testCap k t)).nodes (bankAt_ok k (testCap k t)).moment.1
    (bankAt_ok k (testCap k t)).moment.2 (by fin_cases k <;> cases t <;> decide)
    (helper_test_width k t lo hi) (helper_surplus k t lo hi) irr seeded slope seed excess
  have hle : testCap k t ≤ helperU k := by fin_cases k <;> cases t <;> decide
  exact ⟨Q, evaluated_mono Crt word (s := (bankAt k (testCap k t)).shape) (s' := (helperBank k).shape)
    (by fin_cases k <;> cases t <;> rfl) (by fin_cases k <;> cases t <;> rfl)
    (by fin_cases k <;> cases t <;> rfl) (by fin_cases k <;> cases t <;> exact hle)
    (by fin_cases k <;> cases t <;> rfl) inside, avoids⟩

theorem helper_nonzero (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2295 ≤ h) (hi : h ≤ 33775) :
    ∃ P ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), P ≠ 0 := by
  have sup := crt_supply Crt word (helperBank k) 179720 (helperReserve k) 2 0 1
    (by omega) (by omega) (by decide) (helper_bank_ok k).nodes (helper_bank_ok k).moment.1
    (helper_bank_ok k).moment.2 (helper_width k lo hi)
    (by
      have hs := helper_surplus k .twoSlopes lo hi
      fin_cases k <;> exact hs)
  exact nonzero_of_supply Crt word (helperBank k).shape _ (lt_of_le_of_lt (Nat.zero_le _) sup)

private theorem shape_lower_bound {G : Jet} (nz : G ≠ 0) : G.natDegree ≤ jetDegree G := by
  have coeff : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have cap := (jetDegree_le G _).1 le_rfl _ _ coeff
  omega

theorem helper_common_caps (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2295 ≤ h) (hi : h ≤ 33775) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : 0 < G.natDegree)
    (common : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), G ∣ Q) :
    G.natDegree = 1 ∧ 1 ≤ jetDegree G ∧ jetDegree G ≤ 7 ∧
      1 ≤ seedDegree G ∧ seedDegree G ≤ 56 := by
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
      (by change 57 ≤ seedDegree G; omega) (by simpa [HelperTest.excess] using jb)

theorem helper_not_two (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2295 ≤ h) (hi : h ≤ 33775) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), G ∣ Q)
    (allH : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), H ∣ Q) : False := by
  have supply := crt_supply Crt word (helperBank k) 179720 (helperReserve k) 2 0 1
    (by omega) (by omega) (by decide) (helper_bank_ok k).nodes (helper_bank_ok k).moment.1
    (helper_bank_ok k).moment.2 (helper_width k lo hi)
    (by
      have hs' := helper_surplus k .twoSlopes lo hi
      fin_cases k <;> exact hs')
  obtain ⟨P, hP, np⟩ := helper_nonzero k Crt word lo hi
  have hpc (j i : ℕ) : ((P.coeff j).coeff i).totalDegree ≤ (helperBank k).shape.U := by
    by_cases zero : ((P.coeff j).coeff i) = 0
    · simp [zero]
    · exact (evaluated_shape Crt word hP j i zero).2.2
  have hUsmall : (helperBank k).shape.U < K1.p := by fin_cases k <;> decide
  exact HelperPrefix.not_two_common (helperBank k).shape h
    (cutoffCount (helperBank k).shape 179720 h (helperReserve k))
    (by omega) (evaluated Crt word (helperBank k).shape) G H P g i cop gs hs gu hu np hP
    hUsmall hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word (helperBank k).shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH

end
end Koala6971.Band2295.Helper5
