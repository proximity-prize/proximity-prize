import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.Z6969FastCeil
import ProximityPrize.SubmissionLower.Z6969Pack0589

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-!
# `Band2316_Helper5` — `K = 5` Multi-Helper Ladder for `[2316, 2350]` (`A = 179,711, H = 33,793`)

Certifies all 5 already-kernel-proved Order-1 `TransitionBanks` helpers across `2316 ≤ h ≤ 33793`:
- `H 0` (`r_h = 0`):  `bank92`  `(310, 430, 95, U = 5701)` (`U_seed = 4275`)
- `H 1` (`r_h = 2`):  `bank112` `(365, 506, 113, U = 6886)` (`U_seed = 5164`)
- `H 2` (`r_h = 6`):  `bank145` `(483, 670, 149, U = 9034)` (`U_seed = 6775`)
- `H 3` (`r_h = 20`): `bank210` `(901, 1250, 280, U = 16809)` (`U_seed = 12606`)
- `H 4` (`r_h = 60`): `bank247` `(2100, 2928, 645, U = 38658)`
-/

namespace Koala6972.Band2316.Helper5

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
  | ⟨0, _⟩ => 5701
  | ⟨1, _⟩ => 6886
  | ⟨2, _⟩ => 9034
  | ⟨3, _⟩ => 16809
  | ⟨4, _⟩ => 38658

def testCap (k : Fin 5) (t : HelperTest) : ℕ :=
  match k, t with
  | ⟨0, _⟩, .seedBoundary => 3875
  | ⟨1, _⟩, .seedBoundary => 4500
  | ⟨1, _⟩, .mixedBoundary => 5225
  | ⟨2, _⟩, .seedBoundary => 5975
  | ⟨2, _⟩, .mixedBoundary => 6900
  | ⟨3, _⟩, .seedBoundary => 11200
  | ⟨4, _⟩, .seedBoundary => 26050
  | ⟨4, _⟩, .mixedBoundary => 30100
  | k, _ => helperU k

def bankAt (k : Fin 5) (u : ℕ) : Bank :=
  match k with
  | ⟨0, _⟩ => Research6969.TransitionBanks.bank92 u
  | ⟨1, _⟩ => Research6969.TransitionBanks.bank112 u
  | ⟨2, _⟩ => Research6969.TransitionBanks.bank145 u
  | ⟨3, _⟩ => Research6969.TransitionBanks.bank210 u
  | ⟨4, _⟩ => Research6969.TransitionBanks.bank247 u

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ :=
  cutoffCount (helperBank k).shape 179711 h (helperReserve k) - 1

theorem bankAt_ok (k : Fin 5) (u : ℕ) : P3_7_1.BankOK (bankAt k u) := by
  fin_cases k
  · exact Research6969.TransitionBanks.rank92 u
  · exact Research6969.TransitionBanks.rank112 u
  · exact Research6969.TransitionBanks.rank145 u
  · exact Research6969.TransitionBanks.rank210 u
  · exact Research6969.TransitionBanks.rank247 u

theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) :=
  bankAt_ok k (helperU k)

private def helperReq (k : Fin 5) (t : HelperTest) : Request :=
  ⟨bankAt k (testCap k t), helperReserve k, t.slope, t.excess, t.seed⟩

private theorem req_val_eq (k : Fin 5) (t : HelperTest) (h : ℕ) (hi : h ≤ 2356) :
    value (helperReq k t) h =
      surplus (bankAt k (testCap k t)) 179711 h (helperReserve k) t.slope t.excess t.seed :=
  value_eq (helperReq k t) h (by fin_cases k <;> cases t <;> decide)
    (by
      have hJ : (helperReq k t).bank.shape.J ≤ 645 := by fin_cases k <;> cases t <;> decide
      omega)

private theorem v_0_two_16 : value (helperReq 0 .twoSlopes) 2316 = 1573183634688 := by decide +kernel
private theorem v_0_two_17 : value (helperReq 0 .twoSlopes) 2317 = 106041137120736 := by decide +kernel
private theorem v_0_seed_16 : value (helperReq 0 .seedBoundary) 2316 = 286259717757096 := by decide +kernel
private theorem v_0_seed_17 : value (helperReq 0 .seedBoundary) 2317 = 334659092947062 := by decide +kernel
private theorem v_0_mix_16 : value (helperReq 0 .mixedBoundary) 2316 = 314787096481824 := by decide +kernel
private theorem v_0_mix_17 : value (helperReq 0 .mixedBoundary) 2317 = 419390289135768 := by decide +kernel
private theorem v_0_jet_16 : value (helperReq 0 .jetBoundary) 2316 = 5385479997972192 := by decide +kernel
private theorem v_0_jet_17 : value (helperReq 0 .jetBoundary) 2317 = 5492272608977384 := by decide +kernel
private theorem v_1_two_16 : value (helperReq 1 .twoSlopes) 2316 = 6470198733612 := by decide +kernel
private theorem v_1_two_17 : value (helperReq 1 .twoSlopes) 2317 = 252041252679118 := by decide +kernel
private theorem v_1_seed_16 : value (helperReq 1 .seedBoundary) 2316 = 474945802896873 := by decide +kernel
private theorem v_1_seed_17 : value (helperReq 1 .seedBoundary) 2317 = 580047982656009 := by decide +kernel
private theorem v_1_mix_16 : value (helperReq 1 .mixedBoundary) 2316 = 3097919333059785 := by decide +kernel
private theorem v_1_mix_17 : value (helperReq 1 .mixedBoundary) 2317 = 3240663952231953 := by decide +kernel
private theorem v_1_jet_16 : value (helperReq 1 .jetBoundary) 2316 = 14126062529886732 := by decide +kernel
private theorem v_1_jet_17 : value (helperReq 1 .jetBoundary) 2317 = 14377730126289558 := by decide +kernel
private theorem v_2_two_16 : value (helperReq 2 .twoSlopes) 2316 = 22336946089350 := by decide +kernel
private theorem v_2_two_17 : value (helperReq 2 .twoSlopes) 2317 = 971848331058950 := by decide +kernel
private theorem v_2_seed_16 : value (helperReq 2 .seedBoundary) 2316 = 1613521083811284 := by decide +kernel
private theorem v_2_seed_17 : value (helperReq 2 .seedBoundary) 2317 = 2029635691759608 := by decide +kernel
private theorem v_2_mix_16 : value (helperReq 2 .mixedBoundary) 2316 = 12172944834234501 := by decide +kernel
private theorem v_2_mix_17 : value (helperReq 2 .mixedBoundary) 2317 = 12732160806488137 := by decide +kernel
private theorem v_2_jet_16 : value (helperReq 2 .jetBoundary) 2316 = 53218553408031414 := by decide +kernel
private theorem v_2_jet_17 : value (helperReq 2 .jetBoundary) 2317 = 54191033798381818 := by decide +kernel
private theorem v_3_two_16 : value (helperReq 3 .twoSlopes) 2316 = 245032084844176 := by decide +kernel
private theorem v_3_two_17 : value (helperReq 3 .twoSlopes) 2317 = 20822788727156727 := by decide +kernel
private theorem v_3_seed_16 : value (helperReq 3 .seedBoundary) 2316 = 65398345694134749 := by decide +kernel
private theorem v_3_seed_17 : value (helperReq 3 .seedBoundary) 2317 = 74563227725860486 := by decide +kernel
private theorem v_3_mix_16 : value (helperReq 3 .mixedBoundary) 2316 = 18149780329840936 := by decide +kernel
private theorem v_3_mix_17 : value (helperReq 3 .mixedBoundary) 2317 = 38735267865178097 := by decide +kernel
private theorem v_3_jet_16 : value (helperReq 3 .jetBoundary) 2316 = 1256808271231743160 := by decide +kernel
private theorem v_3_jet_17 : value (helperReq 3 .jetBoundary) 2317 = 1277928585403911885 := by decide +kernel
private theorem v_4_two_16 : value (helperReq 4 .twoSlopes) 2316 = 3354797802371609 := by decide +kernel
private theorem v_4_two_17 : value (helperReq 4 .twoSlopes) 2317 = 1338371680572873897 := by decide +kernel
private theorem v_4_seed_16 : value (helperReq 4 .seedBoundary) 2316 = 1283476206909680271 := by decide +kernel
private theorem v_4_seed_17 : value (helperReq 4 .seedBoundary) 2317 = 1890965108850513923 := by decide +kernel
private theorem v_4_mix_16 : value (helperReq 4 .mixedBoundary) 2316 = 17110101826328610120 := by decide +kernel
private theorem v_4_mix_17 : value (helperReq 4 .mixedBoundary) 2317 = 17930871765854919176 := by decide +kernel
private theorem v_4_jet_16 : value (helperReq 4 .jetBoundary) 2316 = 69030045447154774752 := by decide +kernel
private theorem v_4_jet_17 : value (helperReq 4 .jetBoundary) 2317 = 70401475207825071244 := by decide +kernel

private theorem pos_mono_of {r : Request} {a b : ℤ} (h1 : value r 2316 = a) (h2 : value r 2317 = b)
    (ha : 0 < a) (hab : a ≤ b) : 0 < value r 2316 ∧ value r 2316 ≤ value r 2317 := by
  rw [h1, h2]; exact ⟨ha, hab⟩

private theorem helper_pos_mono (k : Fin 5) (t : HelperTest) :
    0 < value (helperReq k t) 2316 ∧
      value (helperReq k t) 2316 ≤ value (helperReq k t) 2317 := by
  fin_cases k <;> cases t
  · exact pos_mono_of v_0_two_16 v_0_two_17 (by decide) (by decide)
  · exact pos_mono_of v_0_seed_16 v_0_seed_17 (by decide) (by decide)
  · exact pos_mono_of v_0_mix_16 v_0_mix_17 (by decide) (by decide)
  · exact pos_mono_of v_0_jet_16 v_0_jet_17 (by decide) (by decide)
  · exact pos_mono_of v_1_two_16 v_1_two_17 (by decide) (by decide)
  · exact pos_mono_of v_1_seed_16 v_1_seed_17 (by decide) (by decide)
  · exact pos_mono_of v_1_mix_16 v_1_mix_17 (by decide) (by decide)
  · exact pos_mono_of v_1_jet_16 v_1_jet_17 (by decide) (by decide)
  · exact pos_mono_of v_2_two_16 v_2_two_17 (by decide) (by decide)
  · exact pos_mono_of v_2_seed_16 v_2_seed_17 (by decide) (by decide)
  · exact pos_mono_of v_2_mix_16 v_2_mix_17 (by decide) (by decide)
  · exact pos_mono_of v_2_jet_16 v_2_jet_17 (by decide) (by decide)
  · exact pos_mono_of v_3_two_16 v_3_two_17 (by decide) (by decide)
  · exact pos_mono_of v_3_seed_16 v_3_seed_17 (by decide) (by decide)
  · exact pos_mono_of v_3_mix_16 v_3_mix_17 (by decide) (by decide)
  · exact pos_mono_of v_3_jet_16 v_3_jet_17 (by decide) (by decide)
  · exact pos_mono_of v_4_two_16 v_4_two_17 (by decide) (by decide)
  · exact pos_mono_of v_4_seed_16 v_4_seed_17 (by decide) (by decide)
  · exact pos_mono_of v_4_mix_16 v_4_mix_17 (by decide) (by decide)
  · exact pos_mono_of v_4_jet_16 v_4_jet_17 (by decide) (by decide)

theorem helper_surplus (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 33793) :
    P1_7.debit h (bankAt k (testCap k t)) <
      gain (bankAt k (testCap k t)).shape 179711 h (helperReserve k) t.slope t.excess t.seed := by
  have ⟨hpos, hmono⟩ := helper_pos_mono k t
  rw [req_val_eq k t 2316 (by decide)] at hpos hmono
  rw [req_val_eq k t 2317 (by decide)] at hmono
  exact surplus_positive _ 179711 2316 _ (helperReserve k) t.slope t.excess t.seed lo (by omega) hpos hmono

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 33793) :
    WidthGuard (helperBank k) 179711 h (helperReserve k) := by
  fin_cases k
  · exact width_at_height _ _ 2316 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2316 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2316 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2316 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2316 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)

theorem helper_test_width (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 33793) :
    WidthGuard (bankAt k (testCap k t)) 179711 h (helperReserve k) := by
  have hw := helper_width k lo hi
  fin_cases k <;> cases t <;> exact hw

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 33793) :
    helperCutoff k h + 2 * h * helperReserve k < (helperBank k).shape.m * 179711 :=
  Lower6960.FreeSource.buffered_fit (helperBank k) 179711 h (helperReserve k) (helper_width k lo hi)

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
    (lo : 2316 ≤ h) (hi : h ≤ 33793) (t : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : t.slope ≤ G.natDegree) (seed : t.seed ≤ seedDegree G)
    (excess : G.natDegree + t.excess ≤ jetDegree G) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q := by
  obtain ⟨Q, inside, avoids⟩ := crt_avoiding_row Crt word (bankAt k (testCap k t)) 179711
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
    (lo : 2316 ≤ h) (hi : h ≤ 33793) :
    ∃ P ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), P ≠ 0 := by
  have sup := crt_supply Crt word (helperBank k) 179711 (helperReserve k) 2 0 1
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
    (lo : 2316 ≤ h) (hi : h ≤ 33793) {G : Jet} (irr : Irreducible G)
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
    (lo : 2316 ≤ h) (hi : h ≤ 33793) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), G ∣ Q)
    (allH : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), H ∣ Q) : False := by
  have supply := crt_supply Crt word (helperBank k) 179711 (helperReserve k) 2 0 1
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
    (cutoffCount (helperBank k).shape 179711 h (helperReserve k))
    (by omega) (evaluated Crt word (helperBank k).shape) G H P g i cop gs hs gu hu np hP
    hUsmall hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word (helperBank k).shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH

end
end Koala6972.Band2316.Helper5
