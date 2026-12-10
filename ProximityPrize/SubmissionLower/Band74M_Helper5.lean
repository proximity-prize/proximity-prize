import ProximityPrize.SubmissionLower.Band74M_Banks
import ProximityPrize.SubmissionLower.Z6969Pack0558_74
import ProximityPrize.SubmissionLower.Z6969Pack0559_74
import ProximityPrize.SubmissionLower.Z6969FastCeil_74
import ProximityPrize.SubmissionLower.Z6969Pack0589_74

namespace Band74M

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Koala6974.Band74M.Helper5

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
  | ⟨4, _⟩ => 80

def helperU (k : Fin 5) : ℕ :=
  match k with
  | ⟨0, _⟩ => 8205
  | ⟨1, _⟩ => 9767
  | ⟨2, _⟩ => 13075
  | ⟨3, _⟩ => 23646
  | ⟨4, _⟩ => 69308

def testCap (k : Fin 5) (t : HelperTest) : ℕ :=
  match k, t with
  | ⟨0, _⟩, .seedBoundary => 2818
  | ⟨0, _⟩, .mixedBoundary => 2778
  | ⟨0, _⟩, .jetBoundary => 6205
  | ⟨1, _⟩, .seedBoundary => 3345
  | ⟨1, _⟩, .mixedBoundary => 3294
  | ⟨1, _⟩, .jetBoundary => 7397
  | ⟨2, _⟩, .seedBoundary => 4427
  | ⟨2, _⟩, .mixedBoundary => 4360
  | ⟨2, _⟩, .jetBoundary => 9805
  | ⟨3, _⟩, .seedBoundary => 8165
  | ⟨3, _⟩, .mixedBoundary => 8042
  | ⟨3, _⟩, .jetBoundary => 18047
  | ⟨4, _⟩, .seedBoundary => 24332
  | ⟨4, _⟩, .mixedBoundary => 23989
  | ⟨4, _⟩, .jetBoundary => 53594
  | k, _ => helperU k

def bankAt (k : Fin 5) (u : ℕ) : Bank :=
  match k with
  | ⟨0, _⟩ => ⟨⟨348,484,109,u⟩,1318908067840,1576951631⟩
  | ⟨1, _⟩ => ⟨⟨406,565,127,u⟩,2088343961600,2916998392⟩
  | ⟨2, _⟩ => ⟨⟨537,748,169,u⟩,4840816640000,8964378445⟩
  | ⟨3, _⟩ => ⟨⟨992,1382,311,u⟩,30308045946880,103611952207⟩
  | ⟨4, _⟩ => ⟨⟨2987,4164,936,u⟩,824539466956800,8497793046840⟩

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ := cutoffCount (helperBank k).shape 179691 h (helperReserve k) - 1

theorem bankAt_ok (k : Fin 5) (u : ℕ) : P3_7_1.BankOK (bankAt k u) := by
  fin_cases k
  · exact Koala6974.Band74M.Banks.bank_348_484_109 u
  · exact Koala6974.Band74M.Banks.bank_406_565_127 u
  · exact Koala6974.Band74M.Banks.bank_537_748_169 u
  · exact Koala6974.Band74M.Banks.bank_992_1382_311 u
  · exact Koala6974.Band74M.Banks.bank_2987_4164_936 u

theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) := bankAt_ok k (helperU k)

private def helperReq (k : Fin 5) (t : HelperTest) : Request :=
  ⟨bankAt k (testCap k t), helperReserve k, t.slope, t.excess, t.seed⟩

private theorem req_val_eq (k : Fin 5) (t : HelperTest) (h : ℕ) (hi : h ≤ 2290) :
    value (helperReq k t) h =
      surplus (bankAt k (testCap k t)) 179691 h (helperReserve k) t.slope t.excess t.seed :=
  value_eq (helperReq k t) h (by fin_cases k <;> cases t <;> decide)
    (by have hJ : (helperReq k t).bank.shape.J ≤ 936 := (by fin_cases k <;> cases t <;> decide); omega)

private theorem v_0_two_lo : value (helperReq 0 .twoSlopes) 2277 = 3741750052513 := by decide +kernel
private theorem v_0_two_hi : value (helperReq 0 .twoSlopes) 2278 = 323048076310047 := by decide +kernel
private theorem v_0_seed_lo : value (helperReq 0 .seedBoundary) 2277 = 1980391136394 := by decide +kernel
private theorem v_0_seed_hi : value (helperReq 0 .seedBoundary) 2278 = 39706316123116 := by decide +kernel
private theorem v_0_mix_lo : value (helperReq 0 .mixedBoundary) 2277 = 3144586968754 := by decide +kernel
private theorem v_0_mix_hi : value (helperReq 0 .mixedBoundary) 2278 = 39808211950556 := by decide +kernel
private theorem v_0_jet_lo : value (helperReq 0 .jetBoundary) 2277 = 3905362995864 := by decide +kernel
private theorem v_0_jet_hi : value (helperReq 0 .jetBoundary) 2278 = 186708351620416 := by decide +kernel

private theorem v_1_two_lo : value (helperReq 1 .twoSlopes) 2277 = 799281029655 := by decide +kernel
private theorem v_1_two_hi : value (helperReq 1 .twoSlopes) 2278 = 706461925307593 := by decide +kernel
private theorem v_1_seed_lo : value (helperReq 1 .seedBoundary) 2277 = 6244280423203 := by decide +kernel
private theorem v_1_seed_hi : value (helperReq 1 .seedBoundary) 2278 = 89197783234768 := by decide +kernel
private theorem v_1_mix_lo : value (helperReq 1 .mixedBoundary) 2277 = 6296882222400 := by decide +kernel
private theorem v_1_mix_hi : value (helperReq 1 .mixedBoundary) 2278 = 86742437047680 := by decide +kernel
private theorem v_1_jet_lo : value (helperReq 1 .jetBoundary) 2277 = 5220708886008 := by decide +kernel
private theorem v_1_jet_hi : value (helperReq 1 .jetBoundary) 2278 = 410667912914000 := by decide +kernel

private theorem v_2_two_lo : value (helperReq 2 .twoSlopes) 2277 = 19838726672772 := by decide +kernel
private theorem v_2_two_hi : value (helperReq 2 .twoSlopes) 2278 = 2890508032041098 := by decide +kernel
private theorem v_2_seed_lo : value (helperReq 2 .seedBoundary) 2277 = 575197860906 := by decide +kernel
private theorem v_2_seed_hi : value (helperReq 2 .seedBoundary) 2278 = 330683431843918 := by decide +kernel
private theorem v_2_mix_lo : value (helperReq 2 .mixedBoundary) 2277 = 7046720061495 := by decide +kernel
private theorem v_2_mix_hi : value (helperReq 2 .mixedBoundary) 2278 = 327451307161835 := by decide +kernel
private theorem v_2_jet_lo : value (helperReq 2 .jetBoundary) 2277 = 11035816567593 := by decide +kernel
private theorem v_2_jet_hi : value (helperReq 2 .jetBoundary) 2278 = 1630801322274707 := by decide +kernel

private theorem v_3_two_lo : value (helperReq 3 .twoSlopes) 2277 = 169516904764404 := by decide +kernel
private theorem v_3_two_hi : value (helperReq 3 .twoSlopes) 2278 = 56938670262932630 := by decide +kernel
private theorem v_3_seed_lo : value (helperReq 3 .seedBoundary) 2277 = 123301764442359 := by decide +kernel
private theorem v_3_seed_hi : value (helperReq 3 .seedBoundary) 2278 = 6912503900525381 := by decide +kernel
private theorem v_3_mix_lo : value (helperReq 3 .mixedBoundary) 2277 = 48655308639654 := by decide +kernel
private theorem v_3_mix_hi : value (helperReq 3 .mixedBoundary) 2278 = 6640536526601188 := by decide +kernel
private theorem v_3_jet_lo : value (helperReq 3 .jetBoundary) 2277 = 19764192758400 := by decide +kernel
private theorem v_3_jet_hi : value (helperReq 3 .jetBoundary) 2278 = 33209223352564992 := by decide +kernel

private theorem v_4_two_lo : value (helperReq 4 .twoSlopes) 2277 = 37049885625070197 := by decide +kernel
private theorem v_4_two_hi : value (helperReq 4 .twoSlopes) 2278 = 12945143509532490612 := by decide +kernel
private theorem v_4_seed_lo : value (helperReq 4 .seedBoundary) 2277 = 7471463424865680 := by decide +kernel
private theorem v_4_seed_hi : value (helperReq 4 .seedBoundary) 2278 = 1603445397935399016 := by decide +kernel
private theorem v_4_mix_lo : value (helperReq 4 .mixedBoundary) 2277 = 2202312572317935 := by decide +kernel
private theorem v_4_mix_hi : value (helperReq 4 .mixedBoundary) 2278 = 1556794195177257995 := by decide +kernel
private theorem v_4_jet_lo : value (helperReq 4 .jetBoundary) 2277 = 1148971394065248 := by decide +kernel
private theorem v_4_jet_hi : value (helperReq 4 .jetBoundary) 2278 = 7759942747170909362 := by decide +kernel

private theorem pos_mono_of {r : Request} {a b : ℤ} (h1 : value r 2277 = a) (h2 : value r 2278 = b)
    (ha : 0 < a) (hab : a ≤ b) : 0 < value r 2277 ∧ value r 2277 ≤ value r 2278 := by
  rw [h1, h2]; exact ⟨ha, hab⟩

private theorem helper_pos_mono (k : Fin 5) (t : HelperTest) :
    0 < value (helperReq k t) 2277 ∧ value (helperReq k t) 2277 ≤ value (helperReq k t) 2278 := by
  fin_cases k <;> cases t
  · exact pos_mono_of v_0_two_lo v_0_two_hi (by decide) (by decide)
  · exact pos_mono_of v_0_seed_lo v_0_seed_hi (by decide) (by decide)
  · exact pos_mono_of v_0_mix_lo v_0_mix_hi (by decide) (by decide)
  · exact pos_mono_of v_0_jet_lo v_0_jet_hi (by decide) (by decide)
  · exact pos_mono_of v_1_two_lo v_1_two_hi (by decide) (by decide)
  · exact pos_mono_of v_1_seed_lo v_1_seed_hi (by decide) (by decide)
  · exact pos_mono_of v_1_mix_lo v_1_mix_hi (by decide) (by decide)
  · exact pos_mono_of v_1_jet_lo v_1_jet_hi (by decide) (by decide)
  · exact pos_mono_of v_2_two_lo v_2_two_hi (by decide) (by decide)
  · exact pos_mono_of v_2_seed_lo v_2_seed_hi (by decide) (by decide)
  · exact pos_mono_of v_2_mix_lo v_2_mix_hi (by decide) (by decide)
  · exact pos_mono_of v_2_jet_lo v_2_jet_hi (by decide) (by decide)
  · exact pos_mono_of v_3_two_lo v_3_two_hi (by decide) (by decide)
  · exact pos_mono_of v_3_seed_lo v_3_seed_hi (by decide) (by decide)
  · exact pos_mono_of v_3_mix_lo v_3_mix_hi (by decide) (by decide)
  · exact pos_mono_of v_3_jet_lo v_3_jet_hi (by decide) (by decide)
  · exact pos_mono_of v_4_two_lo v_4_two_hi (by decide) (by decide)
  · exact pos_mono_of v_4_seed_lo v_4_seed_hi (by decide) (by decide)
  · exact pos_mono_of v_4_mix_lo v_4_mix_hi (by decide) (by decide)
  · exact pos_mono_of v_4_jet_lo v_4_jet_hi (by decide) (by decide)

theorem helper_surplus (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 33833) :
    P1_7.debit h (bankAt k (testCap k t)) <
      gain (bankAt k (testCap k t)).shape 179691 h (helperReserve k) t.slope t.excess t.seed := by
  have ⟨hpos, hmono⟩ := helper_pos_mono k t
  rw [req_val_eq k t 2277 (by decide)] at hpos hmono
  rw [req_val_eq k t 2278 (by decide)] at hmono
  exact surplus_positive _ 179691 2277 _ (helperReserve k) t.slope t.excess t.seed lo (by omega) hpos hmono

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 33833) :
    WidthGuard (helperBank k) 179691 h (helperReserve k) := by
  fin_cases k
  · exact width_at_height _ _ 2277 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2277 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2277 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2277 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
  · exact width_at_height _ _ 2277 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)

theorem helper_test_width (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 33833) :
    WidthGuard (bankAt k (testCap k t)) 179691 h (helperReserve k) := by
  have hw := helper_width k lo hi
  fin_cases k <;> cases t <;> exact hw

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 33833) :
    helperCutoff k h + 2 * h * helperReserve k < (helperBank k).shape.m * 179691 :=
  Lower6960.FreeSource.buffered_fit (helperBank k) 179691 h (helperReserve k) (helper_width k lo hi)

def auxBank1At (u : ℕ) : Bank := ⟨⟨435,606,130,u⟩,2479753789440,3719824310⟩
def aux1U : ℕ := 10321
def aux1Reserve : ℕ := 3
def auxBank1 : Bank := auxBank1At aux1U
def aux1Cutoff (h : ℕ) : ℕ := cutoffCount auxBank1.shape 179691 h aux1Reserve - 1

theorem auxBank1At_ok (u : ℕ) : P3_7_1.BankOK (auxBank1At u) := Koala6974.Band74M.Banks.bank_435_606_130 u
theorem aux1_bank_ok : P3_7_1.BankOK auxBank1 := auxBank1At_ok aux1U
private def reqAux1Two : Request := ⟨auxBank1, aux1Reserve, 2, 0, 1⟩
private theorem v_aux1_two_lo : value reqAux1Two 2277 = 12462393597366 := by decide +kernel
private theorem v_aux1_two_hi : value reqAux1Two 2278 = 941013628611070 := by decide +kernel

theorem aux1_surplus {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 33833) :
    P1_7.debit h auxBank1 < gain auxBank1.shape 179691 h aux1Reserve 2 0 1 := by
  have h83 : 0 < value reqAux1Two 2277 := by rw [v_aux1_two_lo]; decide
  have hmono : value reqAux1Two 2277 ≤ value reqAux1Two 2278 := by rw [v_aux1_two_lo, v_aux1_two_hi]; decide
  rw [value_eq reqAux1Two 2277 (by decide) (by decide)] at h83 hmono
  rw [value_eq reqAux1Two 2278 (by decide) (by decide)] at hmono
  exact surplus_positive _ 179691 2277 _ aux1Reserve 2 0 1 lo (by omega) h83 hmono

theorem aux1_width {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 33833) :
    WidthGuard auxBank1 179691 h aux1Reserve :=
  width_at_height _ _ 2277 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)

theorem aux1_cutoff_fit {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 33833) :
    aux1Cutoff h + 2 * h * aux1Reserve < auxBank1.shape.m * 179691 :=
  Lower6960.FreeSource.buffered_fit auxBank1 179691 h aux1Reserve (aux1_width lo hi)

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
    (lo : 2277 ≤ h) (hi : h ≤ 33833) (t : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : t.slope ≤ G.natDegree) (seed : t.seed ≤ seedDegree G)
    (excess : G.natDegree + t.excess ≤ jetDegree G) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q := by
  obtain ⟨Q, inside, avoids⟩ := crt_avoiding_row Crt word (bankAt k (testCap k t)) 179691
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
    (lo : 2277 ≤ h) (hi : h ≤ 33833) :
    ∃ P ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), P ≠ 0 := by
  have sup := crt_supply Crt word (helperBank k) 179691 (helperReserve k) 2 0 1
    (by omega) (by omega) (by decide) (helper_bank_ok k).nodes (helper_bank_ok k).moment.1
    (helper_bank_ok k).moment.2 (helper_width k lo hi) (by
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
    (lo : 2277 ≤ h) (hi : h ≤ 33833) {G : Jet} (irr : Irreducible G)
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
    (lo : 2277 ≤ h) (hi : h ≤ 33833) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), G ∣ Q)
    (allH : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), H ∣ Q) : False := by
  have supply := crt_supply Crt word (helperBank k) 179691 (helperReserve k) 2 0 1
    (by omega) (by omega) (by decide) (helper_bank_ok k).nodes (helper_bank_ok k).moment.1
    (helper_bank_ok k).moment.2 (helper_width k lo hi) (by
      have hs := helper_surplus k .twoSlopes lo hi
      fin_cases k <;> exact hs)
  obtain ⟨P, hP, np⟩ := helper_nonzero k Crt word lo hi
  have hpc (j i : ℕ) : ((P.coeff j).coeff i).totalDegree ≤ (helperBank k).shape.U := by
    by_cases zero : ((P.coeff j).coeff i) = 0
    · simp [zero]
    · exact (evaluated_shape Crt word hP j i zero).2.2
  have hUsmall : (helperBank k).shape.U < K1.p := by fin_cases k <;> decide
  exact HelperPrefix.not_two_common (helperBank k).shape h
    (cutoffCount (helperBank k).shape 179691 h (helperReserve k))
    (by omega) (evaluated Crt word (helperBank k).shape) G H P g i cop gs hs gu hu np hP
    hUsmall hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word (helperBank k).shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH

theorem aux1_nonzero {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2277 ≤ h) (hi : h ≤ 33833) :
    ∃ P ∈ evaluated Crt word auxBank1.shape (aux1Cutoff h), P ≠ 0 := by
  have sup := crt_supply Crt word auxBank1 179691 aux1Reserve 2 0 1
    (by omega) (by omega) (by decide) aux1_bank_ok.nodes aux1_bank_ok.moment.1
    aux1_bank_ok.moment.2 (aux1_width lo hi) (aux1_surplus lo hi)
  exact nonzero_of_supply Crt word auxBank1.shape _ (lt_of_le_of_lt (Nat.zero_le _) sup)

theorem aux1_not_two {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2277 ≤ h) (hi : h ≤ 33833) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word auxBank1.shape (aux1Cutoff h), G ∣ Q)
    (allH : ∀ Q ∈ evaluated Crt word auxBank1.shape (aux1Cutoff h), H ∣ Q) : False := by
  have supply := crt_supply Crt word auxBank1 179691 aux1Reserve 2 0 1
    (by omega) (by omega) (by decide) aux1_bank_ok.nodes aux1_bank_ok.moment.1
    aux1_bank_ok.moment.2 (aux1_width lo hi) (aux1_surplus lo hi)
  obtain ⟨P, hP, np⟩ := aux1_nonzero Crt word lo hi
  have hpc (j i : ℕ) : ((P.coeff j).coeff i).totalDegree ≤ auxBank1.shape.U := by
    by_cases zero : ((P.coeff j).coeff i) = 0
    · simp [zero]
    · exact (evaluated_shape Crt word hP j i zero).2.2
  exact HelperPrefix.not_two_common auxBank1.shape h
    (cutoffCount auxBank1.shape 179691 h aux1Reserve)
    (by omega) (evaluated Crt word auxBank1.shape) G H P g i cop gs hs gu hu np hP
    (by decide) hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word auxBank1.shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH

end
end Koala6974.Band74M.Helper5

end Band74M
