import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.Z6969FastCeil
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Koala6978.Band2581.Helper5

section Computable
open _root_.Lower6960 _root_.Research6969
open Lower6960.HelperSource
open Research6969.TransitionArithmetic (value value_eq)
open Research6966.FarSourceArithmetic (Request)
open P1_7 (Bank debit)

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
  | ⟨0, _⟩ => 3576
  | ⟨1, _⟩ => 4324
  | ⟨2, _⟩ => 5783
  | ⟨3, _⟩ => 11019
  | ⟨4, _⟩ => 25896

def testCap (k : Fin 5) (t : HelperTest) : ℕ :=
  match k, t with
  | k, _ => helperU k

def bankAt (k : Fin 5) (u : ℕ) : Bank :=
  match k with
  | ⟨0, _⟩ => ⟨⟨310, 430, 95, u⟩, 918657433600, 970134630⟩
  | ⟨1, _⟩ => ⟨⟨365, 506, 113, u⟩, 1507599056896, 1870272531⟩
  | ⟨2, _⟩ => ⟨⟨483, 670, 149, u⟩, 3473185177600, 5707728199⟩
  | ⟨3, _⟩ => ⟨⟨901, 1250, 280, u⟩, 22569516007424, 69141668633⟩
  | ⟨4, _⟩ => ⟨⟨2100, 2928, 645, u⟩, 282396798484480, 2046887686018⟩

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ :=
  cutoffCount (helperBank k).shape 179613 h (helperReserve k) - 1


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
  · exact bank_ok_fast 365 506 113 u 1507599056896 1870272531 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact bank_ok_fast 483 670 149 u 3473185177600 5707728199 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact bank_ok_fast 901 1250 280 u 22569516007424 69141668633 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact bank_ok_fast 2100 2928 645 u 282396798484480 2046887686018 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) :=
  bankAt_ok k (helperU k)

private def helperReq (k : Fin 5) (t : HelperTest) : Request :=
  ⟨bankAt k (testCap k t), helperReserve k, t.slope, t.excess, t.seed⟩

private theorem req_val_eq (k : Fin 5) (t : HelperTest) (h : ℕ) (hi : h ≤ 2755) :
    value (helperReq k t) h =
      surplus (bankAt k (testCap k t)) 179613 h (helperReserve k) t.slope t.excess t.seed :=
  value_eq (helperReq k t) h (by fin_cases k <;> cases t <;> decide)
    (by
      have hJ : (helperReq k t).bank.shape.J ≤ 645 := by fin_cases k <;> cases t <;> decide
      omega)

private theorem v_0_two_0 : value (helperReq 0 .twoSlopes) 2669 = 548824402024892 := _root_.ZVol.value_ofFast _ 179613 2669 548824402024892 (by decide +kernel)
private theorem v_0_two_1 : value (helperReq 0 .twoSlopes) 2670 = 587389571110440 := _root_.ZVol.value_ofFast _ 179613 2670 587389571110440 (by decide +kernel)
private theorem v_0_seed_0 : value (helperReq 0 .seedBoundary) 2669 = 7603336421669156 := _root_.ZVol.value_ofFast _ 179613 2669 7603336421669156 (by decide +kernel)
private theorem v_0_seed_1 : value (helperReq 0 .seedBoundary) 2670 = 7644544720023960 := _root_.ZVol.value_ofFast _ 179613 2670 7644544720023960 (by decide +kernel)
private theorem v_0_mix_0 : value (helperReq 0 .mixedBoundary) 2669 = 8398032356849282 := _root_.ZVol.value_ofFast _ 179613 2669 8398032356849282 (by decide +kernel)
private theorem v_0_mix_1 : value (helperReq 0 .mixedBoundary) 2670 = 8439538405648140 := _root_.ZVol.value_ofFast _ 179613 2670 8439538405648140 (by decide +kernel)
private theorem v_0_jet_0 : value (helperReq 0 .jetBoundary) 2669 = 2980481258048228 := _root_.ZVol.value_ofFast _ 179613 2669 2980481258048228 (by decide +kernel)
private theorem v_0_jet_1 : value (helperReq 0 .jetBoundary) 2670 = 3019957501264920 := _root_.ZVol.value_ofFast _ 179613 2670 3019957501264920 (by decide +kernel)
private theorem v_1_two_0 : value (helperReq 1 .twoSlopes) 2669 = 1169381000580503 := _root_.ZVol.value_ofFast _ 179613 2669 1169381000580503 (by decide +kernel)
private theorem v_1_two_1 : value (helperReq 1 .twoSlopes) 2670 = 1260302998805115 := _root_.ZVol.value_ofFast _ 179613 2670 1260302998805115 (by decide +kernel)
private theorem v_1_seed_0 : value (helperReq 1 .seedBoundary) 2669 = 17497440295603545 := _root_.ZVol.value_ofFast _ 179613 2669 17497440295603545 (by decide +kernel)
private theorem v_1_seed_1 : value (helperReq 1 .seedBoundary) 2670 = 17594479963103175 := _root_.ZVol.value_ofFast _ 179613 2670 17594479963103175 (by decide +kernel)
private theorem v_1_mix_0 : value (helperReq 1 .mixedBoundary) 2669 = 19501466097749535 := _root_.ZVol.value_ofFast _ 179613 2669 19501466097749535 (by decide +kernel)
private theorem v_1_mix_1 : value (helperReq 1 .mixedBoundary) 2670 = 19599256617928875 := _root_.ZVol.value_ofFast _ 179613 2670 19599256617928875 (by decide +kernel)
private theorem v_1_jet_0 : value (helperReq 1 .jetBoundary) 2669 = 7559372828895171 := _root_.ZVol.value_ofFast _ 179613 2669 7559372828895171 (by decide +kernel)
private theorem v_1_jet_1 : value (helperReq 1 .jetBoundary) 2670 = 7652688979172355 := _root_.ZVol.value_ofFast _ 179613 2670 7652688979172355 (by decide +kernel)
private theorem v_2_two_0 : value (helperReq 2 .twoSlopes) 2669 = 3991856166710462 := _root_.ZVol.value_ofFast _ 179613 2669 3991856166710462 (by decide +kernel)
private theorem v_2_two_1 : value (helperReq 2 .twoSlopes) 2670 = 4357585538891160 := _root_.ZVol.value_ofFast _ 179613 2670 4357585538891160 (by decide +kernel)
private theorem v_2_seed_0 : value (helperReq 2 .seedBoundary) 2669 = 68255170326243246 := _root_.ZVol.value_ofFast _ 179613 2669 68255170326243246 (by decide +kernel)
private theorem v_2_seed_1 : value (helperReq 2 .seedBoundary) 2670 = 68644977373268280 := _root_.ZVol.value_ofFast _ 179613 2670 68644977373268280 (by decide +kernel)
private theorem v_2_mix_0 : value (helperReq 2 .mixedBoundary) 2669 = 76639498341681552 := _root_.ZVol.value_ofFast _ 179613 2669 76639498341681552 (by decide +kernel)
private theorem v_2_mix_1 : value (helperReq 2 .mixedBoundary) 2670 = 77032446763009860 := _root_.ZVol.value_ofFast _ 179613 2670 77032446763009860 (by decide +kernel)
private theorem v_2_jet_0 : value (helperReq 2 .jetBoundary) 2669 = 29016691088121488 := _root_.ZVol.value_ofFast _ 179613 2669 29016691088121488 (by decide +kernel)
private theorem v_2_jet_1 : value (helperReq 2 .jetBoundary) 2670 = 29391796569302340 := _root_.ZVol.value_ofFast _ 179613 2670 29391796569302340 (by decide +kernel)
private theorem v_3_two_0 : value (helperReq 3 .twoSlopes) 2669 = 66579571295652244 := _root_.ZVol.value_ofFast _ 179613 2669 66579571295652244 (by decide +kernel)
private theorem v_3_two_1 : value (helperReq 3 .twoSlopes) 2670 = 74905795172490660 := _root_.ZVol.value_ofFast _ 179613 2670 74905795172490660 (by decide +kernel)
private theorem v_3_seed_0 : value (helperReq 3 .seedBoundary) 2669 = 1522344268347749334 := _root_.ZVol.value_ofFast _ 179613 2669 1522344268347749334 (by decide +kernel)
private theorem v_3_seed_1 : value (helperReq 3 .seedBoundary) 2670 = 1531215926730789360 := _root_.ZVol.value_ofFast _ 179613 2670 1531215926730789360 (by decide +kernel)
private theorem v_3_mix_0 : value (helperReq 3 .mixedBoundary) 2669 = 1727989785990377846 := _root_.ZVol.value_ofFast _ 179613 2669 1727989785990377846 (by decide +kernel)
private theorem v_3_mix_1 : value (helperReq 3 .mixedBoundary) 2670 = 1736938494024089520 := _root_.ZVol.value_ofFast _ 179613 2670 1736938494024089520 (by decide +kernel)
private theorem v_3_jet_0 : value (helperReq 3 .jetBoundary) 2669 = 686524006693001830 := _root_.ZVol.value_ofFast _ 179613 2669 686524006693001830 (by decide +kernel)
private theorem v_3_jet_1 : value (helperReq 3 .jetBoundary) 2670 = 695082506491682640 := _root_.ZVol.value_ofFast _ 179613 2670 695082506491682640 (by decide +kernel)
private theorem v_4_two_0 : value (helperReq 4 .twoSlopes) 2669 = 3635823492448617490 := _root_.ZVol.value_ofFast _ 179613 2669 3635823492448617490 (by decide +kernel)
private theorem v_4_two_1 : value (helperReq 4 .twoSlopes) 2670 = 4202268294661948896 := _root_.ZVol.value_ofFast _ 179613 2670 4202268294661948896 (by decide +kernel)
private theorem v_4_seed_0 : value (helperReq 4 .seedBoundary) 2669 = 97427855963352052459 := _root_.ZVol.value_ofFast _ 179613 2669 97427855963352052459 (by decide +kernel)
private theorem v_4_seed_1 : value (helperReq 4 .seedBoundary) 2670 = 98029756981450643610 := _root_.ZVol.value_ofFast _ 179613 2670 98029756981450643610 (by decide +kernel)
private theorem v_4_mix_0 : value (helperReq 4 .mixedBoundary) 2669 = 111638841863978320186 := _root_.ZVol.value_ofFast _ 179613 2669 111638841863978320186 (by decide +kernel)
private theorem v_4_mix_1 : value (helperReq 4 .mixedBoundary) 2670 = 112246633352879456892 := _root_.ZVol.value_ofFast _ 179613 2670 112246633352879456892 (by decide +kernel)
private theorem v_4_jet_0 : value (helperReq 4 .jetBoundary) 2669 = 39739208505402758270 := _root_.ZVol.value_ofFast _ 179613 2669 39739208505402758270 (by decide +kernel)
private theorem v_4_jet_1 : value (helperReq 4 .jetBoundary) 2670 = 40320061203236613012 := _root_.ZVol.value_ofFast _ 179613 2670 40320061203236613012 (by decide +kernel)

private theorem pos_mono_of {r : Request} {a b : ℤ} (h1 : value r 2669 = a) (h2 : value r 2670 = b)
    (ha : 0 < a) (hab : a ≤ b) : 0 < value r 2669 ∧ value r 2669 ≤ value r 2670 := by
  rw [h1, h2]; exact ⟨ha, hab⟩

private theorem vals_ok (k : Fin 5) (t : HelperTest) :
    0 < value (helperReq k t) 2669 ∧
    value (helperReq k t) 2669 ≤ value (helperReq k t) 2670 := by
  fin_cases k <;> cases t
  · exact pos_mono_of v_0_two_0 v_0_two_1 (by decide) (by decide)
  · exact pos_mono_of v_0_seed_0 v_0_seed_1 (by decide) (by decide)
  · exact pos_mono_of v_0_mix_0 v_0_mix_1 (by decide) (by decide)
  · exact pos_mono_of v_0_jet_0 v_0_jet_1 (by decide) (by decide)
  · exact pos_mono_of v_1_two_0 v_1_two_1 (by decide) (by decide)
  · exact pos_mono_of v_1_seed_0 v_1_seed_1 (by decide) (by decide)
  · exact pos_mono_of v_1_mix_0 v_1_mix_1 (by decide) (by decide)
  · exact pos_mono_of v_1_jet_0 v_1_jet_1 (by decide) (by decide)
  · exact pos_mono_of v_2_two_0 v_2_two_1 (by decide) (by decide)
  · exact pos_mono_of v_2_seed_0 v_2_seed_1 (by decide) (by decide)
  · exact pos_mono_of v_2_mix_0 v_2_mix_1 (by decide) (by decide)
  · exact pos_mono_of v_2_jet_0 v_2_jet_1 (by decide) (by decide)
  · exact pos_mono_of v_3_two_0 v_3_two_1 (by decide) (by decide)
  · exact pos_mono_of v_3_seed_0 v_3_seed_1 (by decide) (by decide)
  · exact pos_mono_of v_3_mix_0 v_3_mix_1 (by decide) (by decide)
  · exact pos_mono_of v_3_jet_0 v_3_jet_1 (by decide) (by decide)
  · exact pos_mono_of v_4_two_0 v_4_two_1 (by decide) (by decide)
  · exact pos_mono_of v_4_seed_0 v_4_seed_1 (by decide) (by decide)
  · exact pos_mono_of v_4_mix_0 v_4_mix_1 (by decide) (by decide)
  · exact pos_mono_of v_4_jet_0 v_4_jet_1 (by decide) (by decide)

theorem helper_surplus (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2669 ≤ h) (hi : h ≤ 33989) :
    debit h (bankAt k (testCap k t)) <
      gain (bankAt k (testCap k t)).shape 179613 h (helperReserve k) t.slope t.excess t.seed := by
  have hv := vals_ok k t
  rw [req_val_eq k t 2669 (by decide), req_val_eq k t 2670 (by decide)] at hv
  exact surplus_positive _ _ 2669 _ _ _ _ _ lo (by
    have hJ : (bankAt k (testCap k t)).shape.J ≤ 645 := by fin_cases k <;> cases t <;> decide
    omega) hv.1 hv.2

theorem helper_test_width (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2669 ≤ h) (hi : h ≤ 33989) :
    WidthGuard (bankAt k (testCap k t)) 179613 h (helperReserve k) := by
  have w0 : WidthGuard (bankAt k (testCap k t)) 179613 2669 (helperReserve k) := by
    fin_cases k <;> cases t <;> unfold WidthGuard <;> decide +kernel
  have rfit : 2 * helperReserve k ≤ (bankAt k (testCap k t)).shape.B := by
    fin_cases k <;> cases t <;> decide
  exact width_at_height _ _ 2669 h _ lo (by omega) rfit w0

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2669 ≤ h) (hi : h ≤ 33989) :
    WidthGuard (helperBank k) 179613 h (helperReserve k) := by
  have w0 : WidthGuard (helperBank k) 179613 2669 (helperReserve k) := by
    fin_cases k <;> unfold WidthGuard <;> decide +kernel
  have rfit : 2 * helperReserve k ≤ (helperBank k).shape.B := by fin_cases k <;> decide
  exact width_at_height _ _ 2669 h _ lo (by omega) rfit w0

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2669 ≤ h) (hi : h ≤ 33989) :
    helperCutoff k h + 2 * h * helperReserve k < (helperBank k).shape.m * 179613 :=
  FreeSource.buffered_fit (helperBank k) 179613 h (helperReserve k) (helper_width k lo hi)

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
    (lo : 2669 ≤ h) (hi : h ≤ 33989) (t : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : t.slope ≤ G.natDegree) (seed : t.seed ≤ seedDegree G)
    (excess : G.natDegree + t.excess ≤ jetDegree G) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q := by
  obtain ⟨Q, inside, avoids⟩ := crt_avoiding_row Crt word (bankAt k (testCap k t)) 179613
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
    (lo : 2669 ≤ h) (hi : h ≤ 33989) :
    ∃ P ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), P ≠ 0 := by
  have sup := crt_supply Crt word (helperBank k) 179613 (helperReserve k) 2 0 1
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
    (lo : 2669 ≤ h) (hi : h ≤ 33989) {G : Jet} (irr : Irreducible G)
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
    (lo : 2669 ≤ h) (hi : h ≤ 33989) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), G ∣ Q)
    (allH : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), H ∣ Q) : False := by
  have supply := crt_supply Crt word (helperBank k) 179613 (helperReserve k) 2 0 1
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
    (cutoffCount (helperBank k).shape 179613 h (helperReserve k))
    (by omega) (evaluated Crt word (helperBank k).shape) G H P g i cop gs hs gu hu np hP
    hUsmall hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word (helperBank k).shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH

end
end Koala6978.Band2581.Helper5
