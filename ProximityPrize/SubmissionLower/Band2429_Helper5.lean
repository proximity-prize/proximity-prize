import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.Z6969FastCeil
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Koala6978.Band2429.Helper5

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
  | ⟨0, _⟩ => 5523
  | ⟨1, _⟩ => 6721
  | ⟨2, _⟩ => 8918
  | ⟨3, _⟩ => 16868
  | ⟨4, _⟩ => 40650

def testCap (k : Fin 5) (t : HelperTest) : ℕ :=
  match k, t with
  | ⟨0, _⟩, .seedBoundary => 4813
  | ⟨1, _⟩, .seedBoundary => 5431
  | ⟨2, _⟩, .seedBoundary => 6938
  | ⟨3, _⟩, .seedBoundary => 12738
  | ⟨3, _⟩, .mixedBoundary => 16798
  | ⟨4, _⟩, .seedBoundary => 28350
  | ⟨4, _⟩, .mixedBoundary => 37950
  | k, _ => helperU k

def bankAt (k : Fin 5) (u : ℕ) : Bank :=
  match k with
  | ⟨0, _⟩ => ⟨⟨310, 430, 95, u⟩, 918657433600, 970134630⟩
  | ⟨1, _⟩ => ⟨⟨365, 506, 113, u⟩, 1507599056896, 1870272531⟩
  | ⟨2, _⟩ => ⟨⟨483, 670, 149, u⟩, 3473185177600, 5707728199⟩
  | ⟨3, _⟩ => ⟨⟨901, 1250, 280, u⟩, 22569516007424, 69141668633⟩
  | ⟨4, _⟩ => ⟨⟨2100, 2928, 662, u⟩, 288013660979200, 2088662039796⟩

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ :=
  cutoffCount (helperBank k).shape 179643 h (helperReserve k) - 1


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
  · exact bank_ok_fast 2100 2928 662 u 288013660979200 2088662039796 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) :=
  bankAt_ok k (helperU k)

private def helperReq (k : Fin 5) (t : HelperTest) : Request :=
  ⟨bankAt k (testCap k t), helperReserve k, t.slope, t.excess, t.seed⟩

private theorem req_val_eq (k : Fin 5) (t : HelperTest) (h : ℕ) (hi : h ≤ 2582) :
    value (helperReq k t) h =
      surplus (bankAt k (testCap k t)) 179643 h (helperReserve k) t.slope t.excess t.seed :=
  value_eq (helperReq k t) h (by fin_cases k <;> cases t <;> decide)
    (by
      have hJ : (helperReq k t).bank.shape.J ≤ 662 := by fin_cases k <;> cases t <;> decide
      omega)

private theorem v_0_two_0 : value (helperReq 0 .twoSlopes) 2447 = 195259638770360 := _root_.ZVol.value_ofFast _ 179643 2447 195259638770360 (by decide +kernel)
private theorem v_0_two_1 : value (helperReq 0 .twoSlopes) 2448 = 292977596058240 := _root_.ZVol.value_ofFast _ 179643 2448 292977596058240 (by decide +kernel)
private theorem v_0_seed_0 : value (helperReq 0 .seedBoundary) 2447 = 148307696425560 := _root_.ZVol.value_ofFast _ 179643 2447 148307696425560 (by decide +kernel)
private theorem v_0_seed_1 : value (helperReq 0 .seedBoundary) 2448 = 222522214554216 := _root_.ZVol.value_ofFast _ 179643 2448 222522214554216 (by decide +kernel)
private theorem v_0_mix_0 : value (helperReq 0 .mixedBoundary) 2447 = 1676728157468528 := _root_.ZVol.value_ofFast _ 179643 2447 1676728157468528 (by decide +kernel)
private theorem v_0_mix_1 : value (helperReq 0 .mixedBoundary) 2448 = 1775051537117952 := _root_.ZVol.value_ofFast _ 179643 2448 1775051537117952 (by decide +kernel)
private theorem v_0_jet_0 : value (helperReq 0 .jetBoundary) 2447 = 5532895249346744 := _root_.ZVol.value_ofFast _ 179643 2447 5532895249346744 (by decide +kernel)
private theorem v_0_jet_1 : value (helperReq 0 .jetBoundary) 2448 = 5632794504391296 := _root_.ZVol.value_ofFast _ 179643 2448 5632794504391296 (by decide +kernel)
private theorem v_1_two_0 : value (helperReq 1 .twoSlopes) 2447 = 396970766318723 := _root_.ZVol.value_ofFast _ 179643 2447 396970766318723 (by decide +kernel)
private theorem v_1_two_1 : value (helperReq 1 .twoSlopes) 2448 = 630322776080289 := _root_.ZVol.value_ofFast _ 179643 2448 630322776080289 (by decide +kernel)
private theorem v_1_seed_0 : value (helperReq 1 .seedBoundary) 2447 = 270566599078596 := _root_.ZVol.value_ofFast _ 179643 2447 270566599078596 (by decide +kernel)
private theorem v_1_seed_1 : value (helperReq 1 .seedBoundary) 2448 = 422958746162196 := _root_.ZVol.value_ofFast _ 179643 2448 422958746162196 (by decide +kernel)
private theorem v_1_mix_0 : value (helperReq 1 .mixedBoundary) 2447 = 1888616602526025 := _root_.ZVol.value_ofFast _ 179643 2447 1888616602526025 (by decide +kernel)
private theorem v_1_mix_1 : value (helperReq 1 .mixedBoundary) 2448 = 2122578193749057 := _root_.ZVol.value_ofFast _ 179643 2448 2122578193749057 (by decide +kernel)
private theorem v_1_jet_0 : value (helperReq 1 .jetBoundary) 2447 = 14606447294940363 := _root_.ZVol.value_ofFast _ 179643 2447 14606447294940363 (by decide +kernel)
private theorem v_1_jet_1 : value (helperReq 1 .jetBoundary) 2448 = 14845606201526049 := _root_.ZVol.value_ofFast _ 179643 2448 14845606201526049 (by decide +kernel)
private theorem v_2_two_0 : value (helperReq 2 .twoSlopes) 2447 = 1181528218438196 := _root_.ZVol.value_ofFast _ 179643 2447 1181528218438196 (by decide +kernel)
private theorem v_2_two_1 : value (helperReq 2 .twoSlopes) 2448 = 2105526853825164 := _root_.ZVol.value_ofFast _ 179643 2448 2105526853825164 (by decide +kernel)
private theorem v_2_seed_0 : value (helperReq 2 .seedBoundary) 2447 = 727532262083592 := _root_.ZVol.value_ofFast _ 179643 2447 727532262083592 (by decide +kernel)
private theorem v_2_seed_1 : value (helperReq 2 .seedBoundary) 2448 = 1286838579929478 := _root_.ZVol.value_ofFast _ 179643 2448 1286838579929478 (by decide +kernel)
private theorem v_2_mix_0 : value (helperReq 2 .mixedBoundary) 2447 = 4024967499985746 := _root_.ZVol.value_ofFast _ 179643 2447 4024967499985746 (by decide +kernel)
private theorem v_2_mix_1 : value (helperReq 2 .mixedBoundary) 2448 = 4950128145704364 := _root_.ZVol.value_ofFast _ 179643 2448 4950128145704364 (by decide +kernel)
private theorem v_2_jet_0 : value (helperReq 2 .jetBoundary) 2447 = 55947703270824584 := _root_.ZVol.value_ofFast _ 179643 2447 55947703270824584 (by decide +kernel)
private theorem v_2_jet_1 : value (helperReq 2 .jetBoundary) 2448 = 56894082852289356 := _root_.ZVol.value_ofFast _ 179643 2448 56894082852289356 (by decide +kernel)
private theorem v_3_two_0 : value (helperReq 3 .twoSlopes) 2447 = 13017460624763639 := _root_.ZVol.value_ofFast _ 179643 2447 13017460624763639 (by decide +kernel)
private theorem v_3_two_1 : value (helperReq 3 .twoSlopes) 2448 = 33747988112052696 := _root_.ZVol.value_ofFast _ 179643 2448 33747988112052696 (by decide +kernel)
private theorem v_3_seed_0 : value (helperReq 3 .seedBoundary) 2447 = 7849156853435936 := _root_.ZVol.value_ofFast _ 179643 2447 7849156853435936 (by decide +kernel)
private theorem v_3_seed_1 : value (helperReq 3 .seedBoundary) 2448 = 19671814867511784 := _root_.ZVol.value_ofFast _ 179643 2448 19671814867511784 (by decide +kernel)
private theorem v_3_mix_0 : value (helperReq 3 .mixedBoundary) 2447 = 14062376089436894 := _root_.ZVol.value_ofFast _ 179643 2447 14062376089436894 (by decide +kernel)
private theorem v_3_mix_1 : value (helperReq 3 .mixedBoundary) 2448 = 34621688926689696 := _root_.ZVol.value_ofFast _ 179643 2448 34621688926689696 (by decide +kernel)
private theorem v_3_jet_0 : value (helperReq 3 .jetBoundary) 2447 = 1350025805223361065 := _root_.ZVol.value_ofFast _ 179643 2447 1350025805223361065 (by decide +kernel)
private theorem v_3_jet_1 : value (helperReq 3 .jetBoundary) 2448 = 1371302719447306680 := _root_.ZVol.value_ofFast _ 179643 2448 1371302719447306680 (by decide +kernel)
private theorem v_4_two_0 : value (helperReq 4 .twoSlopes) 2447 = 424161786062885575 := _root_.ZVol.value_ofFast _ 179643 2447 424161786062885575 (by decide +kernel)
private theorem v_4_two_1 : value (helperReq 4 .twoSlopes) 2448 = 1939359983638007829 := _root_.ZVol.value_ofFast _ 179643 2448 1939359983638007829 (by decide +kernel)
private theorem v_4_seed_0 : value (helperReq 4 .seedBoundary) 2447 = 280911695619840049 := _root_.ZVol.value_ofFast _ 179643 2447 280911695619840049 (by decide +kernel)
private theorem v_4_seed_1 : value (helperReq 4 .seedBoundary) 2448 = 1018626997730732708 := _root_.ZVol.value_ofFast _ 179643 2448 1018626997730732708 (by decide +kernel)
private theorem v_4_mix_0 : value (helperReq 4 .mixedBoundary) 2447 = 421116389390729384 := _root_.ZVol.value_ofFast _ 179643 2447 421116389390729384 (by decide +kernel)
private theorem v_4_mix_1 : value (helperReq 4 .mixedBoundary) 2448 = 1746829817398490016 := _root_.ZVol.value_ofFast _ 179643 2448 1746829817398490016 (by decide +kernel)
private theorem v_4_jet_0 : value (helperReq 4 .jetBoundary) 2447 = 106979984513441771876 := _root_.ZVol.value_ofFast _ 179643 2447 106979984513441771876 (by decide +kernel)
private theorem v_4_jet_1 : value (helperReq 4 .jetBoundary) 2448 = 108544560880874134494 := _root_.ZVol.value_ofFast _ 179643 2448 108544560880874134494 (by decide +kernel)

private theorem pos_mono_of {r : Request} {a b : ℤ} (h1 : value r 2447 = a) (h2 : value r 2448 = b)
    (ha : 0 < a) (hab : a ≤ b) : 0 < value r 2447 ∧ value r 2447 ≤ value r 2448 := by
  rw [h1, h2]; exact ⟨ha, hab⟩

private theorem vals_ok (k : Fin 5) (t : HelperTest) :
    0 < value (helperReq k t) 2447 ∧
    value (helperReq k t) 2447 ≤ value (helperReq k t) 2448 := by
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

theorem helper_surplus (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2447 ≤ h) (hi : h ≤ 33929) :
    debit h (bankAt k (testCap k t)) <
      gain (bankAt k (testCap k t)).shape 179643 h (helperReserve k) t.slope t.excess t.seed := by
  have hv := vals_ok k t
  rw [req_val_eq k t 2447 (by decide), req_val_eq k t 2448 (by decide)] at hv
  exact surplus_positive _ _ 2447 _ _ _ _ _ lo (by
    have hJ : (bankAt k (testCap k t)).shape.J ≤ 662 := by fin_cases k <;> cases t <;> decide
    omega) hv.1 hv.2

theorem helper_test_width (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2447 ≤ h) (hi : h ≤ 33929) :
    WidthGuard (bankAt k (testCap k t)) 179643 h (helperReserve k) := by
  have w0 : WidthGuard (bankAt k (testCap k t)) 179643 2447 (helperReserve k) := by
    fin_cases k <;> cases t <;> unfold WidthGuard <;> decide +kernel
  have rfit : 2 * helperReserve k ≤ (bankAt k (testCap k t)).shape.B := by
    fin_cases k <;> cases t <;> decide
  exact width_at_height _ _ 2447 h _ lo (by omega) rfit w0

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2447 ≤ h) (hi : h ≤ 33929) :
    WidthGuard (helperBank k) 179643 h (helperReserve k) := by
  have w0 : WidthGuard (helperBank k) 179643 2447 (helperReserve k) := by
    fin_cases k <;> unfold WidthGuard <;> decide +kernel
  have rfit : 2 * helperReserve k ≤ (helperBank k).shape.B := by fin_cases k <;> decide
  exact width_at_height _ _ 2447 h _ lo (by omega) rfit w0

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2447 ≤ h) (hi : h ≤ 33929) :
    helperCutoff k h + 2 * h * helperReserve k < (helperBank k).shape.m * 179643 :=
  FreeSource.buffered_fit (helperBank k) 179643 h (helperReserve k) (helper_width k lo hi)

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
    (lo : 2447 ≤ h) (hi : h ≤ 33929) (t : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : t.slope ≤ G.natDegree) (seed : t.seed ≤ seedDegree G)
    (excess : G.natDegree + t.excess ≤ jetDegree G) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q := by
  obtain ⟨Q, inside, avoids⟩ := crt_avoiding_row Crt word (bankAt k (testCap k t)) 179643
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
    (lo : 2447 ≤ h) (hi : h ≤ 33929) :
    ∃ P ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), P ≠ 0 := by
  have sup := crt_supply Crt word (helperBank k) 179643 (helperReserve k) 2 0 1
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
    (lo : 2447 ≤ h) (hi : h ≤ 33929) {G : Jet} (irr : Irreducible G)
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
    (lo : 2447 ≤ h) (hi : h ≤ 33929) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), G ∣ Q)
    (allH : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), H ∣ Q) : False := by
  have supply := crt_supply Crt word (helperBank k) 179643 (helperReserve k) 2 0 1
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
    (cutoffCount (helperBank k).shape 179643 h (helperReserve k))
    (by omega) (evaluated Crt word (helperBank k).shape) G H P g i cop gs hs gu hu np hP
    hUsmall hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word (helperBank k).shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH

end
end Koala6978.Band2429.Helper5
