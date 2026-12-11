import ProximityPrize.SubmissionLower.Band2429_PairBanks
import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Z6969FastCeil
import ProximityPrize.SubmissionLower.Z6969FastHist
import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.Z6969Pack0589

set_option Elab.async true
-- merged module: Band2429_Helper5
section
set_option Elab.async true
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
  | ⟨0, _⟩ => Research6969.TransitionBanks.bank92 u
  | ⟨1, _⟩ => Research6969.TransitionBanks.bank112 u
  | ⟨2, _⟩ => Research6969.TransitionBanks.bank145 u
  | ⟨3, _⟩ => Research6969.TransitionBanks.bank210 u
  | ⟨4, _⟩ => Research6969.TransitionBanks.bank248 u

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ :=
  cutoffCount (helperBank k).shape 179662 h (helperReserve k) - 1

theorem bankAt_ok (k : Fin 5) (u : ℕ) : P3_7_1.BankOK (bankAt k u) := by
  fin_cases k
  · exact Research6969.TransitionBanks.rank92 u
  · exact Research6969.TransitionBanks.rank112 u
  · exact Research6969.TransitionBanks.rank145 u
  · exact Research6969.TransitionBanks.rank210 u
  · exact Research6969.TransitionBanks.rank248 u

theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) :=
  bankAt_ok k (helperU k)

private def helperReq (k : Fin 5) (t : HelperTest) : Request :=
  ⟨bankAt k (testCap k t), helperReserve k, t.slope, t.excess, t.seed⟩

private theorem req_val_eq (k : Fin 5) (t : HelperTest) (h : ℕ) (hi : h ≤ 2582) :
    value (helperReq k t) h =
      surplus (bankAt k (testCap k t)) 179662 h (helperReserve k) t.slope t.excess t.seed :=
  value_eq (helperReq k t) h (by fin_cases k <;> cases t <;> decide)
    (by
      have hJ : (helperReq k t).bank.shape.J ≤ 662 := by fin_cases k <;> cases t <;> decide
      omega)

private theorem v_0_two_0 : value (helperReq 0 .twoSlopes) 2429 = 1745420872300520 := by decide +kernel
private theorem v_0_two_1 : value (helperReq 0 .twoSlopes) 2430 = 1843138829588400 := by decide +kernel
private theorem v_0_seed_0 : value (helperReq 0 .seedBoundary) 2429 = 1325623251469956 := by decide +kernel
private theorem v_0_seed_1 : value (helperReq 0 .seedBoundary) 2430 = 1399837878474156 := by decide +kernel
private theorem v_0_mix_0 : value (helperReq 0 .mixedBoundary) 2429 = 3215991788490896 := by decide +kernel
private theorem v_0_mix_1 : value (helperReq 0 .mixedBoundary) 2430 = 3314315168140320 := by decide +kernel
private theorem v_0_jet_0 : value (helperReq 0 .jetBoundary) 2429 = 7043793123256808 := by decide +kernel
private theorem v_0_jet_1 : value (helperReq 0 .jetBoundary) 2430 = 7143692378301360 := by decide +kernel
private theorem v_1_two_0 : value (helperReq 1 .twoSlopes) 2429 = 4244444982912920 := by decide +kernel
private theorem v_1_two_1 : value (helperReq 1 .twoSlopes) 2430 = 4477796992674486 := by decide +kernel
private theorem v_1_seed_0 : value (helperReq 1 .seedBoundary) 2429 = 2783026615096056 := by decide +kernel
private theorem v_1_seed_1 : value (helperReq 1 .seedBoundary) 2430 = 2935418762179656 := by decide +kernel
private theorem v_1_mix_0 : value (helperReq 1 .mixedBoundary) 2429 = 5725118352813834 := by decide +kernel
private theorem v_1_mix_1 : value (helperReq 1 .mixedBoundary) 2430 = 5959079944036866 := by decide +kernel
private theorem v_1_jet_0 : value (helperReq 1 .jetBoundary) 2429 = 18349397368700400 := by decide +kernel
private theorem v_1_jet_1 : value (helperReq 1 .jetBoundary) 2430 = 18588556275286086 := by decide +kernel
private theorem v_2_two_0 : value (helperReq 2 .twoSlopes) 2429 = 17212356523758272 := by decide +kernel
private theorem v_2_two_1 : value (helperReq 2 .twoSlopes) 2430 = 18136355159145240 := by decide +kernel
private theorem v_2_seed_0 : value (helperReq 2 .seedBoundary) 2429 = 10431002306957994 := by decide +kernel
private theorem v_2_seed_1 : value (helperReq 2 .seedBoundary) 2430 = 10990308624803880 := by decide +kernel
private theorem v_2_mix_0 : value (helperReq 2 .mixedBoundary) 2429 = 20034879619336122 := by decide +kernel
private theorem v_2_mix_1 : value (helperReq 2 .mixedBoundary) 2430 = 20960040265054740 := by decide +kernel
private theorem v_2_jet_0 : value (helperReq 2 .jetBoundary) 2429 = 71575674546744188 := by decide +kernel
private theorem v_2_jet_1 : value (helperReq 2 .jetBoundary) 2430 = 72522054128208960 := by decide +kernel
private theorem v_3_two_0 : value (helperReq 3 .twoSlopes) 2429 = 400322398878936548 := by decide +kernel
private theorem v_3_two_1 : value (helperReq 3 .twoSlopes) 2430 = 421052926366225605 := by decide +kernel
private theorem v_3_seed_0 : value (helperReq 3 .seedBoundary) 2429 = 228724326908900582 := by decide +kernel
private theorem v_3_seed_1 : value (helperReq 3 .seedBoundary) 2430 = 240546987432462155 := by decide +kernel
private theorem v_3_mix_0 : value (helperReq 3 .mixedBoundary) 2429 = 398151259594442858 := by decide +kernel
private theorem v_3_mix_1 : value (helperReq 3 .mixedBoundary) 2430 = 418710572431695660 := by decide +kernel
private theorem v_3_jet_0 : value (helperReq 3 .jetBoundary) 2429 = 1727495782217715930 := by decide +kernel
private theorem v_3_jet_1 : value (helperReq 3 .jetBoundary) 2430 = 1748772696441661545 := by decide +kernel
private theorem v_4_two_0 : value (helperReq 4 .twoSlopes) 2429 = 29844824852881472107 := by decide +kernel
private theorem v_4_two_1 : value (helperReq 4 .twoSlopes) 2430 = 31359990212788887726 := by decide +kernel
private theorem v_4_seed_0 : value (helperReq 4 .seedBoundary) 2429 = 14589198537378482328 := by decide +kernel
private theorem v_4_seed_1 : value (helperReq 4 .seedBoundary) 2430 = 15326897905826119630 := by decide +kernel
private theorem v_4_mix_0 : value (helperReq 4 .mixedBoundary) 2429 = 26052378673743255608 := by decide +kernel
private theorem v_4_mix_1 : value (helperReq 4 .mixedBoundary) 2430 = 27378092101751016240 := by decide +kernel
private theorem v_4_jet_0 : value (helperReq 4 .jetBoundary) 2429 = 135604583705323492352 := by decide +kernel
private theorem v_4_jet_1 : value (helperReq 4 .jetBoundary) 2430 = 137169160072755854970 := by decide +kernel

private theorem pos_mono_of {r : Request} {a b : ℤ} (h1 : value r 2429 = a) (h2 : value r 2430 = b)
    (ha : 0 < a) (hab : a ≤ b) : 0 < value r 2429 ∧ value r 2429 ≤ value r 2430 := by
  rw [h1, h2]; exact ⟨ha, hab⟩

private theorem vals_ok (k : Fin 5) (t : HelperTest) :
    0 < value (helperReq k t) 2429 ∧
    value (helperReq k t) 2429 ≤ value (helperReq k t) 2430 := by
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

theorem helper_surplus (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 33911) :
    debit h (bankAt k (testCap k t)) <
      gain (bankAt k (testCap k t)).shape 179662 h (helperReserve k) t.slope t.excess t.seed := by
  have hv := vals_ok k t
  rw [req_val_eq k t 2429 (by decide), req_val_eq k t 2430 (by decide)] at hv
  exact surplus_positive _ _ 2429 _ _ _ _ _ lo (by
    have hJ : (bankAt k (testCap k t)).shape.J ≤ 662 := by fin_cases k <;> cases t <;> decide
    omega) hv.1 hv.2

theorem helper_test_width (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 33911) :
    WidthGuard (bankAt k (testCap k t)) 179662 h (helperReserve k) := by
  have w0 : WidthGuard (bankAt k (testCap k t)) 179662 2429 (helperReserve k) := by
    fin_cases k <;> cases t <;> unfold WidthGuard <;> decide +kernel
  have rfit : 2 * helperReserve k ≤ (bankAt k (testCap k t)).shape.B := by
    fin_cases k <;> cases t <;> decide
  exact width_at_height _ _ 2429 h _ lo (by omega) rfit w0

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 33911) :
    WidthGuard (helperBank k) 179662 h (helperReserve k) := by
  have w0 : WidthGuard (helperBank k) 179662 2429 (helperReserve k) := by
    fin_cases k <;> unfold WidthGuard <;> decide +kernel
  have rfit : 2 * helperReserve k ≤ (helperBank k).shape.B := by fin_cases k <;> decide
  exact width_at_height _ _ 2429 h _ lo (by omega) rfit w0

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 33911) :
    helperCutoff k h + 2 * h * helperReserve k < (helperBank k).shape.m * 179662 :=
  FreeSource.buffered_fit (helperBank k) 179662 h (helperReserve k) (helper_width k lo hi)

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
    (lo : 2429 ≤ h) (hi : h ≤ 33911) (t : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : t.slope ≤ G.natDegree) (seed : t.seed ≤ seedDegree G)
    (excess : G.natDegree + t.excess ≤ jetDegree G) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q := by
  obtain ⟨Q, inside, avoids⟩ := crt_avoiding_row Crt word (bankAt k (testCap k t)) 179662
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
    (lo : 2429 ≤ h) (hi : h ≤ 33911) :
    ∃ P ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), P ≠ 0 := by
  have sup := crt_supply Crt word (helperBank k) 179662 (helperReserve k) 2 0 1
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
    (lo : 2429 ≤ h) (hi : h ≤ 33911) {G : Jet} (irr : Irreducible G)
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
    (lo : 2429 ≤ h) (hi : h ≤ 33911) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), G ∣ Q)
    (allH : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), H ∣ Q) : False := by
  have supply := crt_supply Crt word (helperBank k) 179662 (helperReserve k) 2 0 1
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
    (cutoffCount (helperBank k).shape 179662 h (helperReserve k))
    (by omega) (evaluated Crt word (helperBank k).shape) G H P g i cop gs hs gu hu np hP
    hUsmall hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word (helperBank k).shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH

end
end Koala6978.Band2429.Helper5

end

-- merged module: Band2429_HelperForbid
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Koala6978.Band2429.HelperForbid
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969
open PhysicalWindow
open Koala6978.Band2429.Helper5 (bankAt helperBank helperReserve helperU helperCutoff bankAt_ok helper_bank_ok)
open Research6966
open scoped Classical

def forbidCutoff (k : Fin 5) (a : ℕ) : ℕ :=
  match k.val, a with
  | 0, 2 => 55
  | 0, 3 => 50
  | 0, 4 => 43
  | 0, 5 => 33
  | 0, 6 => 21
  | 0, 7 => 5
  | 1, 2 => 57
  | 1, 3 => 51
  | 1, 4 => 43
  | 1, 5 => 34
  | 1, 6 => 21
  | 1, 7 => 4
  | 2, 2 => 57
  | 2, 3 => 51
  | 2, 4 => 44
  | 2, 5 => 34
  | 2, 6 => 21
  | 2, 7 => 4
  | 3, 2 => 57
  | 3, 3 => 52
  | 3, 4 => 44
  | 3, 5 => 34
  | 3, 6 => 21
  | 3, 7 => 4
  | 4, 2 => 57
  | 4, 3 => 53
  | 4, 4 => 45
  | 4, 5 => 35
  | 4, 6 => 21
  | 4, 7 => 3
  | _, _ => 57

theorem avoiding_of_tri_cover (req : Request) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - 2580) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179662 2429 req.reserve)
    (hcov : Cover (Triangular req) 2580 2429 ends)
    {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hdeg : req.jet ≤ jetDegree G)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hseed : req.seed ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G ∣ Q := by
  obtain ⟨a, b, ha, hb, hble, htri⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179662 2429 h req.reserve
    lo (hi.trans (by decide)) hres hw
  have hnz : 0 < req.top h := (Nat.zero_le _).trans_lt hwide
  have hpos := triangle_positive req hp ha hb (hJ.trans_le (by omega)) (by omega) htri
  by_contra all
  push Not at all
  exact HelperAvoidance.triangle_contradiction hp hl Crt word req.bank M irr.ne_zero
    hdeg (hsl ▸ sl) hwt hseed hr.moment.2 hnz hwide.le hr.nodes hr.moment.1 hpos fun W hW P hP => by
      apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr sl us hU _ P hP
      rw [RectangularHelperShift.all_axes]; exact all

private theorem raw_wt_ge {h a : ℕ} {D : PoleData h} {Crt : CRTLift D}
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (hi : h ≤ 2580)
    (sl : G.natDegree = 1) (ha : a ≤ jetDegree G) :
    a * 128491 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw := by
  have h1 := HelperWeightCap.weight_lower M irr.ne_zero (131071 - h) (by omega)
  rw [sl] at h1
  have hmono : 128491 * jetDegree G ≤ (131071 - h) * jetDegree G := Nat.mul_le_mul_right _ (by omega)
  have h2 : 128491 * a ≤ 128491 * jetDegree G := Nat.mul_le_mul_left _ ha
  have h3 : a * 128491 = 128491 * a := Nat.mul_comm _ _
  omega

private def req_0_2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 256981, 55⟩
private theorem cov_0_2 : Cover (Triangular req_0_2) 2580 2429 [2433, 2451, 2519, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 385472, 50⟩
private theorem cov_0_3 : Cover (Triangular req_0_3) 2580 2429 [2445, 2509, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 513963, 43⟩
private theorem cov_0_4 : Cover (Triangular req_0_4) 2580 2429 [2444, 2504, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 642454, 33⟩
private theorem cov_0_5 : Cover (Triangular req_0_5) 2580 2429 [2432, 2447, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 770945, 21⟩
private theorem cov_0_6 : Cover (Triangular req_0_6) 2580 2429 [2439, 2480, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 899436, 5⟩
private theorem cov_0_7 : Cover (Triangular req_0_7) 2580 2429 [2438, 2475, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 385472, 51⟩
private theorem cov_1_3 : Cover (Triangular req_1_3) 2580 2429 [2443, 2496, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 513963, 43⟩
private theorem cov_1_4 : Cover (Triangular req_1_4) 2580 2429 [2431, 2442, 2481, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 642454, 34⟩
private theorem cov_1_5 : Cover (Triangular req_1_5) 2580 2429 [2441, 2488, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 770945, 21⟩
private theorem cov_1_6 : Cover (Triangular req_1_6) 2580 2429 [2442, 2492, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 899436, 4⟩
private theorem cov_1_7 : Cover (Triangular req_1_7) 2580 2429 [2439, 2478, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 385472, 51⟩
private theorem cov_2_3 : Cover (Triangular req_2_3) 2580 2429 [2434, 2454, 2521, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 513963, 44⟩
private theorem cov_2_4 : Cover (Triangular req_2_4) 2580 2429 [2438, 2472, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 642454, 34⟩
private theorem cov_2_5 : Cover (Triangular req_2_5) 2580 2429 [2433, 2450, 2507, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 770945, 21⟩
private theorem cov_2_6 : Cover (Triangular req_2_6) 2580 2429 [2434, 2454, 2521, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 899436, 4⟩
private theorem cov_2_7 : Cover (Triangular req_2_7) 2580 2429 [2431, 2441, 2474, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 385472, 52⟩
private theorem cov_3_3 : Cover (Triangular req_3_3) 2580 2429 [2442, 2485, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 513963, 44⟩
private theorem cov_3_4 : Cover (Triangular req_3_4) 2580 2429 [2434, 2452, 2508, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 642454, 34⟩
private theorem cov_3_5 : Cover (Triangular req_3_5) 2580 2429 [2432, 2445, 2485, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 770945, 21⟩
private theorem cov_3_6 : Cover (Triangular req_3_6) 2580 2429 [2436, 2461, 2538, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 899436, 4⟩
private theorem cov_3_7 : Cover (Triangular req_3_7) 2580 2429 [2436, 2461, 2538, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 385472, 53⟩
private theorem cov_4_3 : Cover (Triangular req_4_3) 2580 2429 [2442, 2483, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 513963, 45⟩
private theorem cov_4_4 : Cover (Triangular req_4_4) 2580 2429 [2438, 2467, 2552, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 642454, 35⟩
private theorem cov_4_5 : Cover (Triangular req_4_5) 2580 2429 [2441, 2479, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 770945, 21⟩
private theorem cov_4_6 : Cover (Triangular req_4_6) 2580 2429 [2440, 2475, 2578, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 899436, 3⟩
private theorem cov_4_7 : Cover (Triangular req_4_7) 2580 2429 [2437, 2464, 2543, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)

theorem seed_lt_forbidCutoff (k : Fin 5) {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha2 : 2 ≤ jetDegree G) (ha7 : jetDegree G ≤ 7)
    (hcom : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), G ∣ Q) :
    seedDegree G < forbidCutoff k (jetDegree G) := by
  by_contra hge
  push Not at hge
  generalize ha : jetDegree G = a at ha2 ha7 hge
  rcases k with ⟨kv, hkv⟩
  interval_cases kv <;> interval_cases a
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_2 [2433, 2451, 2519, 2580] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_2; decide +kernel) cov_0_2 lo hi Crt word M irr (by omega) us (by change 2 ≤ _; omega) (raw_wt_ge (a := 2) M irr hi sl (by omega)) (by change 55 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_3 [2445, 2509, 2580] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_3; decide +kernel) cov_0_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 50 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_4 [2444, 2504, 2580] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_4; decide +kernel) cov_0_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 43 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_5 [2432, 2447, 2503, 2580] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_5; decide +kernel) cov_0_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 33 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_6 [2439, 2480, 2580] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_6; decide +kernel) cov_0_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 21 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_7 [2438, 2475, 2580] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_7; decide +kernel) cov_0_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 5 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · have hcaps := Koala6978.Band2429.Helper5.helper_common_caps 1 Crt word (by omega) (by omega) irr us (by omega) hcom; change 57 ≤ _ at hge; omega
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_3 [2443, 2496, 2580] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_3; decide +kernel) cov_1_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 51 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_4 [2431, 2442, 2481, 2580] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_4; decide +kernel) cov_1_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 43 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_5 [2441, 2488, 2580] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_5; decide +kernel) cov_1_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 34 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_6 [2442, 2492, 2580] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_6; decide +kernel) cov_1_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 21 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_7 [2439, 2478, 2580] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_7; decide +kernel) cov_1_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 4 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · have hcaps := Koala6978.Band2429.Helper5.helper_common_caps 2 Crt word (by omega) (by omega) irr us (by omega) hcom; change 57 ≤ _ at hge; omega
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_3 [2434, 2454, 2521, 2580] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_3; decide +kernel) cov_2_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 51 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_4 [2438, 2472, 2580] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_4; decide +kernel) cov_2_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 44 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_5 [2433, 2450, 2507, 2580] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_5; decide +kernel) cov_2_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 34 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_6 [2434, 2454, 2521, 2580] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_6; decide +kernel) cov_2_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 21 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_7 [2431, 2441, 2474, 2580] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_7; decide +kernel) cov_2_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 4 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · have hcaps := Koala6978.Band2429.Helper5.helper_common_caps 3 Crt word (by omega) (by omega) irr us (by omega) hcom; change 57 ≤ _ at hge; omega
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_3 [2442, 2485, 2580] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_3; decide +kernel) cov_3_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 52 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_4 [2434, 2452, 2508, 2580] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_4; decide +kernel) cov_3_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 44 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_5 [2432, 2445, 2485, 2580] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_5; decide +kernel) cov_3_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 34 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_6 [2436, 2461, 2538, 2580] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_6; decide +kernel) cov_3_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 21 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_7 [2436, 2461, 2538, 2580] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_7; decide +kernel) cov_3_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 4 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · have hcaps := Koala6978.Band2429.Helper5.helper_common_caps 4 Crt word (by omega) (by omega) irr us (by omega) hcom; change 57 ≤ _ at hge; omega
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_3 [2442, 2483, 2580] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_3; decide +kernel) cov_4_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 53 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_4 [2438, 2467, 2552, 2580] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_4; decide +kernel) cov_4_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 45 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_5 [2441, 2479, 2580] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_5; decide +kernel) cov_4_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 35 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_6 [2440, 2475, 2578, 2580] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_6; decide +kernel) cov_4_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 21 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_7 [2437, 2464, 2543, 2580] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_7; decide +kernel) cov_4_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 3 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))

/-! ### T1 (`a ≥ 2, s ≥ 1`) Helper Shrinking -/

def t1U (k : Fin 5) : ℕ :=
  match k.val with
  | 0 => 4932
  | 1 => 5968
  | 2 => 7928
  | 3 => 14953
  | _ => 35866

theorem t1U_le (k : Fin 5) : t1U k ≤ helperU k := by
  fin_cases k <;> decide

private theorem shrink_core (k : Fin 5) (u deg wt sd : ℕ) (ends : List ℕ)
    (hu : u ≤ helperU k) (hJ : (bankAt k u).shape.J < 131071 - 2580)
    (hU : (bankAt k u).shape.U < K1.p)
    (hres : 2 * helperReserve k ≤ (bankAt k u).shape.B)
    (hw : Lower6960.HelperSource.WidthGuard (bankAt k u) 179662 2429 (helperReserve k))
    (hcov : Cover (Triangular ⟨bankAt k u, helperReserve k, deg + 1, 2, wt + 128490, sd + 1⟩) 2580 2429 ends)
    {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt k u).shape (helperCutoff k h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt k u).shape (helperCutoff k h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt k u).shape (helperCutoff k h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt k u).shape (helperCutoff k h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  obtain ⟨a, b, ha, hb, hble, htri⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := Lower6960.HelperSource.width_at_height (bankAt k u) 179662 2429 h (helperReserve k)
    lo (hi.trans (by decide)) hres hw
  have hcut : (⟨bankAt k u, helperReserve k, deg + 1, 2, wt + 128490, sd + 1⟩ : Request).top h - 1 =
      helperCutoff k h := by
    fin_cases k <;> rfl
  have hsub : evaluated Crt word (bankAt k u).shape (helperCutoff k h) ≤
      evaluated Crt word (helperBank k).shape (helperCutoff k h) := by
    intro Q hQ
    have hm : (bankAt k u).shape.m = (helperBank k).shape.m := by fin_cases k <;> rfl
    have hB : (bankAt k u).shape.B = (helperBank k).shape.B := by fin_cases k <;> rfl
    have hJeq : (bankAt k u).shape.J = (helperBank k).shape.J := by fin_cases k <;> rfl
    have hUle : (bankAt k u).shape.U ≤ (helperBank k).shape.U := by fin_cases k <;> exact hu
    exact K1_14_1.evaluated_mono Crt word (by rw [hm]) (by rw [hB]) (by rw [hJeq]) hUle le_rfl hQ
  have hcom : PrefixRows.Common (evaluated Crt word (bankAt k u).shape (helperCutoff k h)) G :=
    ⟨common.1, common.2.1, common.2.2.1, fun Q hQ => common.2.2.2 Q (hsub hQ)⟩
  have hnz := Lower6960.Prefix6969KnownHelper.restricted_nonzero
    ⟨bankAt k u, helperReserve k, deg + 1, 2, wt + 128490, sd + 1⟩
    hp hl ha hb (hJ.trans_le (by omega)) (by dsimp; omega) htri (bankAt_ok k u) hwide Crt word
  have huniq := Lower6960.Prefix6969KnownHelper.known_unique (bankAt k u) (helperReserve k)
    deg wt sd 128490 hp hl ha hb (hJ.trans_le (by omega)) (bankAt_ok k u) hU hwide htri
    Crt word phys (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hcom)
    jd wd ud (by omega)
  refine ⟨hcom, ?_, ?_⟩
  · simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hnz
  · intro Q₁ Q₂ hQ₁ hQ₂ hcop
    exact huniq Q₁ Q₂ (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hQ₁)
      (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hQ₂) hcop

private def req_t1_0 : Request := ⟨bankAt 0 4932, helperReserve 0, 3, 2, 385471, 2⟩
private theorem cov_t1_0 : Cover (Triangular req_t1_0) 2580 2429 [2429, 2432, 2443, 2484, 2580] :=
  Opt6972FastCover.triangleCover (by decide +kernel)
private def req_t1_1 : Request := ⟨bankAt 1 5968, helperReserve 1, 3, 2, 385471, 2⟩
private theorem cov_t1_1 : Cover (Triangular req_t1_1) 2580 2429 [2429, 2432, 2443, 2482, 2580] :=
  Opt6972FastCover.triangleCover (by decide +kernel)
private def req_t1_2 : Request := ⟨bankAt 2 7928, helperReserve 2, 3, 2, 385471, 2⟩
private theorem cov_t1_2 : Cover (Triangular req_t1_2) 2580 2429 [2429, 2432, 2442, 2475, 2580] :=
  Opt6972FastCover.triangleCover (by decide +kernel)
private def req_t1_3 : Request := ⟨bankAt 3 14953, helperReserve 3, 3, 2, 385471, 2⟩
private theorem cov_t1_3 : Cover (Triangular req_t1_3) 2580 2429 [2429, 2432, 2441, 2468, 2551, 2580] :=
  Opt6972FastCover.triangleCover (by decide +kernel)
private def req_t1_4 : Request := ⟨bankAt 4 35866, helperReserve 4, 3, 2, 385471, 2⟩
private theorem cov_t1_4 : Cover (Triangular req_t1_4) 2580 2429 [2429, 2431, 2437, 2455, 2507, 2580] :=
  Opt6972FastCover.triangleCover (by decide +kernel)

theorem shrunk_t1 (k : Fin 5) {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (sl : G.natDegree = 1) (ha2 : 2 ≤ jetDegree G) (hs1 : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt k (t1U k)).shape (helperCutoff k h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt k (t1U k)).shape (helperCutoff k h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt k (t1U k)).shape (helperCutoff k h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt k (t1U k)).shape (helperCutoff k h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hwt : 256981 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    raw_wt_ge (a := 2) phys com.1 hi sl ha2
  fin_cases k
  · exact shrink_core 0 4932 2 256981 1 [2429, 2432, 2443, 2484, 2580] (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_t1_0 lo hi Crt word phys com ha2 hwt hs1
  · exact shrink_core 1 5968 2 256981 1 [2429, 2432, 2443, 2482, 2580] (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_t1_1 lo hi Crt word phys com ha2 hwt hs1
  · exact shrink_core 2 7928 2 256981 1 [2429, 2432, 2442, 2475, 2580] (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_t1_2 lo hi Crt word phys com ha2 hwt hs1
  · exact shrink_core 3 14953 2 256981 1 [2429, 2432, 2441, 2468, 2551, 2580] (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_t1_3 lo hi Crt word phys com ha2 hwt hs1
  · exact shrink_core 4 35866 2 256981 1 [2429, 2431, 2437, 2455, 2507, 2580] (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_t1_4 lo hi Crt word phys com ha2 hwt hs1

end
end Koala6978.Band2429.HelperForbid

end

-- merged module: Band2429_RescueSrc
section
set_option Elab.async true
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Koala6978.Band2429.RescueSrc
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open Koala6978.Band2429.HelperForbid (avoiding_of_tri_cover)
open scoped Classical

private theorem bank_ok (m b j u N P : ℕ)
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

abbrev bankS2_0 (u : ℕ) : P1_7.Bank := ⟨⟨1600, 2223, 499, u⟩, 126442995712000, 690727003671⟩
theorem bankS2_0_ok (u : ℕ) : P3_7_1.BankOK (bankS2_0 u) := bank_ok 1600 2223 499 u 126442995712000 690727003671 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS2_1 (u : ℕ) : P1_7.Bank := ⟨⟨3600, 5002, 1123, u⟩, 1438175192416256, 17671869262490⟩
theorem bankS2_1_ok (u : ℕ) : P3_7_1.BankOK (bankS2_1 u) := bank_ok 3600 5002 1123 u 1438175192416256 17671869262490 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS2_2 (u : ℕ) : P1_7.Bank := ⟨⟨5000, 6947, 1560, u⟩, 3852256296304640, 65730411504809⟩
theorem bankS2_2_ok (u : ℕ) : P3_7_1.BankOK (bankS2_2 u) := bank_ok 5000 6947 1560 u 3852256296304640 65730411504809 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS2_3 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13895, 3120, u⟩, 30803662922055680, 1051303191830487⟩
theorem bankS2_3_ok (u : ℕ) : P3_7_1.BankOK (bankS2_3 u) := bank_ok 10000 13895 3120 u 30803662922055680 1051303191830487 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS2_4 (u : ℕ) : P1_7.Bank := ⟨⟨15000, 20842, 4680, u⟩, 103946178653061120, 5320752741464819⟩
theorem bankS2_4_ok (u : ℕ) : P3_7_1.BankOK (bankS2_4 u) := bank_ok 15000 20842 4680 u 103946178653061120 5320752741464819 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS2_5 (u : ℕ) : P1_7.Bank := ⟨⟨22000, 30569, 6864, u⟩, 327913853482434560, 24619394807396392⟩
theorem bankS2_5_ok (u : ℕ) : P3_7_1.BankOK (bankS2_5 u) := bank_ok 22000 30569 6864 u 327913853482434560 24619394807396392 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_0 (u : ℕ) : P1_7.Bank := ⟨⟨1200, 1669, 366, u⟩, 52501327642624, 215795999824⟩
theorem bankS3_0_ok (u : ℕ) : P3_7_1.BankOK (bankS3_0 u) := bank_ok 1200 1669 366 u 52501327642624 215795999824 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_1 (u : ℕ) : P1_7.Bank := ⟨⟨2500, 3476, 762, u⟩, 473522575769600, 4048449491374⟩
theorem bankS3_1_ok (u : ℕ) : P3_7_1.BankOK (bankS3_1 u) := bank_ok 2500 3476 762 u 473522575769600 4048449491374 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_2 (u : ℕ) : P1_7.Bank := ⟨⟨5000, 6952, 1525, u⟩, 3786485471641600, 64730258959759⟩
theorem bankS3_2_ok (u : ℕ) : P3_7_1.BankOK (bankS3_2 u) := bank_ok 5000 6952 1525 u 3786485471641600 64730258959759 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_3 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13905, 3050, u⟩, 30277552943923200, 1035300083288116⟩
theorem bankS3_3_ok (u : ℕ) : P3_7_1.BankOK (bankS3_3 u) := bank_ok 10000 13905 3050 u 30277552943923200 1035300083288116 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_4 (u : ℕ) : P1_7.Bank := ⟨⟨18000, 25029, 5490, u⟩, 176541548665896960, 10865255917025424⟩
theorem bankS3_4_ok (u : ℕ) : P3_7_1.BankOK (bankS3_4 u) := bank_ok 18000 25029 5490 u 176541548665896960 10865255917025424 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_5 (u : ℕ) : P1_7.Bank := ⟨⟨26000, 36153, 7930, u⟩, 532003293522821120, 47293188339362755⟩
theorem bankS3_5_ok (u : ℕ) : P3_7_1.BankOK (bankS3_5 u) := bank_ok 26000 36153 7930 u 532003293522821120 47293188339362755 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def req_a2_30_s0 : Request := ⟨bankS2_0 14304, 0, 2, 1, 299148, 30⟩
private theorem cov_a2_30_s0 : Cover (Triangular req_a2_30_s0) 2580 2429 [2434, 2452, 2505, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_30_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299148 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 30 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_0 14304).shape (Lower6960.HelperSource.cutoffCount (bankS2_0 14304).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s0 [2434, 2452, 2505, 2580] (bankS2_0_ok 14304) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_30_s0; decide +kernel) cov_a2_30_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_30_s1 : Request := ⟨bankS2_1 31092, 10, 2, 1, 299148, 30⟩
private theorem cov_a2_30_s1 : Cover (Triangular req_a2_30_s1) 2580 2429 [2435, 2455, 2512, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_30_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299148 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 30 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_1 31092).shape (Lower6960.HelperSource.cutoffCount (bankS2_1 31092).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s1 [2435, 2455, 2512, 2580] (bankS2_1_ok 31092) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_30_s1; decide +kernel) cov_a2_30_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_30_s2 : Request := ⟨bankS2_2 46527, 25, 2, 1, 299148, 30⟩
private theorem cov_a2_30_s2 : Cover (Triangular req_a2_30_s2) 2580 2429 [2433, 2447, 2487, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_30_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299148 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 30 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_2 46527).shape (Lower6960.HelperSource.cutoffCount (bankS2_2 46527).shape 179662 h 25 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s2 [2433, 2447, 2487, 2580] (bankS2_2_ok 46527) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_30_s2; decide +kernel) cov_a2_30_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_30_s3 : Request := ⟨bankS2_3 95952, 65, 2, 1, 299148, 30⟩
private theorem cov_a2_30_s3 : Cover (Triangular req_a2_30_s3) 2580 2429 [2433, 2447, 2486, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_30_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299148 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 30 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_3 95952).shape (Lower6960.HelperSource.cutoffCount (bankS2_3 95952).shape 179662 h 65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s3 [2433, 2447, 2486, 2580] (bankS2_3_ok 95952) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_30_s3; decide +kernel) cov_a2_30_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_30_s4 : Request := ⟨bankS2_4 148968, 110, 2, 1, 299148, 30⟩
private theorem cov_a2_30_s4 : Cover (Triangular req_a2_30_s4) 2580 2429 [2432, 2443, 2474, 2561, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_30_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299148 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 30 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_4 148968).shape (Lower6960.HelperSource.cutoffCount (bankS2_4 148968).shape 179662 h 110 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s4 [2432, 2443, 2474, 2561, 2580] (bankS2_4_ok 148968) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_30_s4; decide +kernel) cov_a2_30_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_30_s5 : Request := ⟨bankS2_5 225514, 175, 2, 1, 299148, 30⟩
private theorem cov_a2_30_s5 : Cover (Triangular req_a2_30_s5) 2580 2429 [2432, 2443, 2474, 2561, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_30_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299148 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 30 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_5 225514).shape (Lower6960.HelperSource.cutoffCount (bankS2_5 225514).shape 179662 h 175 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s5 [2432, 2443, 2474, 2561, 2580] (bankS2_5_ok 225514) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_30_s5; decide +kernel) cov_a2_30_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a2_30 : List (P1_7.Bank × ℕ) := [(bankS2_0 14304, 0), (bankS2_1 31092, 10), (bankS2_2 46527, 25), (bankS2_3 95952, 65), (bankS2_4 148968, 110), (bankS2_5 225514, 175)]
theorem avoids_a2_30 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 2 ≤ jetDegree G) (hwt : 299148 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 30 ≤ seedDegree G) :
    ∀ st ∈ stages_a2_30, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a2_30, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a2_30_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_30_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_30_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_30_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_30_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_30_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a2_31_s0 : Request := ⟨bankS2_0 13182, 0, 2, 1, 299148, 31⟩
private theorem cov_a2_31_s0 : Cover (Triangular req_a2_31_s0) 2580 2429 [2429, 2431, 2437, 2455, 2508, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299148 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_0 13182).shape (Lower6960.HelperSource.cutoffCount (bankS2_0 13182).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s0 [2429, 2431, 2437, 2455, 2508, 2580] (bankS2_0_ok 13182) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s0; decide +kernel) cov_a2_31_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_31_s1 : Request := ⟨bankS2_1 28851, 10, 2, 1, 299148, 31⟩
private theorem cov_a2_31_s1 : Cover (Triangular req_a2_31_s1) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299148 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_1 28851).shape (Lower6960.HelperSource.cutoffCount (bankS2_1 28851).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s1 [2429, 2431, 2437, 2454, 2503, 2580] (bankS2_1_ok 28851) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s1; decide +kernel) cov_a2_31_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_31_s2 : Request := ⟨bankS2_2 42588, 25, 2, 1, 299148, 31⟩
private theorem cov_a2_31_s2 : Cover (Triangular req_a2_31_s2) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299148 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_2 42588).shape (Lower6960.HelperSource.cutoffCount (bankS2_2 42588).shape 179662 h 25 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s2 [2429, 2431, 2437, 2454, 2502, 2580] (bankS2_2_ok 42588) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s2; decide +kernel) cov_a2_31_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_31_s3 : Request := ⟨bankS2_3 87268, 65, 2, 1, 299148, 31⟩
private theorem cov_a2_31_s3 : Cover (Triangular req_a2_31_s3) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299148 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_3 87268).shape (Lower6960.HelperSource.cutoffCount (bankS2_3 87268).shape 179662 h 65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s3 [2429, 2431, 2437, 2454, 2502, 2580] (bankS2_3_ok 87268) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s3; decide +kernel) cov_a2_31_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_31_s4 : Request := ⟨bankS2_4 134369, 110, 2, 1, 299148, 31⟩
private theorem cov_a2_31_s4 : Cover (Triangular req_a2_31_s4) 2580 2429 [2429, 2431, 2437, 2454, 2501, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299148 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_4 134369).shape (Lower6960.HelperSource.cutoffCount (bankS2_4 134369).shape 179662 h 110 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s4 [2429, 2431, 2437, 2454, 2501, 2580] (bankS2_4_ok 134369) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s4; decide +kernel) cov_a2_31_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_31_s5 : Request := ⟨bankS2_5 201709, 175, 2, 1, 299148, 31⟩
private theorem cov_a2_31_s5 : Cover (Triangular req_a2_31_s5) 2580 2429 [2429, 2431, 2437, 2454, 2501, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299148 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_5 201709).shape (Lower6960.HelperSource.cutoffCount (bankS2_5 201709).shape 179662 h 175 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s5 [2429, 2431, 2437, 2454, 2501, 2580] (bankS2_5_ok 201709) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s5; decide +kernel) cov_a2_31_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a2_31 : List (P1_7.Bank × ℕ) := [(bankS2_0 13182, 0), (bankS2_1 28851, 10), (bankS2_2 42588, 25), (bankS2_3 87268, 65), (bankS2_4 134369, 110), (bankS2_5 201709, 175)]
theorem avoids_a2_31 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 2 ≤ jetDegree G) (hwt : 299148 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) :
    ∀ st ∈ stages_a2_31, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a2_31, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a2_31_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_31_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_31_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_31_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_31_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_31_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_1_s0 : Request := ⟨bankS3_0 102009, 0, 3, 1, 385472, 1⟩
private theorem cov_a3_1_s0 : Cover (Triangular req_a3_1_s0) 2580 2429 [2429, 2432, 2441, 2468, 2549, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 102009).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 102009).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s0 [2429, 2432, 2441, 2468, 2549, 2580] (bankS3_0_ok 102009) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s0; decide +kernel) cov_a3_1_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_1_s1 : Request := ⟨bankS3_1 201106, 10, 3, 1, 385472, 1⟩
private theorem cov_a3_1_s1 : Cover (Triangular req_a3_1_s1) 2580 2429 [2429, 2431, 2437, 2455, 2507, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 201106).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 201106).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s1 [2429, 2431, 2437, 2455, 2507, 2580] (bankS3_1_ok 201106) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s1; decide +kernel) cov_a3_1_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_1_s2 : Request := ⟨bankS3_2 475090, 35, 3, 1, 385472, 1⟩
private theorem cov_a3_1_s2 : Cover (Triangular req_a3_1_s2) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 475090).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 475090).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s2 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_2_ok 475090) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s2; decide +kernel) cov_a3_1_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_1_s3 : Request := ⟨bankS3_3 1043421, 85, 3, 1, 385472, 1⟩
private theorem cov_a3_1_s3 : Cover (Triangular req_a3_1_s3) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 1043421).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 1043421).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s3 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_3_ok 1043421) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s3; decide +kernel) cov_a3_1_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_1_s4 : Request := ⟨bankS3_4 1675100, 150, 3, 1, 385472, 1⟩
private theorem cov_a3_1_s4 : Cover (Triangular req_a3_1_s4) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1675100).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1675100).shape 179662 h 150 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s4 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_4_ok 1675100) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s4; decide +kernel) cov_a3_1_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_1_s5 : Request := ⟨bankS3_5 2574726, 230, 3, 1, 385472, 1⟩
private theorem cov_a3_1_s5 : Cover (Triangular req_a3_1_s5) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 2574726).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 2574726).shape 179662 h 230 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s5 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_5_ok 2574726) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s5; decide +kernel) cov_a3_1_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_1 : List (P1_7.Bank × ℕ) := [(bankS3_0 102009, 0), (bankS3_1 201106, 10), (bankS3_2 475090, 35), (bankS3_3 1043421, 85), (bankS3_4 1675100, 150), (bankS3_5 2574726, 230)]
theorem avoids_a3_1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_1, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_1, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_1_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_1_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_1_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_1_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_1_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_1_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_5_s0 : Request := ⟨bankS3_0 86765, 0, 3, 1, 385472, 5⟩
private theorem cov_a3_5_s0 : Cover (Triangular req_a3_5_s0) 2580 2429 [2430, 2436, 2454, 2509, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_5_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 5 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 86765).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 86765).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_5_s0 [2430, 2436, 2454, 2509, 2580] (bankS3_0_ok 86765) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_5_s0; decide +kernel) cov_a3_5_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_5_s1 : Request := ⟨bankS3_1 171100, 10, 3, 1, 385472, 5⟩
private theorem cov_a3_5_s1 : Cover (Triangular req_a3_5_s1) 2580 2429 [2430, 2436, 2454, 2506, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_5_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 5 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 171100).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 171100).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_5_s1 [2430, 2436, 2454, 2506, 2580] (bankS3_1_ok 171100) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_5_s1; decide +kernel) cov_a3_5_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_5_s2 : Request := ⟨bankS3_2 404060, 35, 3, 1, 385472, 5⟩
private theorem cov_a3_5_s2 : Cover (Triangular req_a3_5_s2) 2580 2429 [2430, 2436, 2453, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_5_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 5 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 404060).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 404060).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_5_s2 [2430, 2436, 2453, 2502, 2580] (bankS3_2_ok 404060) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_5_s2; decide +kernel) cov_a3_5_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_5_s3 : Request := ⟨bankS3_3 887397, 85, 3, 1, 385472, 5⟩
private theorem cov_a3_5_s3 : Cover (Triangular req_a3_5_s3) 2580 2429 [2430, 2436, 2453, 2501, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_5_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 5 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 887397).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 887397).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_5_s3 [2430, 2436, 2453, 2501, 2580] (bankS3_3_ok 887397) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_5_s3; decide +kernel) cov_a3_5_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_5_s4 : Request := ⟨bankS3_4 1772079, 170, 3, 1, 385472, 5⟩
private theorem cov_a3_5_s4 : Cover (Triangular req_a3_5_s4) 2580 2429 [2430, 2435, 2450, 2492, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_5_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 5 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1772079).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1772079).shape 179662 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_5_s4 [2430, 2435, 2450, 2492, 2580] (bankS3_4_ok 1772079) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_5_s4; decide +kernel) cov_a3_5_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_5_s5 : Request := ⟨bankS3_5 2795279, 260, 3, 1, 385472, 5⟩
private theorem cov_a3_5_s5 : Cover (Triangular req_a3_5_s5) 2580 2429 [2430, 2435, 2449, 2489, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_5_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 5 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 2795279).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 2795279).shape 179662 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_5_s5 [2430, 2435, 2449, 2489, 2580] (bankS3_5_ok 2795279) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_5_s5; decide +kernel) cov_a3_5_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_5 : List (P1_7.Bank × ℕ) := [(bankS3_0 86765, 0), (bankS3_1 171100, 10), (bankS3_2 404060, 35), (bankS3_3 887397, 85), (bankS3_4 1772079, 170), (bankS3_5 2795279, 260)]
theorem avoids_a3_5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 5 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_5, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_5, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_5_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_5_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_5_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_5_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_5_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_5_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_7_s0 : Request := ⟨bankS3_0 77247, 0, 3, 1, 385472, 7⟩
private theorem cov_a3_7_s0 : Cover (Triangular req_a3_7_s0) 2580 2429 [2429, 2432, 2441, 2468, 2549, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_7_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 7 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 77247).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 77247).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_7_s0 [2429, 2432, 2441, 2468, 2549, 2580] (bankS3_0_ok 77247) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_7_s0; decide +kernel) cov_a3_7_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_7_s1 : Request := ⟨bankS3_1 152404, 10, 3, 1, 385472, 7⟩
private theorem cov_a3_7_s1 : Cover (Triangular req_a3_7_s1) 2580 2429 [2429, 2431, 2437, 2455, 2507, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_7_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 7 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 152404).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 152404).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_7_s1 [2429, 2431, 2437, 2455, 2507, 2580] (bankS3_1_ok 152404) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_7_s1; decide +kernel) cov_a3_7_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_7_s2 : Request := ⟨bankS3_2 359834, 35, 3, 1, 385472, 7⟩
private theorem cov_a3_7_s2 : Cover (Triangular req_a3_7_s2) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_7_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 7 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 359834).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 359834).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_7_s2 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_2_ok 359834) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_7_s2; decide +kernel) cov_a3_7_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_7_s3 : Request := ⟨bankS3_3 790249, 85, 3, 1, 385472, 7⟩
private theorem cov_a3_7_s3 : Cover (Triangular req_a3_7_s3) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_7_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 7 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 790249).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 790249).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_7_s3 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_3_ok 790249) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_7_s3; decide +kernel) cov_a3_7_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_7_s4 : Request := ⟨bankS3_4 1577930, 170, 3, 1, 385472, 7⟩
private theorem cov_a3_7_s4 : Cover (Triangular req_a3_7_s4) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_7_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 7 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1577930).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1577930).shape 179662 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_7_s4 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_4_ok 1577930) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_7_s4; decide +kernel) cov_a3_7_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_7_s5 : Request := ⟨bankS3_5 2379289, 255, 3, 1, 385472, 7⟩
private theorem cov_a3_7_s5 : Cover (Triangular req_a3_7_s5) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_7_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 7 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 2379289).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 2379289).shape 179662 h 255 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_7_s5 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_5_ok 2379289) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_7_s5; decide +kernel) cov_a3_7_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_7 : List (P1_7.Bank × ℕ) := [(bankS3_0 77247, 0), (bankS3_1 152404, 10), (bankS3_2 359834, 35), (bankS3_3 790249, 85), (bankS3_4 1577930, 170), (bankS3_5 2379289, 255)]
theorem avoids_a3_7 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 7 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_7, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_7, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_7_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_7_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_7_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_7_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_7_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_7_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_9_s0 : Request := ⟨bankS3_0 69685, 0, 3, 1, 385472, 9⟩
private theorem cov_a3_9_s0 : Cover (Triangular req_a3_9_s0) 2580 2429 [2429, 2433, 2445, 2481, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_9_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 9 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 69685).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 69685).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s0 [2429, 2433, 2445, 2481, 2580] (bankS3_0_ok 69685) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_9_s0; decide +kernel) cov_a3_9_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_9_s1 : Request := ⟨bankS3_1 137540, 10, 3, 1, 385472, 9⟩
private theorem cov_a3_9_s1 : Cover (Triangular req_a3_9_s1) 2580 2429 [2430, 2435, 2450, 2494, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_9_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 9 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 137540).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 137540).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s1 [2430, 2435, 2450, 2494, 2580] (bankS3_1_ok 137540) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_9_s1; decide +kernel) cov_a3_9_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_9_s2 : Request := ⟨bankS3_2 325109, 35, 3, 1, 385472, 9⟩
private theorem cov_a3_9_s2 : Cover (Triangular req_a3_9_s2) 2580 2429 [2430, 2435, 2450, 2493, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_9_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 9 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 325109).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 325109).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s2 [2430, 2435, 2450, 2493, 2580] (bankS3_2_ok 325109) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_9_s2; decide +kernel) cov_a3_9_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_9_s3 : Request := ⟨bankS3_3 714639, 85, 3, 1, 385472, 9⟩
private theorem cov_a3_9_s3 : Cover (Triangular req_a3_9_s3) 2580 2429 [2430, 2435, 2449, 2489, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_9_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 9 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 714639).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 714639).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s3 [2430, 2435, 2449, 2489, 2580] (bankS3_3_ok 714639) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_9_s3; decide +kernel) cov_a3_9_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_9_s4 : Request := ⟨bankS3_4 1428450, 170, 3, 1, 385472, 9⟩
private theorem cov_a3_9_s4 : Cover (Triangular req_a3_9_s4) 2580 2429 [2430, 2435, 2449, 2489, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_9_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 9 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1428450).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1428450).shape 179662 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s4 [2430, 2435, 2449, 2489, 2580] (bankS3_4_ok 1428450) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_9_s4; decide +kernel) cov_a3_9_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_9_s5 : Request := ⟨bankS3_5 2255262, 260, 3, 1, 385472, 9⟩
private theorem cov_a3_9_s5 : Cover (Triangular req_a3_9_s5) 2580 2429 [2430, 2435, 2449, 2489, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_9_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 9 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 2255262).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 2255262).shape 179662 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s5 [2430, 2435, 2449, 2489, 2580] (bankS3_5_ok 2255262) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_9_s5; decide +kernel) cov_a3_9_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_9 : List (P1_7.Bank × ℕ) := [(bankS3_0 69685, 0), (bankS3_1 137540, 10), (bankS3_2 325109, 35), (bankS3_3 714639, 85), (bankS3_4 1428450, 170), (bankS3_5 2255262, 260)]
theorem avoids_a3_9 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 9 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_9, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_9, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_9_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_9_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_9_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_9_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_9_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_9_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_10_s0 : Request := ⟨bankS3_0 65071, 0, 3, 1, 385472, 10⟩
private theorem cov_a3_10_s0 : Cover (Triangular req_a3_10_s0) 2580 2429 [2429, 2432, 2441, 2468, 2549, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 65071).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 65071).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s0 [2429, 2432, 2441, 2468, 2549, 2580] (bankS3_0_ok 65071) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s0; decide +kernel) cov_a3_10_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_10_s1 : Request := ⟨bankS3_1 128478, 10, 3, 1, 385472, 10⟩
private theorem cov_a3_10_s1 : Cover (Triangular req_a3_10_s1) 2580 2429 [2429, 2431, 2437, 2455, 2507, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 128478).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 128478).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s1 [2429, 2431, 2437, 2455, 2507, 2580] (bankS3_1_ok 128478) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s1; decide +kernel) cov_a3_10_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_10_s2 : Request := ⟨bankS3_2 303059, 35, 3, 1, 385472, 10⟩
private theorem cov_a3_10_s2 : Cover (Triangular req_a3_10_s2) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 303059).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 303059).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s2 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_2_ok 303059) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s2; decide +kernel) cov_a3_10_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_10_s3 : Request := ⟨bankS3_3 665367, 85, 3, 1, 385472, 10⟩
private theorem cov_a3_10_s3 : Cover (Triangular req_a3_10_s3) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 665367).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 665367).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s3 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_3_ok 665367) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s3; decide +kernel) cov_a3_10_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_10_s4 : Request := ⟨bankS3_4 1328062, 170, 3, 1, 385472, 10⟩
private theorem cov_a3_10_s4 : Cover (Triangular req_a3_10_s4) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1328062).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1328062).shape 179662 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s4 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_4_ok 1328062) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s4; decide +kernel) cov_a3_10_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_10_s5 : Request := ⟨bankS3_5 2094049, 260, 3, 1, 385472, 10⟩
private theorem cov_a3_10_s5 : Cover (Triangular req_a3_10_s5) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 2094049).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 2094049).shape 179662 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s5 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_5_ok 2094049) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s5; decide +kernel) cov_a3_10_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_10 : List (P1_7.Bank × ℕ) := [(bankS3_0 65071, 0), (bankS3_1 128478, 10), (bankS3_2 303059, 35), (bankS3_3 665367, 85), (bankS3_4 1328062, 170), (bankS3_5 2094049, 260)]
theorem avoids_a3_10 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_10, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_10, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_10_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_10_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_10_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_10_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_10_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_10_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_11_s0 : Request := ⟨bankS3_0 61570, 0, 3, 1, 385472, 11⟩
private theorem cov_a3_11_s0 : Cover (Triangular req_a3_11_s0) 2580 2429 [2429, 2433, 2445, 2481, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_11_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 11 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 61570).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 61570).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_11_s0 [2429, 2433, 2445, 2481, 2580] (bankS3_0_ok 61570) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_11_s0; decide +kernel) cov_a3_11_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_11_s1 : Request := ⟨bankS3_1 121601, 10, 3, 1, 385472, 11⟩
private theorem cov_a3_11_s1 : Cover (Triangular req_a3_11_s1) 2580 2429 [2430, 2435, 2450, 2494, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_11_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 11 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 121601).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 121601).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_11_s1 [2430, 2435, 2450, 2494, 2580] (bankS3_1_ok 121601) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_11_s1; decide +kernel) cov_a3_11_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_11_s2 : Request := ⟨bankS3_2 287170, 35, 3, 1, 385472, 11⟩
private theorem cov_a3_11_s2 : Cover (Triangular req_a3_11_s2) 2580 2429 [2430, 2435, 2450, 2493, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_11_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 11 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 287170).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 287170).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_11_s2 [2430, 2435, 2450, 2493, 2580] (bankS3_2_ok 287170) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_11_s2; decide +kernel) cov_a3_11_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_11_s3 : Request := ⟨bankS3_3 631041, 85, 3, 1, 385472, 11⟩
private theorem cov_a3_11_s3 : Cover (Triangular req_a3_11_s3) 2580 2429 [2430, 2435, 2449, 2489, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_11_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 11 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 631041).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 631041).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_11_s3 [2430, 2435, 2449, 2489, 2580] (bankS3_3_ok 631041) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_11_s3; decide +kernel) cov_a3_11_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_11_s4 : Request := ⟨bankS3_4 1260852, 170, 3, 1, 385472, 11⟩
private theorem cov_a3_11_s4 : Cover (Triangular req_a3_11_s4) 2580 2429 [2430, 2435, 2449, 2489, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_11_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 11 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1260852).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1260852).shape 179662 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_11_s4 [2430, 2435, 2449, 2489, 2580] (bankS3_4_ok 1260852) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_11_s4; decide +kernel) cov_a3_11_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_11_s5 : Request := ⟨bankS3_5 1990025, 260, 3, 1, 385472, 11⟩
private theorem cov_a3_11_s5 : Cover (Triangular req_a3_11_s5) 2580 2429 [2430, 2435, 2449, 2489, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_11_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 11 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1990025).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1990025).shape 179662 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_11_s5 [2430, 2435, 2449, 2489, 2580] (bankS3_5_ok 1990025) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_11_s5; decide +kernel) cov_a3_11_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_11 : List (P1_7.Bank × ℕ) := [(bankS3_0 61570, 0), (bankS3_1 121601, 10), (bankS3_2 287170, 35), (bankS3_3 631041, 85), (bankS3_4 1260852, 170), (bankS3_5 1990025, 260)]
theorem avoids_a3_11 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 11 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_11, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_11, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_11_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_11_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_11_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_11_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_11_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_11_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_12_s0 : Request := ⟨bankS3_0 57973, 0, 3, 1, 385472, 12⟩
private theorem cov_a3_12_s0 : Cover (Triangular req_a3_12_s0) 2580 2429 [2430, 2436, 2454, 2509, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_12_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 57973).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 57973).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s0 [2430, 2436, 2454, 2509, 2580] (bankS3_0_ok 57973) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_12_s0; decide +kernel) cov_a3_12_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_12_s1 : Request := ⟨bankS3_1 114524, 10, 3, 1, 385472, 12⟩
private theorem cov_a3_12_s1 : Cover (Triangular req_a3_12_s1) 2580 2429 [2430, 2436, 2454, 2506, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_12_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 114524).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 114524).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s1 [2430, 2436, 2454, 2506, 2580] (bankS3_1_ok 114524) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_12_s1; decide +kernel) cov_a3_12_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_12_s2 : Request := ⟨bankS3_2 269780, 35, 3, 1, 385472, 12⟩
private theorem cov_a3_12_s2 : Cover (Triangular req_a3_12_s2) 2580 2429 [2430, 2436, 2453, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_12_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 269780).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 269780).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s2 [2430, 2436, 2453, 2502, 2580] (bankS3_2_ok 269780) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_12_s2; decide +kernel) cov_a3_12_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_12_s3 : Request := ⟨bankS3_3 592005, 85, 3, 1, 385472, 12⟩
private theorem cov_a3_12_s3 : Cover (Triangular req_a3_12_s3) 2580 2429 [2430, 2436, 2453, 2501, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_12_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 592005).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 592005).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s3 [2430, 2436, 2453, 2501, 2580] (bankS3_3_ok 592005) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_12_s3; decide +kernel) cov_a3_12_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_12_s4 : Request := ⟨bankS3_4 1180977, 170, 3, 1, 385472, 12⟩
private theorem cov_a3_12_s4 : Cover (Triangular req_a3_12_s4) 2580 2429 [2430, 2435, 2450, 2492, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_12_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1180977).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1180977).shape 179662 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s4 [2430, 2435, 2450, 2492, 2580] (bankS3_4_ok 1180977) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_12_s4; decide +kernel) cov_a3_12_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_12_s5 : Request := ⟨bankS3_5 1861325, 260, 3, 1, 385472, 12⟩
private theorem cov_a3_12_s5 : Cover (Triangular req_a3_12_s5) 2580 2429 [2430, 2435, 2449, 2489, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_12_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1861325).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1861325).shape 179662 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s5 [2430, 2435, 2449, 2489, 2580] (bankS3_5_ok 1861325) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_12_s5; decide +kernel) cov_a3_12_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_12 : List (P1_7.Bank × ℕ) := [(bankS3_0 57973, 0), (bankS3_1 114524, 10), (bankS3_2 269780, 35), (bankS3_3 592005, 85), (bankS3_4 1180977, 170), (bankS3_5 1861325, 260)]
theorem avoids_a3_12 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_12, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_12, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_12_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_12_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_12_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_12_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_12_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_12_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_13_s0 : Request := ⟨bankS3_0 53590, 0, 3, 1, 385472, 13⟩
private theorem cov_a3_13_s0 : Cover (Triangular req_a3_13_s0) 2580 2429 [2429, 2433, 2445, 2481, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_13_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 13 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 53590).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 53590).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_13_s0 [2429, 2433, 2445, 2481, 2580] (bankS3_0_ok 53590) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_13_s0; decide +kernel) cov_a3_13_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_13_s1 : Request := ⟨bankS3_1 105941, 10, 3, 1, 385472, 13⟩
private theorem cov_a3_13_s1 : Cover (Triangular req_a3_13_s1) 2580 2429 [2430, 2435, 2450, 2494, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_13_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 13 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 105941).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 105941).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_13_s1 [2430, 2435, 2450, 2494, 2580] (bankS3_1_ok 105941) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_13_s1; decide +kernel) cov_a3_13_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_13_s2 : Request := ⟨bankS3_2 249795, 35, 3, 1, 385472, 13⟩
private theorem cov_a3_13_s2 : Cover (Triangular req_a3_13_s2) 2580 2429 [2430, 2435, 2450, 2493, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_13_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 13 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 249795).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 249795).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_13_s2 [2430, 2435, 2450, 2493, 2580] (bankS3_2_ok 249795) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_13_s2; decide +kernel) cov_a3_13_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_13_s3 : Request := ⟨bankS3_3 548574, 85, 3, 1, 385472, 13⟩
private theorem cov_a3_13_s3 : Cover (Triangular req_a3_13_s3) 2580 2429 [2430, 2435, 2449, 2489, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_13_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 13 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 548574).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 548574).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_13_s3 [2430, 2435, 2449, 2489, 2580] (bankS3_3_ok 548574) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_13_s3; decide +kernel) cov_a3_13_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_13_s4 : Request := ⟨bankS3_4 1095301, 170, 3, 1, 385472, 13⟩
private theorem cov_a3_13_s4 : Cover (Triangular req_a3_13_s4) 2580 2429 [2430, 2435, 2449, 2489, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_13_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 13 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1095301).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1095301).shape 179662 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_13_s4 [2430, 2435, 2449, 2489, 2580] (bankS3_4_ok 1095301) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_13_s4; decide +kernel) cov_a3_13_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_13_s5 : Request := ⟨bankS3_5 1727757, 260, 3, 1, 385472, 13⟩
private theorem cov_a3_13_s5 : Cover (Triangular req_a3_13_s5) 2580 2429 [2430, 2435, 2449, 2489, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_13_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 13 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1727757).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1727757).shape 179662 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_13_s5 [2430, 2435, 2449, 2489, 2580] (bankS3_5_ok 1727757) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_13_s5; decide +kernel) cov_a3_13_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_13 : List (P1_7.Bank × ℕ) := [(bankS3_0 53590, 0), (bankS3_1 105941, 10), (bankS3_2 249795, 35), (bankS3_3 548574, 85), (bankS3_4 1095301, 170), (bankS3_5 1727757, 260)]
theorem avoids_a3_13 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 13 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_13, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_13, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_13_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_13_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_13_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_13_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_13_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_13_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_14_s0 : Request := ⟨bankS3_0 49267, 0, 3, 1, 385472, 14⟩
private theorem cov_a3_14_s0 : Cover (Triangular req_a3_14_s0) 2580 2429 [2429, 2432, 2441, 2468, 2549, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_14_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 14 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 49267).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 49267).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s0 [2429, 2432, 2441, 2468, 2549, 2580] (bankS3_0_ok 49267) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_14_s0; decide +kernel) cov_a3_14_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_14_s1 : Request := ⟨bankS3_1 97463, 10, 3, 1, 385472, 14⟩
private theorem cov_a3_14_s1 : Cover (Triangular req_a3_14_s1) 2580 2429 [2429, 2431, 2437, 2455, 2507, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_14_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 14 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 97463).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 97463).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s1 [2429, 2431, 2437, 2455, 2507, 2580] (bankS3_1_ok 97463) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_14_s1; decide +kernel) cov_a3_14_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_14_s2 : Request := ⟨bankS3_2 229153, 35, 3, 1, 385472, 14⟩
private theorem cov_a3_14_s2 : Cover (Triangular req_a3_14_s2) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_14_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 14 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 229153).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 229153).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s2 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_2_ok 229153) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_14_s2; decide +kernel) cov_a3_14_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_14_s3 : Request := ⟨bankS3_3 502461, 85, 3, 1, 385472, 14⟩
private theorem cov_a3_14_s3 : Cover (Triangular req_a3_14_s3) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_14_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 14 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 502461).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 502461).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s3 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_3_ok 502461) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_14_s3; decide +kernel) cov_a3_14_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_14_s4 : Request := ⟨bankS3_4 1001419, 170, 3, 1, 385472, 14⟩
private theorem cov_a3_14_s4 : Cover (Triangular req_a3_14_s4) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_14_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 14 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1001419).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1001419).shape 179662 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s4 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_4_ok 1001419) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_14_s4; decide +kernel) cov_a3_14_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_14_s5 : Request := ⟨bankS3_5 1577148, 260, 3, 1, 385472, 14⟩
private theorem cov_a3_14_s5 : Cover (Triangular req_a3_14_s5) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_14_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 14 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1577148).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1577148).shape 179662 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s5 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_5_ok 1577148) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_14_s5; decide +kernel) cov_a3_14_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_14 : List (P1_7.Bank × ℕ) := [(bankS3_0 49267, 0), (bankS3_1 97463, 10), (bankS3_2 229153, 35), (bankS3_3 502461, 85), (bankS3_4 1001419, 170), (bankS3_5 1577148, 260)]
theorem avoids_a3_14 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 14 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_14, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_14, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_14_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_14_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_14_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_14_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_14_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_14_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_15_s0 : Request := ⟨bankS3_0 45810, 0, 3, 1, 385472, 15⟩
private theorem cov_a3_15_s0 : Cover (Triangular req_a3_15_s0) 2580 2429 [2429, 2433, 2445, 2481, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_15_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 15 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 45810).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 45810).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s0 [2429, 2433, 2445, 2481, 2580] (bankS3_0_ok 45810) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_15_s0; decide +kernel) cov_a3_15_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_15_s1 : Request := ⟨bankS3_1 90691, 10, 3, 1, 385472, 15⟩
private theorem cov_a3_15_s1 : Cover (Triangular req_a3_15_s1) 2580 2429 [2430, 2435, 2450, 2494, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_15_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 15 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 90691).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 90691).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s1 [2430, 2435, 2450, 2494, 2580] (bankS3_1_ok 90691) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_15_s1; decide +kernel) cov_a3_15_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_15_s2 : Request := ⟨bankS3_2 213257, 35, 3, 1, 385472, 15⟩
private theorem cov_a3_15_s2 : Cover (Triangular req_a3_15_s2) 2580 2429 [2430, 2435, 2450, 2493, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_15_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 15 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 213257).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 213257).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s2 [2430, 2435, 2450, 2493, 2580] (bankS3_2_ok 213257) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_15_s2; decide +kernel) cov_a3_15_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_15_s3 : Request := ⟨bankS3_3 467796, 85, 3, 1, 385472, 15⟩
private theorem cov_a3_15_s3 : Cover (Triangular req_a3_15_s3) 2580 2429 [2430, 2435, 2449, 2489, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_15_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 15 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 467796).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 467796).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s3 [2430, 2435, 2449, 2489, 2580] (bankS3_3_ok 467796) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_15_s3; decide +kernel) cov_a3_15_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_15_s4 : Request := ⟨bankS3_4 932819, 170, 3, 1, 385472, 15⟩
private theorem cov_a3_15_s4 : Cover (Triangular req_a3_15_s4) 2580 2429 [2430, 2435, 2449, 2489, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_15_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 15 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 932819).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 932819).shape 179662 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s4 [2430, 2435, 2449, 2489, 2580] (bankS3_4_ok 932819) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_15_s4; decide +kernel) cov_a3_15_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_15_s5 : Request := ⟨bankS3_5 1469955, 260, 3, 1, 385472, 15⟩
private theorem cov_a3_15_s5 : Cover (Triangular req_a3_15_s5) 2580 2429 [2430, 2435, 2449, 2489, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_15_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 15 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1469955).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1469955).shape 179662 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s5 [2430, 2435, 2449, 2489, 2580] (bankS3_5_ok 1469955) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_15_s5; decide +kernel) cov_a3_15_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_15 : List (P1_7.Bank × ℕ) := [(bankS3_0 45810, 0), (bankS3_1 90691, 10), (bankS3_2 213257, 35), (bankS3_3 467796, 85), (bankS3_4 932819, 170), (bankS3_5 1469955, 260)]
theorem avoids_a3_15 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 15 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_15, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_15, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_15_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_15_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_15_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_15_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_15_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_15_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_16_s0 : Request := ⟨bankS3_0 42347, 0, 3, 1, 385472, 16⟩
private theorem cov_a3_16_s0 : Cover (Triangular req_a3_16_s0) 2580 2429 [2430, 2436, 2455, 2512, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_16_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 16 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 42347).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 42347).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_16_s0 [2430, 2436, 2455, 2512, 2580] (bankS3_0_ok 42347) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_16_s0; decide +kernel) cov_a3_16_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_16_s1 : Request := ⟨bankS3_1 83895, 10, 3, 1, 385472, 16⟩
private theorem cov_a3_16_s1 : Cover (Triangular req_a3_16_s1) 2580 2429 [2430, 2436, 2454, 2506, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_16_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 16 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 83895).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 83895).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_16_s1 [2430, 2436, 2454, 2506, 2580] (bankS3_1_ok 83895) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_16_s1; decide +kernel) cov_a3_16_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_16_s2 : Request := ⟨bankS3_2 196508, 35, 3, 1, 385472, 16⟩
private theorem cov_a3_16_s2 : Cover (Triangular req_a3_16_s2) 2580 2429 [2430, 2436, 2453, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_16_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 16 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 196508).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 196508).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_16_s2 [2430, 2436, 2453, 2502, 2580] (bankS3_2_ok 196508) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_16_s2; decide +kernel) cov_a3_16_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_16_s3 : Request := ⟨bankS3_3 430170, 85, 3, 1, 385472, 16⟩
private theorem cov_a3_16_s3 : Cover (Triangular req_a3_16_s3) 2580 2429 [2430, 2436, 2453, 2501, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_16_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 16 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 430170).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 430170).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_16_s3 [2430, 2436, 2453, 2501, 2580] (bankS3_3_ok 430170) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_16_s3; decide +kernel) cov_a3_16_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_16_s4 : Request := ⟨bankS3_4 855831, 170, 3, 1, 385472, 16⟩
private theorem cov_a3_16_s4 : Cover (Triangular req_a3_16_s4) 2580 2429 [2430, 2435, 2450, 2492, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_16_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 16 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 855831).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 855831).shape 179662 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_16_s4 [2430, 2435, 2450, 2492, 2580] (bankS3_4_ok 855831) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_16_s4; decide +kernel) cov_a3_16_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_16_s5 : Request := ⟨bankS3_5 1345991, 260, 3, 1, 385472, 16⟩
private theorem cov_a3_16_s5 : Cover (Triangular req_a3_16_s5) 2580 2429 [2430, 2435, 2449, 2489, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_16_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 16 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1345991).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1345991).shape 179662 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_16_s5 [2430, 2435, 2449, 2489, 2580] (bankS3_5_ok 1345991) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_16_s5; decide +kernel) cov_a3_16_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_16 : List (P1_7.Bank × ℕ) := [(bankS3_0 42347, 0), (bankS3_1 83895, 10), (bankS3_2 196508, 35), (bankS3_3 430170, 85), (bankS3_4 855831, 170), (bankS3_5 1345991, 260)]
theorem avoids_a3_16 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 16 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_16, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_16, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_16_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_16_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_16_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_16_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_16_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_16_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_18_s0 : Request := ⟨bankS3_0 35043, 0, 3, 1, 385472, 18⟩
private theorem cov_a3_18_s0 : Cover (Triangular req_a3_18_s0) 2580 2429 [2431, 2440, 2467, 2548, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 35043).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 35043).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s0 [2431, 2440, 2467, 2548, 2580] (bankS3_0_ok 35043) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s0; decide +kernel) cov_a3_18_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_18_s1 : Request := ⟨bankS3_1 69615, 10, 3, 1, 385472, 18⟩
private theorem cov_a3_18_s1 : Cover (Triangular req_a3_18_s1) 2580 2429 [2431, 2439, 2463, 2533, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 69615).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 69615).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s1 [2431, 2439, 2463, 2533, 2580] (bankS3_1_ok 69615) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s1; decide +kernel) cov_a3_18_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_18_s2 : Request := ⟨bankS3_2 162036, 35, 3, 1, 385472, 18⟩
private theorem cov_a3_18_s2 : Cover (Triangular req_a3_18_s2) 2580 2429 [2430, 2436, 2453, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 162036).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 162036).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s2 [2430, 2436, 2453, 2502, 2580] (bankS3_2_ok 162036) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s2; decide +kernel) cov_a3_18_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_18_s3 : Request := ⟨bankS3_3 353665, 85, 3, 1, 385472, 18⟩
private theorem cov_a3_18_s3 : Cover (Triangular req_a3_18_s3) 2580 2429 [2430, 2436, 2453, 2501, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 353665).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 353665).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s3 [2430, 2436, 2453, 2501, 2580] (bankS3_3_ok 353665) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s3; decide +kernel) cov_a3_18_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_18_s4 : Request := ⟨bankS3_4 701368, 170, 3, 1, 385472, 18⟩
private theorem cov_a3_18_s4 : Cover (Triangular req_a3_18_s4) 2580 2429 [2430, 2435, 2450, 2492, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 701368).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 701368).shape 179662 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s4 [2430, 2435, 2450, 2492, 2580] (bankS3_4_ok 701368) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s4; decide +kernel) cov_a3_18_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_18_s5 : Request := ⟨bankS3_5 1100240, 260, 3, 1, 385472, 18⟩
private theorem cov_a3_18_s5 : Cover (Triangular req_a3_18_s5) 2580 2429 [2430, 2435, 2450, 2492, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1100240).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1100240).shape 179662 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s5 [2430, 2435, 2450, 2492, 2580] (bankS3_5_ok 1100240) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s5; decide +kernel) cov_a3_18_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_18 : List (P1_7.Bank × ℕ) := [(bankS3_0 35043, 0), (bankS3_1 69615, 10), (bankS3_2 162036, 35), (bankS3_3 353665, 85), (bankS3_4 701368, 170), (bankS3_5 1100240, 260)]
theorem avoids_a3_18 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_18, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_18, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_18_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_18_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_18_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_18_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_18_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_18_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_20_s0 : Request := ⟨bankS3_0 27890, 0, 3, 1, 385472, 20⟩
private theorem cov_a3_20_s0 : Cover (Triangular req_a3_20_s0) 2580 2429 [2429, 2432, 2441, 2468, 2549, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_20_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 20 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 27890).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 27890).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s0 [2429, 2432, 2441, 2468, 2549, 2580] (bankS3_0_ok 27890) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_20_s0; decide +kernel) cov_a3_20_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_20_s1 : Request := ⟨bankS3_1 55671, 10, 3, 1, 385472, 20⟩
private theorem cov_a3_20_s1 : Cover (Triangular req_a3_20_s1) 2580 2429 [2429, 2431, 2437, 2455, 2507, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_20_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 20 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 55671).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 55671).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s1 [2429, 2431, 2437, 2455, 2507, 2580] (bankS3_1_ok 55671) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_20_s1; decide +kernel) cov_a3_20_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_20_s2 : Request := ⟨bankS3_2 128219, 35, 3, 1, 385472, 20⟩
private theorem cov_a3_20_s2 : Cover (Triangular req_a3_20_s2) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_20_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 20 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 128219).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 128219).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s2 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_2_ok 128219) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_20_s2; decide +kernel) cov_a3_20_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_20_s3 : Request := ⟨bankS3_3 278377, 85, 3, 1, 385472, 20⟩
private theorem cov_a3_20_s3 : Cover (Triangular req_a3_20_s3) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_20_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 20 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 278377).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 278377).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s3 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_3_ok 278377) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_20_s3; decide +kernel) cov_a3_20_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_20_s4 : Request := ⟨bankS3_4 548830, 170, 3, 1, 385472, 20⟩
private theorem cov_a3_20_s4 : Cover (Triangular req_a3_20_s4) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_20_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 20 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 548830).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 548830).shape 179662 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s4 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_4_ok 548830) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_20_s4; decide +kernel) cov_a3_20_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_20_s5 : Request := ⟨bankS3_5 856829, 260, 3, 1, 385472, 20⟩
private theorem cov_a3_20_s5 : Cover (Triangular req_a3_20_s5) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_20_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 20 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 856829).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 856829).shape 179662 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s5 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_5_ok 856829) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_20_s5; decide +kernel) cov_a3_20_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_20 : List (P1_7.Bank × ℕ) := [(bankS3_0 27890, 0), (bankS3_1 55671, 10), (bankS3_2 128219, 35), (bankS3_3 278377, 85), (bankS3_4 548830, 170), (bankS3_5 856829, 260)]
theorem avoids_a3_20 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 20 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_20, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_20, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_20_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_20_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_20_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_20_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_20_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_20_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_26_s0 : Request := ⟨bankS3_0 14326, 0, 3, 1, 385472, 26⟩
private theorem cov_a3_26_s0 : Cover (Triangular req_a3_26_s0) 2580 2429 [2429, 2432, 2441, 2468, 2549, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_26_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 26 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 14326).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 14326).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_26_s0 [2429, 2432, 2441, 2468, 2549, 2580] (bankS3_0_ok 14326) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_26_s0; decide +kernel) cov_a3_26_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_26_s1 : Request := ⟨bankS3_1 29213, 10, 3, 1, 385472, 26⟩
private theorem cov_a3_26_s1 : Cover (Triangular req_a3_26_s1) 2580 2429 [2429, 2431, 2437, 2455, 2507, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_26_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 26 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 29213).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 29213).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_26_s1 [2429, 2431, 2437, 2455, 2507, 2580] (bankS3_1_ok 29213) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_26_s1; decide +kernel) cov_a3_26_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_26_s2 : Request := ⟨bankS3_2 63107, 35, 3, 1, 385472, 26⟩
private theorem cov_a3_26_s2 : Cover (Triangular req_a3_26_s2) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_26_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 26 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 63107).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 63107).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_26_s2 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_2_ok 63107) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_26_s2; decide +kernel) cov_a3_26_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_26_s3 : Request := ⟨bankS3_3 132055, 85, 3, 1, 385472, 26⟩
private theorem cov_a3_26_s3 : Cover (Triangular req_a3_26_s3) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_26_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 26 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 132055).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 132055).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_26_s3 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_3_ok 132055) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_26_s3; decide +kernel) cov_a3_26_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_26_s4 : Request := ⟨bankS3_4 249610, 170, 3, 1, 385472, 26⟩
private theorem cov_a3_26_s4 : Cover (Triangular req_a3_26_s4) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_26_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 26 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 249610).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 249610).shape 179662 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_26_s4 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_4_ok 249610) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_26_s4; decide +kernel) cov_a3_26_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_26_s5 : Request := ⟨bankS3_5 375687, 260, 3, 1, 385472, 26⟩
private theorem cov_a3_26_s5 : Cover (Triangular req_a3_26_s5) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_26_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 26 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 375687).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 375687).shape 179662 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_26_s5 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_5_ok 375687) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_26_s5; decide +kernel) cov_a3_26_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_26 : List (P1_7.Bank × ℕ) := [(bankS3_0 14326, 0), (bankS3_1 29213, 10), (bankS3_2 63107, 35), (bankS3_3 132055, 85), (bankS3_4 249610, 170), (bankS3_5 375687, 260)]
theorem avoids_a3_26 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 26 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_26, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_26, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_26_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_26_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_26_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_26_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_26_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_26_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a4_1_s0 : Request := ⟨bankS3_0 33963, 0, 4, 1, 513963, 1⟩
private theorem cov_a4_1_s0 : Cover (Triangular req_a4_1_s0) 2580 2429 [2429, 2432, 2441, 2468, 2549, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513963 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 33963).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 33963).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s0 [2429, 2432, 2441, 2468, 2549, 2580] (bankS3_0_ok 33963) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s0; decide +kernel) cov_a4_1_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_1_s1 : Request := ⟨bankS3_1 87972, 20, 4, 1, 513963, 1⟩
private theorem cov_a4_1_s1 : Cover (Triangular req_a4_1_s1) 2580 2429 [2429, 2431, 2437, 2455, 2507, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513963 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 87972).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 87972).shape 179662 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s1 [2429, 2431, 2437, 2455, 2507, 2580] (bankS3_1_ok 87972) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s1; decide +kernel) cov_a4_1_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_1_s2 : Request := ⟨bankS3_2 202800, 60, 4, 1, 513963, 1⟩
private theorem cov_a4_1_s2 : Cover (Triangular req_a4_1_s2) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513963 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 202800).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 202800).shape 179662 h 60 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s2 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_2_ok 202800) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s2; decide +kernel) cov_a4_1_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_1_s3 : Request := ⟨bankS3_3 458229, 145, 4, 1, 513963, 1⟩
private theorem cov_a4_1_s3 : Cover (Triangular req_a4_1_s3) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513963 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 458229).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 458229).shape 179662 h 145 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s3 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_3_ok 458229) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s3; decide +kernel) cov_a4_1_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_1_s4 : Request := ⟨bankS3_4 756036, 250, 4, 1, 513963, 1⟩
private theorem cov_a4_1_s4 : Cover (Triangular req_a4_1_s4) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513963 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 756036).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 756036).shape 179662 h 250 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s4 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_4_ok 756036) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s4; decide +kernel) cov_a4_1_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_1_s5 : Request := ⟨bankS3_5 1073940, 360, 4, 1, 513963, 1⟩
private theorem cov_a4_1_s5 : Cover (Triangular req_a4_1_s5) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513963 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1073940).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1073940).shape 179662 h 360 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s5 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_5_ok 1073940) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s5; decide +kernel) cov_a4_1_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a4_1 : List (P1_7.Bank × ℕ) := [(bankS3_0 33963, 0), (bankS3_1 87972, 20), (bankS3_2 202800, 60), (bankS3_3 458229, 145), (bankS3_4 756036, 250), (bankS3_5 1073940, 360)]
theorem avoids_a4_1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 4 ≤ jetDegree G) (hwt : 513963 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) :
    ∀ st ∈ stages_a4_1, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a4_1, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a4_1_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_1_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_1_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_1_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_1_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_1_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a4_12_s0 : Request := ⟨bankS3_0 22098, 0, 4, 1, 513963, 12⟩
private theorem cov_a4_12_s0 : Cover (Triangular req_a4_12_s0) 2580 2429 [2429, 2432, 2441, 2468, 2549, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_12_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513963 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 22098).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 22098).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_12_s0 [2429, 2432, 2441, 2468, 2549, 2580] (bankS3_0_ok 22098) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_12_s0; decide +kernel) cov_a4_12_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_12_s1 : Request := ⟨bankS3_1 57000, 20, 4, 1, 513963, 12⟩
private theorem cov_a4_12_s1 : Cover (Triangular req_a4_12_s1) 2580 2429 [2429, 2431, 2437, 2455, 2507, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_12_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513963 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 57000).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 57000).shape 179662 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_12_s1 [2429, 2431, 2437, 2455, 2507, 2580] (bankS3_1_ok 57000) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_12_s1; decide +kernel) cov_a4_12_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_12_s2 : Request := ⟨bankS3_2 131027, 60, 4, 1, 513963, 12⟩
private theorem cov_a4_12_s2 : Cover (Triangular req_a4_12_s2) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_12_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513963 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 131027).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 131027).shape 179662 h 60 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_12_s2 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_2_ok 131027) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_12_s2; decide +kernel) cov_a4_12_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_12_s3 : Request := ⟨bankS3_3 295520, 145, 4, 1, 513963, 12⟩
private theorem cov_a4_12_s3 : Cover (Triangular req_a4_12_s3) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_12_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513963 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 295520).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 295520).shape 179662 h 145 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_12_s3 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_3_ok 295520) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_12_s3; decide +kernel) cov_a4_12_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_12_s4 : Request := ⟨bankS3_4 488312, 250, 4, 1, 513963, 12⟩
private theorem cov_a4_12_s4 : Cover (Triangular req_a4_12_s4) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_12_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513963 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 488312).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 488312).shape 179662 h 250 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_12_s4 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_4_ok 488312) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_12_s4; decide +kernel) cov_a4_12_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_12_s5 : Request := ⟨bankS3_5 693859, 360, 4, 1, 513963, 12⟩
private theorem cov_a4_12_s5 : Cover (Triangular req_a4_12_s5) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_12_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513963 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 693859).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 693859).shape 179662 h 360 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_12_s5 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_5_ok 693859) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_12_s5; decide +kernel) cov_a4_12_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a4_12 : List (P1_7.Bank × ℕ) := [(bankS3_0 22098, 0), (bankS3_1 57000, 20), (bankS3_2 131027, 60), (bankS3_3 295520, 145), (bankS3_4 488312, 250), (bankS3_5 693859, 360)]
theorem avoids_a4_12 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 4 ≤ jetDegree G) (hwt : 513963 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) :
    ∀ st ∈ stages_a4_12, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a4_12, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a4_12_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_12_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_12_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_12_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_12_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_12_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a5_1_s0 : Request := ⟨bankS3_0 20529, 0, 5, 1, 642454, 1⟩
private theorem cov_a5_1_s0 : Cover (Triangular req_a5_1_s0) 2580 2429 [2429, 2432, 2441, 2468, 2549, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s0 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 642454 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 20529).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 20529).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s0 [2429, 2432, 2441, 2468, 2549, 2580] (bankS3_0_ok 20529) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s0; decide +kernel) cov_a5_1_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a5_1_s1 : Request := ⟨bankS3_1 48501, 20, 5, 1, 642454, 1⟩
private theorem cov_a5_1_s1 : Cover (Triangular req_a5_1_s1) 2580 2429 [2429, 2431, 2437, 2455, 2507, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 642454 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 48501).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 48501).shape 179662 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s1 [2429, 2431, 2437, 2455, 2507, 2580] (bankS3_1_ok 48501) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s1; decide +kernel) cov_a5_1_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a5_1_s2 : Request := ⟨bankS3_2 108805, 65, 5, 1, 642454, 1⟩
private theorem cov_a5_1_s2 : Cover (Triangular req_a5_1_s2) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s2 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 642454 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 108805).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 108805).shape 179662 h 65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s2 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_2_ok 108805) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s2; decide +kernel) cov_a5_1_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a5_1_s3 : Request := ⟨bankS3_3 242376, 165, 5, 1, 642454, 1⟩
private theorem cov_a5_1_s3 : Cover (Triangular req_a5_1_s3) 2580 2429 [2429, 2431, 2437, 2454, 2503, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s3 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 642454 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 242376).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 242376).shape 179662 h 165 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s3 [2429, 2431, 2437, 2454, 2503, 2580] (bankS3_3_ok 242376) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s3; decide +kernel) cov_a5_1_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a5_1_s4 : Request := ⟨bankS3_4 430920, 300, 5, 1, 642454, 1⟩
private theorem cov_a5_1_s4 : Cover (Triangular req_a5_1_s4) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 642454 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 430920).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 430920).shape 179662 h 300 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s4 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_4_ok 430920) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s4; decide +kernel) cov_a5_1_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a5_1_s5 : Request := ⟨bankS3_5 603987, 420, 5, 1, 642454, 1⟩
private theorem cov_a5_1_s5 : Cover (Triangular req_a5_1_s5) 2580 2429 [2429, 2431, 2437, 2454, 2502, 2580] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s5 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 642454 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 603987).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 603987).shape 179662 h 420 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s5 [2429, 2431, 2437, 2454, 2502, 2580] (bankS3_5_ok 603987) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s5; decide +kernel) cov_a5_1_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a5_1 : List (P1_7.Bank × ℕ) := [(bankS3_0 20529, 0), (bankS3_1 48501, 20), (bankS3_2 108805, 65), (bankS3_3 242376, 165), (bankS3_4 430920, 300), (bankS3_5 603987, 420)]
theorem avoids_a5_1 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 5 ≤ jetDegree G) (hwt : 642454 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) :
    ∀ st ∈ stages_a5_1, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a5_1, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a5_1_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a5_1_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a5_1_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a5_1_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a5_1_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a5_1_s5 lo hi Crt word M irr sl us ha hwt hs

end
end Koala6978.Band2429.RescueSrc

end
