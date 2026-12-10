import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.Z6969FastCeil
import ProximityPrize.SubmissionLower.Z6969Pack0589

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
  | ⟨0, _⟩ => Research6969.TransitionBanks.bank92 u
  | ⟨1, _⟩ => Research6969.TransitionBanks.bank112 u
  | ⟨2, _⟩ => Research6969.TransitionBanks.bank145 u
  | ⟨3, _⟩ => Research6969.TransitionBanks.bank210 u
  | ⟨4, _⟩ => Research6969.TransitionBanks.bank247 u

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ :=
  cutoffCount (helperBank k).shape 179662 h (helperReserve k) - 1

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

private theorem req_val_eq (k : Fin 5) (t : HelperTest) (h : ℕ) (hi : h ≤ 2735) :
    value (helperReq k t) h =
      surplus (bankAt k (testCap k t)) 179662 h (helperReserve k) t.slope t.excess t.seed :=
  value_eq (helperReq k t) h (by fin_cases k <;> cases t <;> decide)
    (by
      have hJ : (helperReq k t).bank.shape.J ≤ 645 := by fin_cases k <;> cases t <;> decide
      omega)

private theorem v_0_two_0 : value (helperReq 0 .twoSlopes) 2581 = 733776029921788 := by decide +kernel
private theorem v_0_two_1 : value (helperReq 0 .twoSlopes) 2582 = 772341199007336 := by decide +kernel
private theorem v_0_seed_0 : value (helperReq 0 .seedBoundary) 2581 = 7555692673871524 := by decide +kernel
private theorem v_0_seed_1 : value (helperReq 0 .seedBoundary) 2582 = 7596900972226328 := by decide +kernel
private theorem v_0_mix_0 : value (helperReq 0 .mixedBoundary) 2581 = 8324186569974898 := by decide +kernel
private theorem v_0_mix_1 : value (helperReq 0 .mixedBoundary) 2582 = 8365692618773756 := by decide +kernel
private theorem v_0_jet_0 : value (helperReq 0 .jetBoundary) 2581 = 3085258362404452 := by decide +kernel
private theorem v_0_jet_1 : value (helperReq 0 .jetBoundary) 2582 = 3124734605621144 := by decide +kernel
private theorem v_1_two_0 : value (helperReq 1 .twoSlopes) 2581 = 1760976279291022 := by decide +kernel
private theorem v_1_two_1 : value (helperReq 1 .twoSlopes) 2582 = 1851898277515634 := by decide +kernel
private theorem v_1_seed_0 : value (helperReq 1 .seedBoundary) 2581 = 17550680678112480 := by decide +kernel
private theorem v_1_seed_1 : value (helperReq 1 .seedBoundary) 2582 = 17647720345612110 := by decide +kernel
private theorem v_1_mix_0 : value (helperReq 1 .mixedBoundary) 2581 = 19488631444443990 := by decide +kernel
private theorem v_1_mix_1 : value (helperReq 1 .mixedBoundary) 2582 = 19586421964623330 := by decide +kernel
private theorem v_1_jet_0 : value (helperReq 1 .jetBoundary) 2581 = 7940282726979354 := by decide +kernel
private theorem v_1_jet_1 : value (helperReq 1 .jetBoundary) 2582 = 8033598877256538 := by decide +kernel
private theorem v_2_two_0 : value (helperReq 2 .twoSlopes) 2581 = 7235666010120538 := by decide +kernel
private theorem v_2_two_1 : value (helperReq 2 .twoSlopes) 2582 = 7601395382301236 := by decide +kernel
private theorem v_2_seed_0 : value (helperReq 2 .seedBoundary) 2581 = 69380144783351754 := by decide +kernel
private theorem v_2_seed_1 : value (helperReq 2 .seedBoundary) 2582 = 69769951830376788 := by decide +kernel
private theorem v_2_mix_0 : value (helperReq 2 .mixedBoundary) 2581 = 77488031860101948 := by decide +kernel
private theorem v_2_mix_1 : value (helperReq 2 .mixedBoundary) 2582 = 77880980281430256 := by decide +kernel
private theorem v_2_jet_0 : value (helperReq 2 .jetBoundary) 2581 = 31435403339518012 := by decide +kernel
private theorem v_2_jet_1 : value (helperReq 2 .jetBoundary) 2582 = 31810508820698864 := by decide +kernel
private theorem v_3_two_0 : value (helperReq 3 .twoSlopes) 2581 = 170849500880172526 := by decide +kernel
private theorem v_3_two_1 : value (helperReq 3 .twoSlopes) 2582 = 179175724757010942 := by decide +kernel
private theorem v_3_seed_0 : value (helperReq 3 .seedBoundary) 2581 = 1578615961386527936 := by decide +kernel
private theorem v_3_seed_1 : value (helperReq 3 .seedBoundary) 2582 = 1587487619769567962 := by decide +kernel
private theorem v_3_mix_0 : value (helperReq 3 .mixedBoundary) 2581 = 1777481109770051424 := by decide +kernel
private theorem v_3_mix_1 : value (helperReq 3 .mixedBoundary) 2582 = 1786429817803763098 := by decide +kernel
private theorem v_3_jet_0 : value (helperReq 3 .jetBoundary) 2581 = 770353655155391440 := by decide +kernel
private theorem v_3_jet_1 : value (helperReq 3 .jetBoundary) 2582 = 778912154954072250 := by decide +kernel
private theorem v_4_two_0 : value (helperReq 4 .twoSlopes) 2581 = 11857461797525679022 := by decide +kernel
private theorem v_4_two_1 : value (helperReq 4 .twoSlopes) 2582 = 12423690074887284945 := by decide +kernel
private theorem v_4_seed_0 : value (helperReq 4 .seedBoundary) 2581 = 102541051322750247851 := by decide +kernel
private theorem v_4_seed_1 : value (helperReq 4 .seedBoundary) 2582 = 103142807157863735302 := by decide +kernel
private theorem v_4_mix_0 : value (helperReq 4 .mixedBoundary) 2581 = 116255221296510316358 := by decide +kernel
private theorem v_4_mix_1 : value (helperReq 4 .mixedBoundary) 2582 = 116863012785411453064 := by decide +kernel
private theorem v_4_jet_0 : value (helperReq 4 .jetBoundary) 2581 = 46726201551855567274 := by decide +kernel
private theorem v_4_jet_1 : value (helperReq 4 .jetBoundary) 2582 = 47307054249689422016 := by decide +kernel

private theorem pos_mono_of {r : Request} {a b : ℤ} (h1 : value r 2581 = a) (h2 : value r 2582 = b)
    (ha : 0 < a) (hab : a ≤ b) : 0 < value r 2581 ∧ value r 2581 ≤ value r 2582 := by
  rw [h1, h2]; exact ⟨ha, hab⟩

private theorem vals_ok (k : Fin 5) (t : HelperTest) :
    0 < value (helperReq k t) 2581 ∧
    value (helperReq k t) 2581 ≤ value (helperReq k t) 2582 := by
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

theorem helper_surplus (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 33911) :
    debit h (bankAt k (testCap k t)) <
      gain (bankAt k (testCap k t)).shape 179662 h (helperReserve k) t.slope t.excess t.seed := by
  have hv := vals_ok k t
  rw [req_val_eq k t 2581 (by decide), req_val_eq k t 2582 (by decide)] at hv
  exact surplus_positive _ _ 2581 _ _ _ _ _ lo (by
    have hJ : (bankAt k (testCap k t)).shape.J ≤ 645 := by fin_cases k <;> cases t <;> decide
    omega) hv.1 hv.2

theorem helper_test_width (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 33911) :
    WidthGuard (bankAt k (testCap k t)) 179662 h (helperReserve k) := by
  have w0 : WidthGuard (bankAt k (testCap k t)) 179662 2581 (helperReserve k) := by
    fin_cases k <;> cases t <;> unfold WidthGuard <;> decide +kernel
  have rfit : 2 * helperReserve k ≤ (bankAt k (testCap k t)).shape.B := by
    fin_cases k <;> cases t <;> decide
  exact width_at_height _ _ 2581 h _ lo (by omega) rfit w0

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 33911) :
    WidthGuard (helperBank k) 179662 h (helperReserve k) := by
  have w0 : WidthGuard (helperBank k) 179662 2581 (helperReserve k) := by
    fin_cases k <;> unfold WidthGuard <;> decide +kernel
  have rfit : 2 * helperReserve k ≤ (helperBank k).shape.B := by fin_cases k <;> decide
  exact width_at_height _ _ 2581 h _ lo (by omega) rfit w0

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 33911) :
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
    (lo : 2581 ≤ h) (hi : h ≤ 33911) (t : HelperTest) {G : Jet} (irr : Irreducible G)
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
    (lo : 2581 ≤ h) (hi : h ≤ 33911) :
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
    (lo : 2581 ≤ h) (hi : h ≤ 33911) {G : Jet} (irr : Irreducible G)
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
    (lo : 2581 ≤ h) (hi : h ≤ 33911) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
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
end Koala6978.Band2581.Helper5
