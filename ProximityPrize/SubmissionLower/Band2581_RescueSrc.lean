import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Z6969CoverFast
import ProximityPrize.SubmissionLower.Z6969FastCeil
import ProximityPrize.SubmissionLower.Z6969FastHist
import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.Z6969Pack0589

set_option Elab.async true
-- merged module: Band2581_Helper5
section
set_option Elab.async true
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

end

-- merged module: Band2581_HelperForbid
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Koala6978.Band2581.HelperForbid
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969
open PhysicalWindow
open Koala6978.Band2581.Helper5 (helperBank helperReserve helperCutoff helper_bank_ok)
open Research6966
open scoped Classical

def forbidCutoff (k : Fin 5) (a : ℕ) : ℕ :=
  match k.val, a with
  | 0, 2 => 36
  | 0, 3 => 33
  | 0, 4 => 28
  | 0, 5 => 22
  | 0, 6 => 14
  | 0, 7 => 4
  | 1, 2 => 37
  | 1, 3 => 33
  | 1, 4 => 28
  | 1, 5 => 22
  | 1, 6 => 14
  | 1, 7 => 3
  | 2, 2 => 38
  | 2, 3 => 34
  | 2, 4 => 29
  | 2, 5 => 23
  | 2, 6 => 14
  | 2, 7 => 3
  | 3, 2 => 38
  | 3, 3 => 34
  | 3, 4 => 29
  | 3, 5 => 23
  | 3, 6 => 14
  | 3, 7 => 3
  | 4, 2 => 39
  | 4, 3 => 35
  | 4, 4 => 30
  | 4, 5 => 24
  | 4, 6 => 16
  | 4, 7 => 5
  | _, _ => 57

theorem avoiding_of_tri_cover (req : Request) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - 2733) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179662 2581 req.reserve)
    (hcov : Cover (Triangular req) 2733 2581 ends)
    {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733)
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
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179662 2581 h req.reserve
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
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (hi : h ≤ 2733)
    (sl : G.natDegree = 1) (ha : a ≤ jetDegree G) :
    a * 128338 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw := by
  have h1 := HelperWeightCap.weight_lower M irr.ne_zero (131071 - h) (by omega)
  rw [sl] at h1
  have hmono : 128338 * jetDegree G ≤ (131071 - h) * jetDegree G := Nat.mul_le_mul_right _ (by omega)
  have h2 : 128338 * a ≤ 128338 * jetDegree G := Nat.mul_le_mul_left _ ha
  have h3 : a * 128338 = 128338 * a := Nat.mul_comm _ _
  omega

private def req_0_2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 256675, 36⟩
private theorem cov_0_2 : Cover (Triangular req_0_2) 2733 2581 [2590, 2622, 2725, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 385013, 33⟩
private theorem cov_0_3 : Cover (Triangular req_0_3) 2733 2581 [2606, 2690, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 513351, 28⟩
private theorem cov_0_4 : Cover (Triangular req_0_4) 2733 2581 [2593, 2635, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 641689, 22⟩
private theorem cov_0_5 : Cover (Triangular req_0_5) 2733 2581 [2592, 2631, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 770027, 14⟩
private theorem cov_0_6 : Cover (Triangular req_0_6) 2733 2581 [2592, 2631, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 898365, 4⟩
private theorem cov_0_7 : Cover (Triangular req_0_7) 2733 2581 [2596, 2648, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_2 : Request := ⟨helperBank 1, helperReserve 1, 2, 1, 256675, 37⟩
private theorem cov_1_2 : Cover (Triangular req_1_2) 2733 2581 [2599, 2658, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 385013, 33⟩
private theorem cov_1_3 : Cover (Triangular req_1_3) 2733 2581 [2593, 2633, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 513351, 28⟩
private theorem cov_1_4 : Cover (Triangular req_1_4) 2733 2581 [2586, 2604, 2660, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 641689, 22⟩
private theorem cov_1_5 : Cover (Triangular req_1_5) 2733 2581 [2590, 2621, 2717, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 770027, 14⟩
private theorem cov_1_6 : Cover (Triangular req_1_6) 2733 2581 [2597, 2649, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 898365, 3⟩
private theorem cov_1_7 : Cover (Triangular req_1_7) 2733 2581 [2591, 2625, 2731, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_2 : Request := ⟨helperBank 2, helperReserve 2, 2, 1, 256675, 38⟩
private theorem cov_2_2 : Cover (Triangular req_2_2) 2733 2581 [2607, 2687, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 385013, 34⟩
private theorem cov_2_3 : Cover (Triangular req_2_3) 2733 2581 [2602, 2667, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 513351, 29⟩
private theorem cov_2_4 : Cover (Triangular req_2_4) 2733 2581 [2595, 2639, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 641689, 23⟩
private theorem cov_2_5 : Cover (Triangular req_2_5) 2733 2581 [2598, 2651, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 770027, 14⟩
private theorem cov_2_6 : Cover (Triangular req_2_6) 2733 2581 [2587, 2608, 2670, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 898365, 3⟩
private theorem cov_2_7 : Cover (Triangular req_2_7) 2733 2581 [2584, 2596, 2631, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_2 : Request := ⟨helperBank 3, helperReserve 3, 2, 1, 256675, 38⟩
private theorem cov_3_2 : Cover (Triangular req_3_2) 2733 2581 [2592, 2625, 2716, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 385013, 34⟩
private theorem cov_3_3 : Cover (Triangular req_3_3) 2733 2581 [2590, 2617, 2691, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 513351, 29⟩
private theorem cov_3_4 : Cover (Triangular req_3_4) 2733 2581 [2586, 2603, 2650, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 641689, 23⟩
private theorem cov_3_5 : Cover (Triangular req_3_5) 2733 2581 [2593, 2629, 2728, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 770027, 14⟩
private theorem cov_3_6 : Cover (Triangular req_3_6) 2733 2581 [2588, 2610, 2670, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 898365, 3⟩
private theorem cov_3_7 : Cover (Triangular req_3_7) 2733 2581 [2589, 2613, 2679, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_2 : Request := ⟨helperBank 4, helperReserve 4, 2, 1, 256675, 39⟩
private theorem cov_4_2 : Cover (Triangular req_4_2) 2733 2581 [2594, 2631, 2729, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 385013, 35⟩
private theorem cov_4_3 : Cover (Triangular req_4_3) 2733 2581 [2592, 2623, 2705, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 513351, 30⟩
private theorem cov_4_4 : Cover (Triangular req_4_4) 2733 2581 [2588, 2609, 2664, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 641689, 24⟩
private theorem cov_4_5 : Cover (Triangular req_4_5) 2733 2581 [2592, 2624, 2708, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 770027, 16⟩
private theorem cov_4_6 : Cover (Triangular req_4_6) 2733 2581 [2598, 2646, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 898365, 5⟩
private theorem cov_4_7 : Cover (Triangular req_4_7) 2733 2581 [2594, 2631, 2729, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)

theorem seed_lt_forbidCutoff (k : Fin 5) {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733)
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
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_2 [2590, 2622, 2725, 2733] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_2; decide +kernel) cov_0_2 lo hi Crt word M irr (by omega) us (by change 2 ≤ _; omega) (raw_wt_ge (a := 2) M irr hi sl (by omega)) (by change 36 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_3 [2606, 2690, 2733] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_3; decide +kernel) cov_0_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 33 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_4 [2593, 2635, 2733] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_4; decide +kernel) cov_0_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 28 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_5 [2592, 2631, 2733] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_5; decide +kernel) cov_0_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 22 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_6 [2592, 2631, 2733] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_6; decide +kernel) cov_0_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 14 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_7 [2596, 2648, 2733] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_7; decide +kernel) cov_0_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 4 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_2 [2599, 2658, 2733] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_2; decide +kernel) cov_1_2 lo hi Crt word M irr (by omega) us (by change 2 ≤ _; omega) (raw_wt_ge (a := 2) M irr hi sl (by omega)) (by change 37 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_3 [2593, 2633, 2733] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_3; decide +kernel) cov_1_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 33 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_4 [2586, 2604, 2660, 2733] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_4; decide +kernel) cov_1_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 28 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_5 [2590, 2621, 2717, 2733] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_5; decide +kernel) cov_1_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 22 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_6 [2597, 2649, 2733] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_6; decide +kernel) cov_1_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 14 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_7 [2591, 2625, 2731, 2733] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_7; decide +kernel) cov_1_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 3 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_2 [2607, 2687, 2733] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_2; decide +kernel) cov_2_2 lo hi Crt word M irr (by omega) us (by change 2 ≤ _; omega) (raw_wt_ge (a := 2) M irr hi sl (by omega)) (by change 38 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_3 [2602, 2667, 2733] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_3; decide +kernel) cov_2_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 34 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_4 [2595, 2639, 2733] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_4; decide +kernel) cov_2_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 29 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_5 [2598, 2651, 2733] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_5; decide +kernel) cov_2_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 23 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_6 [2587, 2608, 2670, 2733] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_6; decide +kernel) cov_2_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 14 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_7 [2584, 2596, 2631, 2733] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_7; decide +kernel) cov_2_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 3 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_2 [2592, 2625, 2716, 2733] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_2; decide +kernel) cov_3_2 lo hi Crt word M irr (by omega) us (by change 2 ≤ _; omega) (raw_wt_ge (a := 2) M irr hi sl (by omega)) (by change 38 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_3 [2590, 2617, 2691, 2733] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_3; decide +kernel) cov_3_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 34 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_4 [2586, 2603, 2650, 2733] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_4; decide +kernel) cov_3_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 29 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_5 [2593, 2629, 2728, 2733] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_5; decide +kernel) cov_3_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 23 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_6 [2588, 2610, 2670, 2733] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_6; decide +kernel) cov_3_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 14 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_7 [2589, 2613, 2679, 2733] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_7; decide +kernel) cov_3_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 3 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_2 [2594, 2631, 2729, 2733] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_2; decide +kernel) cov_4_2 lo hi Crt word M irr (by omega) us (by change 2 ≤ _; omega) (raw_wt_ge (a := 2) M irr hi sl (by omega)) (by change 39 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_3 [2592, 2623, 2705, 2733] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_3; decide +kernel) cov_4_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 35 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_4 [2588, 2609, 2664, 2733] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_4; decide +kernel) cov_4_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 30 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_5 [2592, 2624, 2708, 2733] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_5; decide +kernel) cov_4_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 24 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_6 [2598, 2646, 2733] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_6; decide +kernel) cov_4_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 16 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_7 [2594, 2631, 2729, 2733] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_7; decide +kernel) cov_4_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 5 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))

end
end Koala6978.Band2581.HelperForbid

end

-- merged module: Band2581_RescueSrc
section
set_option Elab.async true
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Koala6978.Band2581.RescueSrc
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open Koala6978.Band2581.HelperForbid (avoiding_of_tri_cover)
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

private def req_a2_31_s0 : Request := ⟨bankS2_0 9372, 0, 2, 1, 298914, 31⟩
private theorem cov_a2_31_s0 : Cover (Triangular req_a2_31_s0) 2733 2581 [2615, 2708, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s0 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 298914 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_0 9372).shape (Lower6960.HelperSource.cutoffCount (bankS2_0 9372).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s0 [2615, 2708, 2733] (bankS2_0_ok 9372) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s0; decide +kernel) cov_a2_31_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_31_s1 : Request := ⟨bankS2_1 20920, 10, 2, 1, 298914, 31⟩
private theorem cov_a2_31_s1 : Cover (Triangular req_a2_31_s1) 2733 2581 [2615, 2706, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s1 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 298914 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_1 20920).shape (Lower6960.HelperSource.cutoffCount (bankS2_1 20920).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s1 [2615, 2706, 2733] (bankS2_1_ok 20920) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s1; decide +kernel) cov_a2_31_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_31_s2 : Request := ⟨bankS2_2 29868, 25, 2, 1, 298914, 31⟩
private theorem cov_a2_31_s2 : Cover (Triangular req_a2_31_s2) 2733 2581 [2615, 2705, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s2 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 298914 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_2 29868).shape (Lower6960.HelperSource.cutoffCount (bankS2_2 29868).shape 179662 h 25 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s2 [2615, 2705, 2733] (bankS2_2_ok 29868) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s2; decide +kernel) cov_a2_31_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_31_s3 : Request := ⟨bankS2_3 60405, 65, 2, 1, 298914, 31⟩
private theorem cov_a2_31_s3 : Cover (Triangular req_a2_31_s3) 2733 2581 [2615, 2705, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s3 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 298914 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_3 60405).shape (Lower6960.HelperSource.cutoffCount (bankS2_3 60405).shape 179662 h 65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s3 [2615, 2705, 2733] (bankS2_3_ok 60405) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s3; decide +kernel) cov_a2_31_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_31_s4 : Request := ⟨bankS2_4 91542, 110, 2, 1, 298914, 31⟩
private theorem cov_a2_31_s4 : Cover (Triangular req_a2_31_s4) 2733 2581 [2615, 2705, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s4 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 298914 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_4 91542).shape (Lower6960.HelperSource.cutoffCount (bankS2_4 91542).shape 179662 h 110 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s4 [2615, 2705, 2733] (bankS2_4_ok 91542) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s4; decide +kernel) cov_a2_31_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_31_s5 : Request := ⟨bankS2_5 135414, 175, 2, 1, 298914, 31⟩
private theorem cov_a2_31_s5 : Cover (Triangular req_a2_31_s5) 2733 2581 [2615, 2705, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s5 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 298914 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_5 135414).shape (Lower6960.HelperSource.cutoffCount (bankS2_5 135414).shape 179662 h 175 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s5 [2615, 2705, 2733] (bankS2_5_ok 135414) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s5; decide +kernel) cov_a2_31_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a2_31 : List (P1_7.Bank × ℕ) := [(bankS2_0 9372, 0), (bankS2_1 20920, 10), (bankS2_2 29868, 25), (bankS2_3 60405, 65), (bankS2_4 91542, 110), (bankS2_5 135414, 175)]
private def req_a3_1_s0 : Request := ⟨bankS3_0 32531, 0, 3, 1, 385013, 1⟩
private theorem cov_a3_1_s0 : Cover (Triangular req_a3_1_s0) 2733 2581 [2615, 2710, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s0 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385013 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 32531).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 32531).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s0 [2615, 2710, 2733] (bankS3_0_ok 32531) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s0; decide +kernel) cov_a3_1_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_1_s1 : Request := ⟨bankS3_1 67572, 10, 3, 1, 385013, 1⟩
private theorem cov_a3_1_s1 : Cover (Triangular req_a3_1_s1) 2733 2581 [2615, 2707, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s1 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385013 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 67572).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 67572).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s1 [2615, 2707, 2733] (bankS3_1_ok 67572) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s1; decide +kernel) cov_a3_1_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_1_s2 : Request := ⟨bankS3_2 143583, 35, 3, 1, 385013, 1⟩
private theorem cov_a3_1_s2 : Cover (Triangular req_a3_1_s2) 2733 2581 [2615, 2706, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s2 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385013 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 143583).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 143583).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s2 [2615, 2706, 2733] (bankS3_2_ok 143583) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s2; decide +kernel) cov_a3_1_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_1_s3 : Request := ⟨bankS3_3 296335, 85, 3, 1, 385013, 1⟩
private theorem cov_a3_1_s3 : Cover (Triangular req_a3_1_s3) 2733 2581 [2615, 2706, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s3 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385013 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 296335).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 296335).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s3 [2615, 2706, 2733] (bankS3_3_ok 296335) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s3; decide +kernel) cov_a3_1_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_1_s4 : Request := ⟨bankS3_4 487054, 130, 3, 1, 385013, 1⟩
private theorem cov_a3_1_s4 : Cover (Triangular req_a3_1_s4) 2733 2581 [2615, 2705, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s4 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385013 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 487054).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 487054).shape 179662 h 130 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s4 [2615, 2705, 2733] (bankS3_4_ok 487054) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s4; decide +kernel) cov_a3_1_s4 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_1 : List (P1_7.Bank × ℕ) := [(bankS3_0 32531, 0), (bankS3_1 67572, 10), (bankS3_2 143583, 35), (bankS3_3 296335, 85), (bankS3_4 487054, 130)]
private def req_a3_10_s0 : Request := ⟨bankS3_0 21097, 0, 3, 1, 385013, 10⟩
private theorem cov_a3_10_s0 : Cover (Triangular req_a3_10_s0) 2733 2581 [2615, 2710, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s0 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385013 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 21097).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 21097).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s0 [2615, 2710, 2733] (bankS3_0_ok 21097) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s0; decide +kernel) cov_a3_10_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_10_s1 : Request := ⟨bankS3_1 43871, 10, 3, 1, 385013, 10⟩
private theorem cov_a3_10_s1 : Cover (Triangular req_a3_10_s1) 2733 2581 [2615, 2707, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s1 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385013 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 43871).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 43871).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s1 [2615, 2707, 2733] (bankS3_1_ok 43871) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s1; decide +kernel) cov_a3_10_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_10_s2 : Request := ⟨bankS3_2 93072, 35, 3, 1, 385013, 10⟩
private theorem cov_a3_10_s2 : Cover (Triangular req_a3_10_s2) 2733 2581 [2615, 2706, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s2 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385013 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 93072).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 93072).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s2 [2615, 2706, 2733] (bankS3_2_ok 93072) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s2; decide +kernel) cov_a3_10_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_10_s3 : Request := ⟨bankS3_3 192004, 85, 3, 1, 385013, 10⟩
private theorem cov_a3_10_s3 : Cover (Triangular req_a3_10_s3) 2733 2581 [2615, 2706, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s3 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385013 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 192004).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 192004).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s3 [2615, 2706, 2733] (bankS3_3_ok 192004) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s3; decide +kernel) cov_a3_10_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_10_s4 : Request := ⟨bankS3_4 356016, 170, 3, 1, 385013, 10⟩
private theorem cov_a3_10_s4 : Cover (Triangular req_a3_10_s4) 2733 2581 [2615, 2705, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s4 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385013 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 356016).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 356016).shape 179662 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s4 [2615, 2705, 2733] (bankS3_4_ok 356016) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s4; decide +kernel) cov_a3_10_s4 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_10 : List (P1_7.Bank × ℕ) := [(bankS3_0 21097, 0), (bankS3_1 43871, 10), (bankS3_2 93072, 35), (bankS3_3 192004, 85), (bankS3_4 356016, 170)]
private def req_a3_18_s0 : Request := ⟨bankS3_0 12761, 0, 3, 1, 385013, 18⟩
private theorem cov_a3_18_s0 : Cover (Triangular req_a3_18_s0) 2733 2581 [2615, 2710, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s0 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385013 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 12761).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 12761).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s0 [2615, 2710, 2733] (bankS3_0_ok 12761) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s0; decide +kernel) cov_a3_18_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_18_s1 : Request := ⟨bankS3_1 26581, 10, 3, 1, 385013, 18⟩
private theorem cov_a3_18_s1 : Cover (Triangular req_a3_18_s1) 2733 2581 [2615, 2708, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s1 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385013 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 26581).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 26581).shape 179662 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s1 [2615, 2708, 2733] (bankS3_1_ok 26581) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s1; decide +kernel) cov_a3_18_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_18_s2 : Request := ⟨bankS3_2 55855, 35, 3, 1, 385013, 18⟩
private theorem cov_a3_18_s2 : Cover (Triangular req_a3_18_s2) 2733 2581 [2615, 2706, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s2 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385013 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 55855).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 55855).shape 179662 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s2 [2615, 2706, 2733] (bankS3_2_ok 55855) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s2; decide +kernel) cov_a3_18_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_18_s3 : Request := ⟨bankS3_3 114726, 85, 3, 1, 385013, 18⟩
private theorem cov_a3_18_s3 : Cover (Triangular req_a3_18_s3) 2733 2581 [2615, 2706, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s3 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385013 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 114726).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 114726).shape 179662 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s3 [2615, 2706, 2733] (bankS3_3_ok 114726) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s3; decide +kernel) cov_a3_18_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_18_s4 : Request := ⟨bankS3_4 211801, 170, 3, 1, 385013, 18⟩
private theorem cov_a3_18_s4 : Cover (Triangular req_a3_18_s4) 2733 2581 [2615, 2705, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s4 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385013 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 211801).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 211801).shape 179662 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s4 [2615, 2705, 2733] (bankS3_4_ok 211801) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s4; decide +kernel) cov_a3_18_s4 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_18 : List (P1_7.Bank × ℕ) := [(bankS3_0 12761, 0), (bankS3_1 26581, 10), (bankS3_2 55855, 35), (bankS3_3 114726, 85), (bankS3_4 211801, 170)]
private def req_a4_1_s0 : Request := ⟨bankS3_0 19906, 0, 4, 1, 513351, 1⟩
private theorem cov_a4_1_s0 : Cover (Triangular req_a4_1_s0) 2733 2581 [2615, 2710, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s0 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513351 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 19906).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 19906).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s0 [2615, 2710, 2733] (bankS3_0_ok 19906) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s0; decide +kernel) cov_a4_1_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_1_s1 : Request := ⟨bankS3_1 47339, 20, 4, 1, 513351, 1⟩
private theorem cov_a4_1_s1 : Cover (Triangular req_a4_1_s1) 2733 2581 [2615, 2707, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s1 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513351 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 47339).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 47339).shape 179662 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s1 [2615, 2707, 2733] (bankS3_1_ok 47339) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s1; decide +kernel) cov_a4_1_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_1_s2 : Request := ⟨bankS3_2 102500, 60, 4, 1, 513351, 1⟩
private theorem cov_a4_1_s2 : Cover (Triangular req_a4_1_s2) 2733 2581 [2615, 2706, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s2 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513351 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 102500).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 102500).shape 179662 h 60 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s2 [2615, 2706, 2733] (bankS3_2_ok 102500) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s2; decide +kernel) cov_a4_1_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_1_s3 : Request := ⟨bankS3_3 218282, 145, 4, 1, 513351, 1⟩
private theorem cov_a4_1_s3 : Cover (Triangular req_a4_1_s3) 2733 2581 [2615, 2706, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s3 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513351 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 218282).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 218282).shape 179662 h 145 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s3 [2615, 2706, 2733] (bankS3_3_ok 218282) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s3; decide +kernel) cov_a4_1_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_1_s4 : Request := ⟨bankS3_4 377047, 250, 4, 1, 513351, 1⟩
private theorem cov_a4_1_s4 : Cover (Triangular req_a4_1_s4) 2733 2581 [2615, 2705, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s4 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513351 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 377047).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 377047).shape 179662 h 250 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s4 [2615, 2705, 2733] (bankS3_4_ok 377047) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s4; decide +kernel) cov_a4_1_s4 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a4_1 : List (P1_7.Bank × ℕ) := [(bankS3_0 19906, 0), (bankS3_1 47339, 20), (bankS3_2 102500, 60), (bankS3_3 218282, 145), (bankS3_4 377047, 250)]
private def req_a4_10_s0 : Request := ⟨bankS3_0 14297, 0, 4, 1, 513351, 10⟩
private theorem cov_a4_10_s0 : Cover (Triangular req_a4_10_s0) 2733 2581 [2615, 2710, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_10_s0 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513351 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 14297).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 14297).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s0 [2615, 2710, 2733] (bankS3_0_ok 14297) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_10_s0; decide +kernel) cov_a4_10_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_10_s1 : Request := ⟨bankS3_1 33917, 20, 4, 1, 513351, 10⟩
private theorem cov_a4_10_s1 : Cover (Triangular req_a4_10_s1) 2733 2581 [2615, 2708, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_10_s1 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513351 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 33917).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 33917).shape 179662 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s1 [2615, 2708, 2733] (bankS3_1_ok 33917) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_10_s1; decide +kernel) cov_a4_10_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_10_s2 : Request := ⟨bankS3_2 73310, 60, 4, 1, 513351, 10⟩
private theorem cov_a4_10_s2 : Cover (Triangular req_a4_10_s2) 2733 2581 [2615, 2706, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_10_s2 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513351 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 73310).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 73310).shape 179662 h 60 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s2 [2615, 2706, 2733] (bankS3_2_ok 73310) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_10_s2; decide +kernel) cov_a4_10_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_10_s3 : Request := ⟨bankS3_3 155957, 145, 4, 1, 513351, 10⟩
private theorem cov_a4_10_s3 : Cover (Triangular req_a4_10_s3) 2733 2581 [2615, 2706, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_10_s3 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513351 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 155957).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 155957).shape 179662 h 145 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s3 [2615, 2706, 2733] (bankS3_3_ok 155957) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_10_s3; decide +kernel) cov_a4_10_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_10_s4 : Request := ⟨bankS3_4 269614, 250, 4, 1, 513351, 10⟩
private theorem cov_a4_10_s4 : Cover (Triangular req_a4_10_s4) 2733 2581 [2615, 2705, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_10_s4 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513351 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 269614).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 269614).shape 179662 h 250 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s4 [2615, 2705, 2733] (bankS3_4_ok 269614) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_10_s4; decide +kernel) cov_a4_10_s4 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a4_10 : List (P1_7.Bank × ℕ) := [(bankS3_0 14297, 0), (bankS3_1 33917, 20), (bankS3_2 73310, 60), (bankS3_3 155957, 145), (bankS3_4 269614, 250)]
private def req_a5_1_s0 : Request := ⟨bankS3_0 14417, 0, 5, 1, 641689, 1⟩
private theorem cov_a5_1_s0 : Cover (Triangular req_a5_1_s0) 2733 2581 [2615, 2710, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s0 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 641689 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 14417).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 14417).shape 179662 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s0 [2615, 2710, 2733] (bankS3_0_ok 14417) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s0; decide +kernel) cov_a5_1_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a5_1_s1 : Request := ⟨bankS3_1 32993, 20, 5, 1, 641689, 1⟩
private theorem cov_a5_1_s1 : Cover (Triangular req_a5_1_s1) 2733 2581 [2615, 2708, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s1 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 641689 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 32993).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 32993).shape 179662 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s1 [2615, 2708, 2733] (bankS3_1_ok 32993) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s1; decide +kernel) cov_a5_1_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a5_1_s2 : Request := ⟨bankS3_2 71514, 65, 5, 1, 641689, 1⟩
private theorem cov_a5_1_s2 : Cover (Triangular req_a5_1_s2) 2733 2581 [2615, 2706, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s2 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 641689 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 71514).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 71514).shape 179662 h 65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s2 [2615, 2706, 2733] (bankS3_2_ok 71514) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s2; decide +kernel) cov_a5_1_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a5_1_s3 : Request := ⟨bankS3_3 153647, 165, 5, 1, 641689, 1⟩
private theorem cov_a5_1_s3 : Cover (Triangular req_a5_1_s3) 2733 2581 [2615, 2706, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s3 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 641689 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 153647).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 153647).shape 179662 h 165 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s3 [2615, 2706, 2733] (bankS3_3_ok 153647) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s3; decide +kernel) cov_a5_1_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a5_1_s4 : Request := ⟨bankS3_4 274645, 300, 5, 1, 641689, 1⟩
private theorem cov_a5_1_s4 : Cover (Triangular req_a5_1_s4) 2733 2581 [2615, 2705, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s4 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 641689 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 274645).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 274645).shape 179662 h 300 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s4 [2615, 2705, 2733] (bankS3_4_ok 274645) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s4; decide +kernel) cov_a5_1_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a5_1_s5 : Request := ⟨bankS3_5 389261, 420, 5, 1, 641689, 1⟩
private theorem cov_a5_1_s5 : Cover (Triangular req_a5_1_s5) 2733 2581 [2615, 2705, 2733] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s5 {h : ℕ} (lo : 2581 ≤ h) (hi : h ≤ 2733) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 641689 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 389261).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 389261).shape 179662 h 420 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s5 [2615, 2705, 2733] (bankS3_5_ok 389261) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s5; decide +kernel) cov_a5_1_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a5_1 : List (P1_7.Bank × ℕ) := [(bankS3_0 14417, 0), (bankS3_1 32993, 20), (bankS3_2 71514, 65), (bankS3_3 153647, 165), (bankS3_4 274645, 300), (bankS3_5 389261, 420)]

end
end Koala6978.Band2581.RescueSrc

end
