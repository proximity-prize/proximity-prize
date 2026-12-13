import ProximityPrize.SubmissionLower.Band78A1_Banks
import ProximityPrize.SubmissionLower.Band78_RectHelper
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.Z6969Pack0589

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.Helper5

section Computable
open _root_.Lower6960 _root_.Research6969
open Lower6960.HelperSource
open Research6969.TransitionArithmetic (value value_eq)
open Research6966.FarSourceArithmetic (Request)
open P1_7 (Bank debit)
open Koala6978.Band78A1.Banks
open Koala6978.RectHelper (virtBank)

inductive HelperTest where
  | twoSlopes | jetBoundary

def HelperTest.slope : HelperTest → ℕ
  | .twoSlopes => 2
  | .jetBoundary => 1

def HelperTest.excess : HelperTest → ℕ
  | .twoSlopes => 0
  | .jetBoundary => 7

def HelperTest.seed : HelperTest → ℕ := fun _ => 1

def helperReserve (k : Fin 5) : ℕ :=
  match k with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 20
  | ⟨4, _⟩ => 80

def helperU (k : Fin 5) : ℕ :=
  match k with
  | ⟨0, _⟩ => 10638
  | ⟨1, _⟩ => 15056
  | ⟨2, _⟩ => 18012
  | ⟨3, _⟩ => 33146
  | ⟨4, _⟩ => 99330

abbrev bankR_450_627_137 (u : ℕ) : P1_7.Bank := ⟨⟨450, 627, 137, u⟩, 2782979686400, 4321979845⟩
theorem bankR_450_627_137_ok (u : ℕ) : P3_7_1.BankOK (bankR_450_627_137 u) := bank_ok_fast 450 627 137 u 2782979686400 4321979845 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def bankAt (k : Fin 5) (u : ℕ) : Bank :=
  match k with
  | ⟨0, _⟩ => bankR_330_459_100 u
  | ⟨1, _⟩ => bankR_450_627_137 u
  | ⟨2, _⟩ => bankR_494_687_148 u
  | ⟨3, _⟩ => bankR_913_1270_278 u
  | ⟨4, _⟩ => bankR_2748_3824_824 u

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ :=
  cutoffCount (helperBank k).shape 179633 h (helperReserve k) - 1

abbrev aux1Reserve : ℕ := 0
abbrev aux1U : ℕ := 10638
def auxBank1At (u : ℕ) : Bank := bankR_330_459_100 u
def auxBank1 : Bank := auxBank1At aux1U
def aux1Cutoff (h : ℕ) : ℕ := cutoffCount auxBank1.shape 179633 h aux1Reserve - 1

theorem bankAt_ok (k : Fin 5) (u : ℕ) : P3_7_1.BankOK (bankAt k u) := by
  fin_cases k
  · exact bankR_330_459_100_ok u
  · exact bankR_450_627_137_ok u
  · exact bankR_494_687_148_ok u
  · exact bankR_913_1270_278_ok u
  · exact bankR_2748_3824_824_ok u

theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) := bankAt_ok k (helperU k)
theorem auxBank1At_ok (u : ℕ) : P3_7_1.BankOK (auxBank1At u) := bankR_330_459_100_ok u
theorem helperU_even (k : Fin 5) : (helperBank k).shape.U % 2 = 0 := by fin_cases k <;> decide

private def helperVirtReq (k : Fin 5) (t : HelperTest) : Request :=
  ⟨virtBank (helperBank k), helperReserve k, t.slope, t.excess, t.seed⟩

private theorem req_val_eq (k : Fin 5) (t : HelperTest) (h : ℕ) (hi : h ≤ 2348) :
    value (helperVirtReq k t) h =
      surplus (virtBank (helperBank k)) 179633 h (helperReserve k) t.slope t.excess t.seed :=
  value_eq (helperVirtReq k t) h (by fin_cases k <;> cases t <;> decide)
    (by
      have hJ : (helperVirtReq k t).bank.shape.J ≤ 824 := by fin_cases k <;> cases t <;> decide
      omega)

private theorem v_0_two_0 : value (helperVirtReq 0 .twoSlopes) 2332 = 6951074389560 := _root_.ZVol.value_ofFast _ 179633 2332 6951074389560 (by decide +kernel)
private theorem v_0_two_1 : value (helperVirtReq 0 .twoSlopes) 2333 = 463407549729990 := _root_.ZVol.value_ofFast _ 179633 2333 463407549729990 (by decide +kernel)
private theorem v_0_jet_0 : value (helperVirtReq 0 .jetBoundary) 2332 = 19571400420201664 := _root_.ZVol.value_ofFast _ 179633 2332 19571400420201664 (by decide +kernel)
private theorem v_0_jet_1 : value (helperVirtReq 0 .jetBoundary) 2333 = 20036650409220716 := _root_.ZVol.value_ofFast _ 179633 2333 20036650409220716 (by decide +kernel)
private theorem v_1_two_0 : value (helperVirtReq 1 .twoSlopes) 2332 = 33285053363719 := _root_.ZVol.value_ofFast _ 179633 2332 33285053363719 (by decide +kernel)
private theorem v_1_two_1 : value (helperVirtReq 1 .twoSlopes) 2333 = 2288177067271193 := _root_.ZVol.value_ofFast _ 179633 2333 2288177067271193 (by decide +kernel)
private theorem v_1_jet_0 : value (helperVirtReq 1 .jetBoundary) 2332 = 99648606777985507 := _root_.ZVol.value_ofFast _ 179633 2332 99648606777985507 (by decide +kernel)
private theorem v_1_jet_1 : value (helperVirtReq 1 .jetBoundary) 2333 = 101954831445603425 := _root_.ZVol.value_ofFast _ 179633 2333 101954831445603425 (by decide +kernel)
private theorem v_2_two_0 : value (helperVirtReq 2 .twoSlopes) 2332 = 5464671912338 := _root_.ZVol.value_ofFast _ 179633 2332 5464671912338 (by decide +kernel)
private theorem v_2_two_1 : value (helperVirtReq 2 .twoSlopes) 2333 = 4185175595455120 := _root_.ZVol.value_ofFast _ 179633 2333 4185175595455120 (by decide +kernel)
private theorem v_2_jet_0 : value (helperVirtReq 2 .jetBoundary) 2332 = 157808631591178668 := _root_.ZVol.value_ofFast _ 179633 2332 157808631591178668 (by decide +kernel)
private theorem v_2_jet_1 : value (helperVirtReq 2 .jetBoundary) 2333 = 162058992752670522 := _root_.ZVol.value_ofFast _ 179633 2333 162058992752670522 (by decide +kernel)
private theorem v_3_two_0 : value (helperVirtReq 3 .twoSlopes) 2332 = 71497345797630 := _root_.ZVol.value_ofFast _ 179633 2332 71497345797630 (by decide +kernel)
private theorem v_3_two_1 : value (helperVirtReq 3 .twoSlopes) 2333 = 87026624633668776 := _root_.ZVol.value_ofFast _ 179633 2333 87026624633668776 (by decide +kernel)
private theorem v_3_jet_0 : value (helperVirtReq 3 .jetBoundary) 2332 = 4017415014912610416 := _root_.ZVol.value_ofFast _ 179633 2332 4017415014912610416 (by decide +kernel)
private theorem v_3_jet_1 : value (helperVirtReq 3 .jetBoundary) 2333 = 4106175413852557230 := _root_.ZVol.value_ofFast _ 179633 2333 4106175413852557230 (by decide +kernel)
private theorem v_4_two_0 : value (helperVirtReq 4 .twoSlopes) 2332 = 646341868319096 := _root_.ZVol.value_ofFast _ 179633 2332 646341868319096 (by decide +kernel)
private theorem v_4_two_1 : value (helperVirtReq 4 .twoSlopes) 2333 = 20426197335587098700 := _root_.ZVol.value_ofFast _ 179633 2333 20426197335587098700 (by decide +kernel)
private theorem v_4_jet_0 : value (helperVirtReq 4 .jetBoundary) 2332 = 781699443647939595680 := _root_.ZVol.value_ofFast _ 179633 2332 781699443647939595680 (by decide +kernel)
private theorem v_4_jet_1 : value (helperVirtReq 4 .jetBoundary) 2333 = 802486987267979935720 := _root_.ZVol.value_ofFast _ 179633 2333 802486987267979935720 (by decide +kernel)

private theorem pos_mono_of {r : Request} {a b : ℤ} (h1 : value r 2332 = a) (h2 : value r 2333 = b)
    (ha : 0 < a) (hab : a ≤ b) : 0 < value r 2332 ∧ value r 2332 ≤ value r 2333 := by
  rw [h1, h2]; exact ⟨ha, hab⟩

private theorem vals_ok (k : Fin 5) (t : HelperTest) :
    0 < value (helperVirtReq k t) 2332 ∧
    value (helperVirtReq k t) 2332 ≤ value (helperVirtReq k t) 2333 := by
  fin_cases k <;> cases t
  · exact pos_mono_of v_0_two_0 v_0_two_1 (by decide) (by decide)
  · exact pos_mono_of v_0_jet_0 v_0_jet_1 (by decide) (by decide)
  · exact pos_mono_of v_1_two_0 v_1_two_1 (by decide) (by decide)
  · exact pos_mono_of v_1_jet_0 v_1_jet_1 (by decide) (by decide)
  · exact pos_mono_of v_2_two_0 v_2_two_1 (by decide) (by decide)
  · exact pos_mono_of v_2_jet_0 v_2_jet_1 (by decide) (by decide)
  · exact pos_mono_of v_3_two_0 v_3_two_1 (by decide) (by decide)
  · exact pos_mono_of v_3_jet_0 v_3_jet_1 (by decide) (by decide)
  · exact pos_mono_of v_4_two_0 v_4_two_1 (by decide) (by decide)
  · exact pos_mono_of v_4_jet_0 v_4_jet_1 (by decide) (by decide)

theorem helper_virt_surplus (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2332 ≤ h) (hi : h ≤ 33949) :
    debit h (virtBank (helperBank k)) <
      gain (virtBank (helperBank k)).shape 179633 h (helperReserve k) t.slope t.excess t.seed := by
  have hv := vals_ok k t
  rw [req_val_eq k t 2332 (by decide), req_val_eq k t 2333 (by decide)] at hv
  exact surplus_positive _ _ 2332 _ _ _ _ _ lo (by
    have hJ : (virtBank (helperBank k)).shape.J ≤ 824 := by fin_cases k <;> decide
    omega) hv.1 hv.2

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2332 ≤ h) (hi : h ≤ 33949) :
    WidthGuard (helperBank k) 179633 h (helperReserve k) := by
  have w0 : WidthGuard (helperBank k) 179633 2332 (helperReserve k) := by
    fin_cases k <;> unfold WidthGuard <;> decide +kernel
  have rfit : 2 * helperReserve k ≤ (helperBank k).shape.B := by fin_cases k <;> decide
  exact width_at_height _ _ 2332 h _ lo (by omega) rfit w0

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2332 ≤ h) (hi : h ≤ 33949) :
    helperCutoff k h + 2 * h * helperReserve k < (helperBank k).shape.m * 179633 :=
  FreeSource.buffered_fit (helperBank k) 179633 h (helperReserve k) (helper_width k lo hi)

theorem aux1_width {h : ℕ} (lo : 2332 ≤ h) (hi : h ≤ 33949) :
    WidthGuard auxBank1 179633 h aux1Reserve := by
  have w0 : WidthGuard auxBank1 179633 2332 aux1Reserve := by unfold WidthGuard; decide +kernel
  exact width_at_height _ _ 2332 h _ lo (by omega) (by decide) w0

theorem aux1_cutoff_fit {h : ℕ} (lo : 2332 ≤ h) (hi : h ≤ 33949) :
    aux1Cutoff h + 2 * h * aux1Reserve < auxBank1.shape.m * 179633 :=
  FreeSource.buffered_fit auxBank1 179633 h aux1Reserve (aux1_width lo hi)

end Computable

noncomputable section
open Finset Polynomial
open K1_14 (Jet L)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree jetDegree jetDegree_le)
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.ShaveS2Core (squareBox)
open Koala6978.RectHelper
  (rect_helper_avoids_of_virt_surplus rect_helper_not_two_of_virt_surplus
   rect_helper_nonzero_of_virt_surplus)

abbrev helperSub {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5) :=
  KoalaRect.rectEvaluated Crt word (helperBank k).shape (helperCutoff k h) (squareBox (helperBank k).shape.U)

theorem helper_rect_avoids (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2332 ≤ h) (hi : h ≤ 33949) (t : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : t.slope ≤ G.natDegree) (seed : t.seed ≤ seedDegree G)
    (excess : G.natDegree + t.excess ≤ jetDegree G) :
    ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q :=
  rect_helper_avoids_of_virt_surplus (by omega) (by omega) (by cases t <;> decide) Crt word (helperBank k)
    (helperU_even k) (helper_bank_ok k) (by fin_cases k <;> decide) (helper_width k lo hi)
    (helper_virt_surplus k t lo hi) irr seeded slope seed excess

theorem helper_rect_nonzero (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2332 ≤ h) (hi : h ≤ 33949) :
    ∃ P ∈ helperSub Crt word k, P ≠ 0 :=
  rect_helper_nonzero_of_virt_surplus (by omega) (by omega) (by decide) Crt word (helperBank k)
    (helperU_even k) (helper_bank_ok k) (helper_width k lo hi)
    (helper_virt_surplus k .twoSlopes lo hi)

private theorem shape_lower_bound {G : Jet} (nz : G ≠ 0) : G.natDegree ≤ jetDegree G := by
  have coeff : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have cap := (jetDegree_le G _).1 le_rfl _ _ coeff
  omega

theorem helper_rect_common_caps (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2332 ≤ h) (hi : h ≤ 33949) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : 0 < G.natDegree)
    (common : ∀ Q ∈ helperSub Crt word k, G ∣ Q) :
    G.natDegree = 1 ∧ 1 ≤ jetDegree G ∧ jetDegree G ≤ 7 ∧ 1 ≤ seedDegree G := by
  have sb : 1 ≤ seedDegree G := by
    obtain ⟨j, i, hs⟩ := seeded
    have ge := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
    omega
  have jb := shape_lower_bound irr.ne_zero
  have not_test (t : HelperTest) (a : t.slope ≤ G.natDegree)
      (b : t.seed ≤ seedDegree G) (c : G.natDegree + t.excess ≤ jetDegree G) : False := by
    obtain ⟨Q, hQ, avoid⟩ := helper_rect_avoids k Crt word lo hi t irr seeded a b c
    exact avoid (common Q hQ)
  have linear : G.natDegree = 1 := by
    by_contra! bad
    exact not_test .twoSlopes (by change 2 ≤ G.natDegree; omega) sb
      (by simpa [HelperTest.excess] using jb)
  refine ⟨linear, by omega, ?_, sb⟩
  by_contra! bad
  exact not_test .jetBoundary (by change 1 ≤ G.natDegree; omega) sb
    (by change G.natDegree + 7 ≤ jetDegree G; omega)

theorem helper_rect_not_two (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2332 ≤ h) (hi : h ≤ 33949) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ helperSub Crt word k, G ∣ Q)
    (allH : ∀ Q ∈ helperSub Crt word k, H ∣ Q) : False :=
  rect_helper_not_two_of_virt_surplus (by omega) (by omega) Crt word (helperBank k)
    (helperU_even k) (helper_bank_ok k) (by fin_cases k <;> decide) (helper_width k lo hi)
    (helper_virt_surplus k .twoSlopes lo hi) g i cop gs hs gu hu allG allH

end
end Koala6978.Band78A1.Helper5
