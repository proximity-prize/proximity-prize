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
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 20
  | ⟨4, _⟩ => 80

def helperU (k : Fin 5) : ℕ :=
  match k with
  | ⟨0, _⟩ => 8946
  | ⟨1, _⟩ => 10840
  | ⟨2, _⟩ => 14810
  | ⟨3, _⟩ => 27212
  | ⟨4, _⟩ => 81542

def bankAt (k : Fin 5) (u : ℕ) : Bank :=
  match k with
  | ⟨0, _⟩ => bankR_330_459_100 u
  | ⟨1, _⟩ => bankR_385_536_117 u
  | ⟨2, _⟩ => bankR_494_687_148 u
  | ⟨3, _⟩ => bankR_913_1270_278 u
  | ⟨4, _⟩ => bankR_2748_3824_824 u

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ :=
  cutoffCount (helperBank k).shape 179623 h (helperReserve k) - 1

abbrev aux1Reserve : ℕ := 0
abbrev aux1U : ℕ := 8946
def auxBank1At (u : ℕ) : Bank := bankR_330_459_100 u
def auxBank1 : Bank := auxBank1At aux1U
def aux1Cutoff (h : ℕ) : ℕ := cutoffCount auxBank1.shape 179623 h aux1Reserve - 1

theorem bankAt_ok (k : Fin 5) (u : ℕ) : P3_7_1.BankOK (bankAt k u) := by
  fin_cases k
  · exact bankR_330_459_100_ok u
  · exact bankR_385_536_117_ok u
  · exact bankR_494_687_148_ok u
  · exact bankR_913_1270_278_ok u
  · exact bankR_2748_3824_824_ok u

theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) := bankAt_ok k (helperU k)
theorem auxBank1At_ok (u : ℕ) : P3_7_1.BankOK (auxBank1At u) := bankR_330_459_100_ok u
theorem helperU_even (k : Fin 5) : (helperBank k).shape.U % 2 = 0 := by fin_cases k <;> decide

private def helperVirtReq (k : Fin 5) (t : HelperTest) : Request :=
  ⟨virtBank (helperBank k), helperReserve k, t.slope, t.excess, t.seed⟩

private theorem req_val_eq (k : Fin 5) (t : HelperTest) (h : ℕ) (hi : h ≤ 2386) :
    value (helperVirtReq k t) h =
      surplus (virtBank (helperBank k)) 179623 h (helperReserve k) t.slope t.excess t.seed :=
  value_eq (helperVirtReq k t) h (by fin_cases k <;> cases t <;> decide)
    (by
      have hJ : (helperVirtReq k t).bank.shape.J ≤ 824 := by fin_cases k <;> cases t <;> decide
      omega)

private theorem v_0_two_0 : value (helperVirtReq 0 .twoSlopes) 2381 = 2034323379088706 := _root_.ZVol.value_ofFast _ 179623 2381 2034323379088706 (by decide +kernel)
private theorem v_0_two_1 : value (helperVirtReq 0 .twoSlopes) 2382 = 2353749341635212 := _root_.ZVol.value_ofFast _ 179623 2382 2353749341635212 (by decide +kernel)
private theorem v_0_jet_0 : value (helperVirtReq 0 .jetBoundary) 2381 = 16162225524404776 := _root_.ZVol.value_ofFast _ 179623 2381 16162225524404776 (by decide +kernel)
private theorem v_0_jet_1 : value (helperVirtReq 0 .jetBoundary) 2382 = 16487776848137652 := _root_.ZVol.value_ofFast _ 179623 2382 16487776848137652 (by decide +kernel)
private theorem v_1_two_0 : value (helperVirtReq 1 .twoSlopes) 2381 = 4102582580668182 := _root_.ZVol.value_ofFast _ 179623 2381 4102582580668182 (by decide +kernel)
private theorem v_1_two_1 : value (helperVirtReq 1 .twoSlopes) 2382 = 4836732242725458 := _root_.ZVol.value_ofFast _ 179623 2382 4836732242725458 (by decide +kernel)
private theorem v_1_jet_0 : value (helperVirtReq 1 .jetBoundary) 2381 = 37306754089343733 := _root_.ZVol.value_ofFast _ 179623 2381 37306754089343733 (by decide +kernel)
private theorem v_1_jet_1 : value (helperVirtReq 1 .jetBoundary) 2382 = 38056089100747839 := _root_.ZVol.value_ofFast _ 179623 2382 38056089100747839 (by decide +kernel)
private theorem v_2_two_0 : value (helperVirtReq 2 .twoSlopes) 2381 = 12751751586648995 := _root_.ZVol.value_ofFast _ 179623 2381 12751751586648995 (by decide +kernel)
private theorem v_2_two_1 : value (helperVirtReq 2 .twoSlopes) 2382 = 15546280251078676 := _root_.ZVol.value_ofFast _ 179623 2382 15546280251078676 (by decide +kernel)
private theorem v_2_jet_0 : value (helperVirtReq 2 .jetBoundary) 2381 = 121689657935360592 := _root_.ZVol.value_ofFast _ 179623 2381 121689657935360592 (by decide +kernel)
private theorem v_2_jet_1 : value (helperVirtReq 2 .jetBoundary) 2382 = 124531318041025560 := _root_.ZVol.value_ofFast _ 179623 2382 124531318041025560 (by decide +kernel)
private theorem v_3_two_0 : value (helperVirtReq 3 .twoSlopes) 2381 = 148312689469029143 := _root_.ZVol.value_ofFast _ 179623 2381 148312689469029143 (by decide +kernel)
private theorem v_3_two_1 : value (helperVirtReq 3 .twoSlopes) 2382 = 206239287882391854 := _root_.ZVol.value_ofFast _ 179623 2382 206239287882391854 (by decide +kernel)
private theorem v_3_jet_0 : value (helperVirtReq 3 .jetBoundary) 2381 = 2913002054770601840 := _root_.ZVol.value_ofFast _ 179623 2381 2913002054770601840 (by decide +kernel)
private theorem v_3_jet_1 : value (helperVirtReq 3 .jetBoundary) 2382 = 2972131806431472540 := _root_.ZVol.value_ofFast _ 179623 2382 2972131806431472540 (by decide +kernel)
private theorem v_4_two_0 : value (helperVirtReq 4 .twoSlopes) 2381 = 15903733823685236765 := _root_.ZVol.value_ofFast _ 179623 2381 15903733823685236765 (by decide +kernel)
private theorem v_4_two_1 : value (helperVirtReq 4 .twoSlopes) 2382 = 29504156224394167608 := _root_.ZVol.value_ofFast _ 179623 2382 29504156224394167608 (by decide +kernel)
private theorem v_4_jet_0 : value (helperVirtReq 4 .jetBoundary) 2381 = 554107998629149682528 := _root_.ZVol.value_ofFast _ 179623 2381 554107998629149682528 (by decide +kernel)
private theorem v_4_jet_1 : value (helperVirtReq 4 .jetBoundary) 2382 = 567948297401348003616 := _root_.ZVol.value_ofFast _ 179623 2382 567948297401348003616 (by decide +kernel)

private theorem pos_mono_of {r : Request} {a b : ℤ} (h1 : value r 2381 = a) (h2 : value r 2382 = b)
    (ha : 0 < a) (hab : a ≤ b) : 0 < value r 2381 ∧ value r 2381 ≤ value r 2382 := by
  rw [h1, h2]; exact ⟨ha, hab⟩

private theorem vals_ok (k : Fin 5) (t : HelperTest) :
    0 < value (helperVirtReq k t) 2381 ∧
    value (helperVirtReq k t) 2381 ≤ value (helperVirtReq k t) 2382 := by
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

theorem helper_virt_surplus (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2381 ≤ h) (hi : h ≤ 33969) :
    debit h (virtBank (helperBank k)) <
      gain (virtBank (helperBank k)).shape 179623 h (helperReserve k) t.slope t.excess t.seed := by
  have hv := vals_ok k t
  rw [req_val_eq k t 2381 (by decide), req_val_eq k t 2382 (by decide)] at hv
  exact surplus_positive _ _ 2381 _ _ _ _ _ lo (by
    have hJ : (virtBank (helperBank k)).shape.J ≤ 824 := by fin_cases k <;> decide
    omega) hv.1 hv.2

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2381 ≤ h) (hi : h ≤ 33969) :
    WidthGuard (helperBank k) 179623 h (helperReserve k) := by
  have w0 : WidthGuard (helperBank k) 179623 2381 (helperReserve k) := by
    fin_cases k <;> unfold WidthGuard <;> decide +kernel
  have rfit : 2 * helperReserve k ≤ (helperBank k).shape.B := by fin_cases k <;> decide
  exact width_at_height _ _ 2381 h _ lo (by omega) rfit w0

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2381 ≤ h) (hi : h ≤ 33969) :
    helperCutoff k h + 2 * h * helperReserve k < (helperBank k).shape.m * 179623 :=
  FreeSource.buffered_fit (helperBank k) 179623 h (helperReserve k) (helper_width k lo hi)

theorem aux1_width {h : ℕ} (lo : 2381 ≤ h) (hi : h ≤ 33969) :
    WidthGuard auxBank1 179623 h aux1Reserve := by
  have w0 : WidthGuard auxBank1 179623 2381 aux1Reserve := by unfold WidthGuard; decide +kernel
  exact width_at_height _ _ 2381 h _ lo (by omega) (by decide) w0

theorem aux1_cutoff_fit {h : ℕ} (lo : 2381 ≤ h) (hi : h ≤ 33969) :
    aux1Cutoff h + 2 * h * aux1Reserve < auxBank1.shape.m * 179623 :=
  FreeSource.buffered_fit auxBank1 179623 h aux1Reserve (aux1_width lo hi)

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
    (lo : 2381 ≤ h) (hi : h ≤ 33969) (t : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : t.slope ≤ G.natDegree) (seed : t.seed ≤ seedDegree G)
    (excess : G.natDegree + t.excess ≤ jetDegree G) :
    ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q :=
  rect_helper_avoids_of_virt_surplus (by omega) (by omega) (by cases t <;> decide) Crt word (helperBank k)
    (helperU_even k) (helper_bank_ok k) (by fin_cases k <;> decide) (helper_width k lo hi)
    (helper_virt_surplus k t lo hi) irr seeded slope seed excess

theorem helper_rect_nonzero (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2381 ≤ h) (hi : h ≤ 33969) :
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
    (lo : 2381 ≤ h) (hi : h ≤ 33969) {G : Jet} (irr : Irreducible G)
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
    (lo : 2381 ≤ h) (hi : h ≤ 33969) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ helperSub Crt word k, G ∣ Q)
    (allH : ∀ Q ∈ helperSub Crt word k, H ∣ Q) : False :=
  rect_helper_not_two_of_virt_surplus (by omega) (by omega) Crt word (helperBank k)
    (helperU_even k) (helper_bank_ok k) (by fin_cases k <;> decide) (helper_width k lo hi)
    (helper_virt_surplus k .twoSlopes lo hi) g i cop gs hs gu hu allG allH

end
end Koala6978.Band78A1.Helper5
