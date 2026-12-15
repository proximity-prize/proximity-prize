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

abbrev bankG_362_505_110 (u : ℕ) : P1_7.Bank := ⟨⟨362, 505, 110, u⟩, 1450379313152, 1820245400⟩
theorem bankG_362_505_110_ok (u : ℕ) : P3_7_1.BankOK (bankG_362_505_110 u) := bank_ok_fast 362 505 110 u 1450379313152 1820245400 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_495_690_149 (u : ℕ) : P1_7.Bank := ⟨⟨495, 690, 149, u⟩, 3669006745600, 6273602949⟩
theorem bankG_495_690_149_ok (u : ℕ) : P3_7_1.BankOK (bankG_495_690_149 u) := bank_ok_fast 495 690 149 u 3669006745600 6273602949 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_542_756_162 (u : ℕ) : P1_7.Bank := ⟨⟨542, 756, 162, u⟩, 4786811830272, 8977404054⟩
theorem bankG_542_756_162_ok (u : ℕ) : P3_7_1.BankOK (bankG_542_756_162 u) := bank_ok_fast 542 756 162 u 4786811830272 8977404054 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_1002_1397_305 (u : ℕ) : P1_7.Bank := ⟨⟨1002, 1397, 305, u⟩, 30542841249792, 105665815637⟩
theorem bankG_1002_1397_305_ok (u : ℕ) : P3_7_1.BankOK (bankG_1002_1397_305 u) := bank_ok_fast 1002 1397 305 u 30542841249792 105665815637 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_3017_4206_900 (u : ℕ) : P1_7.Bank := ⟨⟨3017, 4206, 900, u⟩, 818440530296832, 8512866686948⟩
theorem bankG_3017_4206_900_ok (u : ℕ) : P3_7_1.BankOK (bankG_3017_4206_900 u) := bank_ok_fast 3017 4206 900 u 818440530296832 8512866686948 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def bankAt (k : Fin 5) (u : ℕ) : Bank :=
  match k with
  | ⟨0, _⟩ => bankG_362_505_110 u
  | ⟨1, _⟩ => bankG_495_690_149 u
  | ⟨2, _⟩ => bankG_542_756_162 u
  | ⟨3, _⟩ => bankG_1002_1397_305 u
  | ⟨4, _⟩ => bankG_3017_4206_900 u

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ :=
  cutoffCount (helperBank k).shape 179594 h (helperReserve k) - 1

abbrev aux1Reserve : ℕ := 0
abbrev aux1U : ℕ := 10638
def auxBank1At (u : ℕ) : Bank := bankG_362_505_110 u
def auxBank1 : Bank := auxBank1At aux1U
def aux1Cutoff (h : ℕ) : ℕ := cutoffCount auxBank1.shape 179594 h aux1Reserve - 1

theorem bankAt_ok (k : Fin 5) (u : ℕ) : P3_7_1.BankOK (bankAt k u) := by
  fin_cases k
  · exact bankG_362_505_110_ok u
  · exact bankG_495_690_149_ok u
  · exact bankG_542_756_162_ok u
  · exact bankG_1002_1397_305_ok u
  · exact bankG_3017_4206_900_ok u

theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) := bankAt_ok k (helperU k)
theorem auxBank1At_ok (u : ℕ) : P3_7_1.BankOK (auxBank1At u) := bankG_362_505_110_ok u
theorem helperU_even (k : Fin 5) : (helperBank k).shape.U % 2 = 0 := by fin_cases k <;> decide

private def helperVirtReq (k : Fin 5) (t : HelperTest) : Request :=
  ⟨virtBank (helperBank k), helperReserve k, t.slope, t.excess, t.seed⟩

/-- `Research6969.TransitionArithmetic.value` with the agreement as a parameter
(the original hard-wires `179604`). -/
noncomputable def valueA (A : ℕ) (q : Request) (h : ℕ) : ℤ :=
  (Research6966.FarSourceArithmetic.fastPhase q.bank.shape A h q.reserve q.slope q.excess q.seed 0 -
    Research6966.FarSourceArithmetic.fastPhase q.bank.shape A h q.reserve q.slope q.excess q.seed 1 : ℕ) -
    (P1_7.debit h q.bank : ℤ)

theorem valueA_eq (A : ℕ) (q : Request) (h : ℕ) (pos : 0 < q.slope) (narrow : q.bank.shape.J < 131071 - h) :
    valueA A q h = surplus q.bank A h q.reserve q.slope q.excess q.seed := by
  unfold valueA surplus
  rw [Lower6960.HelperSource.gain_eq_compressed _ _ _ _ _ _ _ pos,
    Research6966.FarSourceArithmetic.fastPhase_eq _ _ _ _ _ _ _ _ narrow,
    Research6966.FarSourceArithmetic.fastPhase_eq _ _ _ _ _ _ _ _ narrow]

private theorem req_val_eq (k : Fin 5) (t : HelperTest) (h : ℕ) (hi : h ≤ 2400) :
    valueA 179594 (helperVirtReq k t) h =
      surplus (virtBank (helperBank k)) 179594 h (helperReserve k) t.slope t.excess t.seed :=
  valueA_eq 179594 (helperVirtReq k t) h (by fin_cases k <;> cases t <;> decide)
    (by
      have hJ : (helperVirtReq k t).bank.shape.J ≤ 900 := by fin_cases k <;> cases t <;> decide
      omega)

private theorem v_0_two_0 : valueA 179594 (helperVirtReq 0 .twoSlopes) 2399 = 4943908252695891 := _root_.ZVol.value_ofFast _ 179594 2399 4943908252695891 (by decide +kernel)
private theorem v_0_two_1 : valueA 179594 (helperVirtReq 0 .twoSlopes) 2400 = 5544571118373561 := _root_.ZVol.value_ofFast _ 179594 2400 5544571118373561 (by decide +kernel)
private theorem v_0_jet_0 : valueA 179594 (helperVirtReq 0 .jetBoundary) 2399 = 30746530260393136 := _root_.ZVol.value_ofFast _ 179594 2399 30746530260393136 (by decide +kernel)
private theorem v_0_jet_1 : valueA 179594 (helperVirtReq 0 .jetBoundary) 2400 = 31361640248973720 := _root_.ZVol.value_ofFast _ 179594 2400 31361640248973720 (by decide +kernel)
private theorem v_1_two_0 : valueA 179594 (helperVirtReq 1 .twoSlopes) 2399 = 24380958266488602 := _root_.ZVol.value_ofFast _ 179594 2399 24380958266488602 (by decide +kernel)
private theorem v_1_two_1 : valueA 179594 (helperVirtReq 1 .twoSlopes) 2400 = 27347620415653533 := _root_.ZVol.value_ofFast _ 179594 2400 27347620415653533 (by decide +kernel)
private theorem v_1_jet_0 : valueA 179594 (helperVirtReq 1 .jetBoundary) 2399 = 141020983432109490 := _root_.ZVol.value_ofFast _ 179594 2399 141020983432109490 (by decide +kernel)
private theorem v_1_jet_1 : valueA 179594 (helperVirtReq 1 .jetBoundary) 2400 = 144047927254904850 := _root_.ZVol.value_ofFast _ 179594 2400 144047927254904850 (by decide +kernel)
private theorem v_2_two_0 : valueA 179594 (helperVirtReq 2 .twoSlopes) 2399 = 48666220769417823 := _root_.ZVol.value_ofFast _ 179594 2399 48666220769417823 (by decide +kernel)
private theorem v_2_two_1 : valueA 179594 (helperVirtReq 2 .twoSlopes) 2400 = 54175887491169834 := _root_.ZVol.value_ofFast _ 179594 2400 54175887491169834 (by decide +kernel)
private theorem v_2_jet_0 : valueA 179594 (helperVirtReq 2 .jetBoundary) 2399 = 242026822695856942 := _root_.ZVol.value_ofFast _ 179594 2399 242026822695856942 (by decide +kernel)
private theorem v_2_jet_1 : valueA 179594 (helperVirtReq 2 .jetBoundary) 2400 = 247648535629076655 := _root_.ZVol.value_ofFast _ 179594 2400 247648535629076655 (by decide +kernel)
private theorem v_3_two_0 : valueA 179594 (helperVirtReq 3 .twoSlopes) 2399 = 916979799211006416 := _root_.ZVol.value_ofFast _ 179594 2399 916979799211006416 (by decide +kernel)
private theorem v_3_two_1 : valueA 179594 (helperVirtReq 3 .twoSlopes) 2400 = 1032261113936738295 := _root_.ZVol.value_ofFast _ 179594 2400 1032261113936738295 (by decide +kernel)
private theorem v_3_jet_0 : valueA 179594 (helperVirtReq 3 .jetBoundary) 2399 = 6139888289987962782 := _root_.ZVol.value_ofFast _ 179594 2399 6139888289987962782 (by decide +kernel)
private theorem v_3_jet_1 : valueA 179594 (helperVirtReq 3 .jetBoundary) 2400 = 6257872924194567114 := _root_.ZVol.value_ofFast _ 179594 2400 6257872924194567114 (by decide +kernel)
private theorem v_4_two_0 : valueA 179594 (helperVirtReq 4 .twoSlopes) 2399 = 124864461103030133431 := _root_.ZVol.value_ofFast _ 179594 2399 124864461103030133431 (by decide +kernel)
private theorem v_4_two_1 : valueA 179594 (helperVirtReq 4 .twoSlopes) 2400 = 151939149998488435516 := _root_.ZVol.value_ofFast _ 179594 2400 151939149998488435516 (by decide +kernel)
private theorem v_4_jet_0 : valueA 179594 (helperVirtReq 4 .jetBoundary) 2399 = 1071169809737974586880 := _root_.ZVol.value_ofFast _ 179594 2399 1071169809737974586880 (by decide +kernel)
private theorem v_4_jet_1 : valueA 179594 (helperVirtReq 4 .jetBoundary) 2400 = 1098752240342617132914 := _root_.ZVol.value_ofFast _ 179594 2400 1098752240342617132914 (by decide +kernel)

private theorem pos_mono_of {r : Request} {a b : ℤ} (h1 : valueA 179594 r 2399 = a) (h2 : valueA 179594 r 2400 = b)
    (ha : 0 < a) (hab : a ≤ b) : 0 < valueA 179594 r 2399 ∧ valueA 179594 r 2399 ≤ valueA 179594 r 2400 := by
  rw [h1, h2]; exact ⟨ha, hab⟩

private theorem vals_ok (k : Fin 5) (t : HelperTest) :
    0 < valueA 179594 (helperVirtReq k t) 2399 ∧
    valueA 179594 (helperVirtReq k t) 2399 ≤ valueA 179594 (helperVirtReq k t) 2400 := by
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

theorem helper_virt_surplus (k : Fin 5) (t : HelperTest) {h : ℕ} (lo : 2399 ≤ h) (hi : h ≤ 34007) :
    debit h (virtBank (helperBank k)) <
      gain (virtBank (helperBank k)).shape 179594 h (helperReserve k) t.slope t.excess t.seed := by
  have hv := vals_ok k t
  rw [req_val_eq k t 2399 (by decide), req_val_eq k t 2400 (by decide)] at hv
  exact surplus_positive _ _ 2399 _ _ _ _ _ lo (by
    have hJ : (virtBank (helperBank k)).shape.J ≤ 900 := by fin_cases k <;> decide
    omega) hv.1 hv.2

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2399 ≤ h) (hi : h ≤ 34007) :
    WidthGuard (helperBank k) 179594 h (helperReserve k) := by
  have w0 : WidthGuard (helperBank k) 179594 2399 (helperReserve k) := by
    fin_cases k <;> unfold WidthGuard <;> decide +kernel
  have rfit : 2 * helperReserve k ≤ (helperBank k).shape.B := by fin_cases k <;> decide
  exact width_at_height _ _ 2399 h _ lo (by omega) rfit w0

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2399 ≤ h) (hi : h ≤ 34007) :
    helperCutoff k h + 2 * h * helperReserve k < (helperBank k).shape.m * 179594 :=
  FreeSource.buffered_fit (helperBank k) 179594 h (helperReserve k) (helper_width k lo hi)

theorem aux1_width {h : ℕ} (lo : 2399 ≤ h) (hi : h ≤ 34007) :
    WidthGuard auxBank1 179594 h aux1Reserve := by
  have w0 : WidthGuard auxBank1 179594 2399 aux1Reserve := by unfold WidthGuard; decide +kernel
  exact width_at_height _ _ 2399 h _ lo (by omega) (by decide) w0

theorem aux1_cutoff_fit {h : ℕ} (lo : 2399 ≤ h) (hi : h ≤ 34007) :
    aux1Cutoff h + 2 * h * aux1Reserve < auxBank1.shape.m * 179594 :=
  FreeSource.buffered_fit auxBank1 179594 h aux1Reserve (aux1_width lo hi)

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
    (lo : 2399 ≤ h) (hi : h ≤ 34007) (t : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : t.slope ≤ G.natDegree) (seed : t.seed ≤ seedDegree G)
    (excess : G.natDegree + t.excess ≤ jetDegree G) :
    ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q :=
  rect_helper_avoids_of_virt_surplus (by omega) (by omega) (by cases t <;> decide) Crt word (helperBank k)
    (helperU_even k) (helper_bank_ok k) (by fin_cases k <;> decide) (helper_width k lo hi)
    (helper_virt_surplus k t lo hi) irr seeded slope seed excess

theorem helper_rect_nonzero (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2399 ≤ h) (hi : h ≤ 34007) :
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
    (lo : 2399 ≤ h) (hi : h ≤ 34007) {G : Jet} (irr : Irreducible G)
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
    (lo : 2399 ≤ h) (hi : h ≤ 34007) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ helperSub Crt word k, G ∣ Q)
    (allH : ∀ Q ∈ helperSub Crt word k, H ∣ Q) : False :=
  rect_helper_not_two_of_virt_surplus (by omega) (by omega) Crt word (helperBank k)
    (helperU_even k) (helper_bank_ok k) (by fin_cases k <;> decide) (helper_width k lo hi)
    (helper_virt_surplus k .twoSlopes lo hi) g i cop gs hs gu hu allG allH

end
end Koala6978.Band78A1.Helper5
