import ProximityPrize.SubmissionLower.Oct86Aux
import ProximityPrize.SubmissionLower.Band78A1_Banks
import ProximityPrize.SubmissionLower.Band78_RectHelper
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.Z6969Pack0589

set_option Elab.async false
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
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
  | ⟨0, _⟩ => 10836
  | ⟨1, _⟩ => 15102
  | ⟨2, _⟩ => 17884
  | ⟨3, _⟩ => 33424
  | ⟨4, _⟩ => 114114

abbrev bankG_367_510_112 (u : ℕ) : P1_7.Bank := ⟨⟨367, 510, 112, u⟩, 1515949391872, 1905081595⟩
theorem bankG_367_510_112_ok (u : ℕ) : P3_7_1.BankOK (bankG_367_510_112 u) := bank_ok_fast 367 510 112 u 1515949391872 1905081595 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_514_714_157 (u : ℕ) : P1_7.Bank := ⟨⟨514, 714, 157, u⟩, 4152167759872, 7291693955⟩
theorem bankG_514_714_157_ok (u : ℕ) : P3_7_1.BankOK (bankG_514_714_157 u) := bank_ok_fast 514 714 157 u 4152167759872 7291693955 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_563_783_172 (u : ℕ) : P1_7.Bank := ⟨⟨563, 783, 172, u⟩, 5452902957056, 10526872854⟩
theorem bankG_563_783_172_ok (u : ℕ) : P3_7_1.BankOK (bankG_563_783_172 u) := bank_ok_fast 563 783 172 u 5452902957056 10526872854 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_1058_1470_323 (u : ℕ) : P1_7.Bank := ⟨⟨1058, 1470, 323, u⟩, 36027086929920, 130151852444⟩
theorem bankG_1058_1470_323_ok (u : ℕ) : P3_7_1.BankOK (bankG_1058_1470_323 u) := bank_ok_fast 1058 1470 323 u 36027086929920 130151852444 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_3160_4391_965 (u : ℕ) : P1_7.Bank := ⟨⟨3160, 4391, 965, u⟩, 957276669870080, 10324117659119⟩
theorem bankG_3160_4391_965_ok (u : ℕ) : P3_7_1.BankOK (bankG_3160_4391_965 u) := bank_ok_fast 3160 4391 965 u 957276669870080 10324117659119 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def bankAt (k : Fin 5) (u : ℕ) : Bank :=
  match k with
  | ⟨0, _⟩ => bankG_367_510_112 u
  | ⟨1, _⟩ => bankG_514_714_157 u
  | ⟨2, _⟩ => bankG_563_783_172 u
  | ⟨3, _⟩ => bankG_1058_1470_323 u
  | ⟨4, _⟩ => bankG_3160_4391_965 u

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ :=
  cutoffCount (helperBank k).shape 179565 h (helperReserve k) - 1

abbrev aux1Reserve : ℕ := 0
abbrev aux1U : ℕ := 10836
def auxBank1At (u : ℕ) : Bank := bankG_367_510_112 u
def auxBank1 : Bank := auxBank1At aux1U
def aux1Cutoff (h : ℕ) : ℕ := cutoffCount auxBank1.shape 179565 h aux1Reserve - 1

theorem bankAt_ok (k : Fin 5) (u : ℕ) : P3_7_1.BankOK (bankAt k u) := by
  fin_cases k
  · exact bankG_367_510_112_ok u
  · exact bankG_514_714_157_ok u
  · exact bankG_563_783_172_ok u
  · exact bankG_1058_1470_323_ok u
  · exact bankG_3160_4391_965_ok u

theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) := bankAt_ok k (helperU k)
theorem auxBank1At_ok (u : ℕ) : P3_7_1.BankOK (auxBank1At u) := bankG_367_510_112_ok u
theorem helperU_even (k : Fin 5) : (helperBank k).shape.U % 2 = 0 := by fin_cases k <;> decide

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2414 ≤ h) (hi : h ≤ 34085) :
    WidthGuard (helperBank k) 179565 h (helperReserve k) := by
  have w0 : WidthGuard (helperBank k) 179565 2414 (helperReserve k) := by
    fin_cases k <;> unfold WidthGuard <;> decide +kernel
  have rfit : 2 * helperReserve k ≤ (helperBank k).shape.B := by fin_cases k <;> decide
  exact width_at_height _ _ 2414 h _ lo (by omega) rfit w0

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2414 ≤ h) (hi : h ≤ 34085) :
    helperCutoff k h + 2 * h * helperReserve k < (helperBank k).shape.m * 179565 :=
  FreeSource.buffered_fit (helperBank k) 179565 h (helperReserve k) (helper_width k lo hi)

theorem aux1_width {h : ℕ} (lo : 2414 ≤ h) (hi : h ≤ 34085) :
    WidthGuard auxBank1 179565 h aux1Reserve := by
  have w0 : WidthGuard auxBank1 179565 2414 aux1Reserve := by unfold WidthGuard; decide +kernel
  exact width_at_height _ _ 2414 h _ lo (by omega) (by decide) w0

theorem aux1_cutoff_fit {h : ℕ} (lo : 2414 ≤ h) (hi : h ≤ 34085) :
    aux1Cutoff h + 2 * h * aux1Reserve < auxBank1.shape.m * 179565 :=
  FreeSource.buffered_fit auxBank1 179565 h aux1Reserve (aux1_width lo hi)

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
  KoalaRect.rectEvaluated Crt word (helperBank k).shape (helperCutoff k h) (Oct86.auxBox (helperBank k).shape.U)

open K1_14_2_2_2_1 (jetDegree_mul seedDegree_mul)
open Research6969.PhysicalWindow (Request Cover)
def mainReq (k:Fin 5) (t:HelperTest) : Request :=
  ⟨helperBank k,helperReserve k,t.slope+t.excess,t.slope,128511*(t.slope+t.excess),1⟩
private theorem mainOK (k:Fin 5) (t:HelperTest) {h : ℕ} (lo:2414≤h) (hi:h≤2559) :
    ∃ x y, x≤y ∧ y≤(helperBank k).shape.U ∧ y≤Oct86.side (helperBank k).shape.U ∧
    Oct86.Margin (mainReq k t) x y h := by
  fin_cases k <;> cases t
  · refine ⟨7662,7662,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 0 .twoSlopes) (ends:=[2416, 2430, 2491, 2559]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨7662,7662,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 0 .jetBoundary) (ends:=[2559]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨10678,10678,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 1 .twoSlopes) (ends:=[2414, 2418, 2434, 2498, 2559]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨10678,10678,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 1 .jetBoundary) (ends:=[2559]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨12645,12645,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 2 .twoSlopes) (ends:=[2414, 2418, 2434, 2496, 2559]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨12645,12645,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 2 .jetBoundary) (ends:=[2559]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨23634,23634,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 3 .twoSlopes) (ends:=[2414, 2418, 2432, 2483, 2559]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨23634,23634,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 3 .jetBoundary) (ends:=[2549, 2559]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨59067,59067,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 4 .twoSlopes) (ends:=[2414, 2417, 2428, 2465, 2559]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨59067,59067,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 4 .jetBoundary) (ends:=[2539, 2559]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
theorem helper_rect_avoids (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2414 ≤ h) (hi : h ≤ 2559) (t : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : t.slope ≤ G.natDegree) (seed : t.seed ≤ seedDegree G)
    (excess : G.natDegree + t.excess ≤ jetDegree G) :
    ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q :=
  by
  obtain ⟨x,y,xy,yu,hc,hm⟩ := mainOK k t lo hi
  have hd : 0 < t.slope := by cases t <;> decide
  obtain ⟨M⟩ := HelperPhysicalModel.exists_model Crt irr (hd.trans_le slope)
  have gj : t.slope + t.excess ≤ jetDegree G := (Nat.add_le_add_right slope _).trans excess
  have gw : 128511*(t.slope+t.excess) ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw := by
    have h1 := HelperWeightCap.weight_lower M irr.ne_zero (131071-h) (by omega)
    have h2 := Nat.mul_le_mul (show 128511 ≤ 131071-h-1 by omega) gj
    have h3 : (131071-h-1) * jetDegree G + jetDegree G = (131071-h) * jetDegree G := by
      rw [← Nat.succ_mul, show (131071-h-1).succ = 131071-h by omega]
    omega
  exact Oct86.avoid_aux (mainReq k t) xy yu hc (helper_bank_ok k) (by cases t <;> fin_cases k <;> decide)
    lo hi (helper_width k lo (by omega)) hm Crt word M irr (hd.trans_le slope) seeded gj slope gw seed

theorem helper_rect_nonzero (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2414 ≤ h) (hi : h ≤ 2559) :
    ∃ P ∈ helperSub Crt word k, P ≠ 0 :=
  by
  obtain ⟨x,y,xy,yu,hc,hm⟩ := mainOK k .twoSlopes lo hi
  exact Oct86.exists_aux (mainReq k .twoSlopes) x y xy yu hc (by omega) (by omega)
    Crt word (helper_bank_ok k) (helper_width k lo (by omega)) hm

private theorem shape_lower_bound {G : Jet} (nz : G ≠ 0) : G.natDegree ≤ jetDegree G := by
  have coeff : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have cap := (jetDegree_le G _).1 le_rfl _ _ coeff
  omega

theorem helper_rect_common_caps (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2414 ≤ h) (hi : h ≤ 2559) {G : Jet} (irr : Irreducible G)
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
    (lo : 2414 ≤ h) (hi : h ≤ 2559) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ helperSub Crt word k, G ∣ Q)
    (allH : ∀ Q ∈ helperSub Crt word k, H ∣ Q) : False :=
  by
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hU : (helperBank k).shape.U < K1.p := by fin_cases k <;> decide
  obtain ⟨x,y,xy,yu,hc,hm⟩ := mainOK k .twoSlopes lo hi
  have hw := helper_width k lo (hi.trans (by decide))
  have nz : 0 < (mainReq k .twoSlopes).top h := (Nat.zero_le _).trans_lt hw
  have hr := helper_bank_ok k
  obtain ⟨MG⟩ := HelperPhysicalModel.exists_model Crt g gs
  obtain ⟨MH⟩ := HelperPhysicalModel.exists_model Crt i hs
  have hjdG : G.natDegree ≤ jetDegree G := by
    have coef : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr g.ne_zero)
    have bound := (K1_14_2_2_2_1.jetDegree_le G _).1 le_rfl _ _ coef
    omega
  have hjdH : H.natDegree ≤ jetDegree H := by
    have coef : (H.coeff H.natDegree).coeff H.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr i.ne_zero)
    have bound := (K1_14_2_2_2_1.jetDegree_le H _).1 le_rfl _ _ coef
    omega
  have hsdG : 1 ≤ seedDegree G := by
    obtain ⟨j, i, hs'⟩ := gu
    have b := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
    omega
  have hw1 : 1 ≤ 131071 - h := by omega
  have hwt1 (F : Jet) (hFnz : F ≠ 0) (hFsl : 0 < F.natDegree) (hFjd : F.natDegree ≤ jetDegree F)
      (MF : HelperPhysicalModel.Model Crt F) :
      131071 - h - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) MF.raw := by
    have h1 := HelperWeightCap.weight_lower MF hFnz (131071 - h) (by omega)
    have h2 : (131071 - h - 1) * 1 ≤ (131071 - h - 1) * F.natDegree := Nat.mul_le_mul_left _ hFsl
    have h3 : (131071 - h - 1) * F.natDegree + F.natDegree = (131071 - h) * F.natDegree := by
      zify [hw1]; ring
    have h4 : (131071 - h) * F.natDegree ≤ (131071 - h) * jetDegree F := Nat.mul_le_mul_left _ hFjd
    omega
  have hwtGH : 2 * (131071 - h - 1) ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (MG.mul MH).raw := by
    change _ ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (MG.raw * MH.raw)
    rw [RawPhysicalDegree.weight_product _ _ MG.primitive.ne_zero MH.primitive.ne_zero]
    have hG := hwt1 G g.ne_zero gs hjdG MG
    have hH := hwt1 H i.ne_zero hs hjdH MH
    omega
  have hdegGH : 2 + 0 ≤ jetDegree (G * H) := by
    rw [jetDegree_mul g.ne_zero i.ne_zero]; omega
  have hslGH : 2 ≤ (G * H).natDegree := by
    rw [natDegree_mul g.ne_zero i.ne_zero]; omega
  have hsdGH : 1 ≤ seedDegree (G * H) := by
    rw [seedDegree_mul g.ne_zero i.ne_zero]; omega
  apply Oct86.contradiction (mainReq k .twoSlopes) x y xy yu hp hl Crt word (MG.mul MH)
    (mul_ne_zero g.ne_zero i.ne_zero) hsdGH hdegGH hslGH
    ((Nat.mul_le_mul_left 2 (show 128511 ≤ 131071-h-1 by omega)).trans hwtGH |>.trans' (by decide : 128511 * 2 ≤ 2 * 128511))
    hr.moment.2 nz hw.le hr.nodes.le hr.moment.1 hm
  intro ax W hW P inside
  apply HelperPrefix.product_power cop
  · exact RectangularHelperShift.common_power hp hW Crt word (helperBank k).shape (Oct86.byAxis ax x y)
      g gs gu hU (fun _ mem => allG _ (Oct86.sub_axis Crt word ax xy hc mem)) P inside
  · exact RectangularHelperShift.common_power hp hW Crt word (helperBank k).shape (Oct86.byAxis ax x y)
      i hs hu hU (fun _ mem => allH _ (Oct86.sub_axis Crt word ax xy hc mem)) P inside
end
end Koala6978.Band78A1.Helper5
