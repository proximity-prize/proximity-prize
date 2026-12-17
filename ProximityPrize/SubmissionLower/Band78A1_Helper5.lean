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
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 20
  | ⟨4, _⟩ => 80

def helperU (k : Fin 5) : ℕ :=
  match k with
  | ⟨0, _⟩ => 18990
  | ⟨1, _⟩ => 20742
  | ⟨2, _⟩ => 26508
  | ⟨3, _⟩ => 56038
  | ⟨4, _⟩ => 191648

abbrev bankG_484_673_148 (u : ℕ) : P1_7.Bank := ⟨⟨484, 673, 148, u⟩, 3471604449280, 5760224698⟩
theorem bankG_484_673_148_ok (u : ℕ) : P3_7_1.BankOK (bankG_484_673_148 u) := bank_ok_fast 484 673 148 u 3471604449280 5760224698 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_537_746_164 (u : ℕ) : P1_7.Bank := ⟨⟨537, 746, 164, u⟩, 4732465971200, 8683581805⟩
theorem bankG_537_746_164_ok (u : ℕ) : P3_7_1.BankOK (bankG_537_746_164 u) := bank_ok_fast 537 746 164 u 4732465971200 8683581805 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_680_946_208 (u : ℕ) : P1_7.Bank := ⟨⟨680, 946, 208, u⟩, 9603038314496, 22404444876⟩
theorem bankG_680_946_208_ok (u : ℕ) : P3_7_1.BankOK (bankG_680_946_208 u) := bank_ok_fast 680 946 208 u 9603038314496 22404444876 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_1479_2057_452 (u : ℕ) : P1_7.Bank := ⟨⟨1479, 2057, 452, u⟩, 98371462234112, 498228307654⟩
theorem bankG_1479_2057_452_ok (u : ℕ) : P3_7_1.BankOK (bankG_1479_2057_452 u) := bank_ok_fast 1479 2057 452 u 98371462234112 498228307654 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_4776_6643_1460 (u : ℕ) : P1_7.Bank := ⟨⟨4776, 6643, 1460, u⟩, 3305903191752704, 54049901458565⟩
theorem bankG_4776_6643_1460_ok (u : ℕ) : P3_7_1.BankOK (bankG_4776_6643_1460 u) := bank_ok_fast 4776 6643 1460 u 3305903191752704 54049901458565 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def bankAt (k : Fin 5) (u : ℕ) : Bank :=
  match k with
  | ⟨0, _⟩ => bankG_484_673_148 u
  | ⟨1, _⟩ => bankG_537_746_164 u
  | ⟨2, _⟩ => bankG_680_946_208 u
  | ⟨3, _⟩ => bankG_1479_2057_452 u
  | ⟨4, _⟩ => bankG_4776_6643_1460 u

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ :=
  cutoffCount (helperBank k).shape 179516 h (helperReserve k) - 1

abbrev aux1Reserve : ℕ := 0
abbrev aux1U : ℕ := 18990
def auxBank1At (u : ℕ) : Bank := bankG_484_673_148 u
def auxBank1 : Bank := auxBank1At aux1U
def aux1Cutoff (h : ℕ) : ℕ := cutoffCount auxBank1.shape 179516 h aux1Reserve - 1

theorem bankAt_ok (k : Fin 5) (u : ℕ) : P3_7_1.BankOK (bankAt k u) := by
  fin_cases k
  · exact bankG_484_673_148_ok u
  · exact bankG_537_746_164_ok u
  · exact bankG_680_946_208_ok u
  · exact bankG_1479_2057_452_ok u
  · exact bankG_4776_6643_1460_ok u

theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) := bankAt_ok k (helperU k)
theorem auxBank1At_ok (u : ℕ) : P3_7_1.BankOK (auxBank1At u) := bankG_484_673_148_ok u
theorem helperU_even (k : Fin 5) : (helperBank k).shape.U % 2 = 0 := by fin_cases k <;> decide

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 34105) :
    WidthGuard (helperBank k) 179516 h (helperReserve k) := by
  have w0 : WidthGuard (helperBank k) 179516 2415 (helperReserve k) := by
    fin_cases k <;> unfold WidthGuard <;> decide +kernel
  have rfit : 2 * helperReserve k ≤ (helperBank k).shape.B := by fin_cases k <;> decide
  exact width_at_height _ _ 2415 h _ lo (by omega) rfit w0

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 34105) :
    helperCutoff k h + 2 * h * helperReserve k < (helperBank k).shape.m * 179516 :=
  FreeSource.buffered_fit (helperBank k) 179516 h (helperReserve k) (helper_width k lo hi)

theorem aux1_width {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 34105) :
    WidthGuard auxBank1 179516 h aux1Reserve := by
  have w0 : WidthGuard auxBank1 179516 2415 aux1Reserve := by unfold WidthGuard; decide +kernel
  exact width_at_height _ _ 2415 h _ lo (by omega) (by decide) w0

theorem aux1_cutoff_fit {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 34105) :
    aux1Cutoff h + 2 * h * aux1Reserve < auxBank1.shape.m * 179516 :=
  FreeSource.buffered_fit auxBank1 179516 h aux1Reserve (aux1_width lo hi)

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
  ⟨helperBank k,helperReserve k,t.slope+t.excess,t.slope,128411*(t.slope+t.excess),1⟩
private theorem mainOK (k:Fin 5) (t:HelperTest) {h : ℕ} (lo:2415≤h) (hi:h≤2659) :
    ∃ x y, x≤y ∧ y≤(helperBank k).shape.U ∧ y≤Oct86.side (helperBank k).shape.U ∧
    Oct86.Margin (mainReq k t) x y h := by
  fin_cases k <;> cases t
  · refine ⟨13427,13427,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 0 .twoSlopes) (ends:=[2429, 2498, 2659]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨13427,13427,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 0 .jetBoundary) (ends:=[2611, 2659]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨14666,14666,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 1 .twoSlopes) (ends:=[2429, 2496, 2659]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨14666,14666,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 1 .jetBoundary) (ends:=[2604, 2659]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨18743,18743,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 2 .twoSlopes) (ends:=[2428, 2487, 2659]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨18743,18743,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 2 .jetBoundary) (ends:=[2593, 2659]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨39624,39624,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 3 .twoSlopes) (ends:=[2427, 2477, 2659]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨39624,39624,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 3 .jetBoundary) (ends:=[2573, 2659]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨95824,95824,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 4 .twoSlopes) (ends:=[2430, 2489, 2659]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨95824,95824,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 4 .jetBoundary) (ends:=[2568, 2659]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
theorem helper_rect_avoids (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2415 ≤ h) (hi : h ≤ 2659) (t : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : t.slope ≤ G.natDegree) (seed : t.seed ≤ seedDegree G)
    (excess : G.natDegree + t.excess ≤ jetDegree G) :
    ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q :=
  by
  obtain ⟨x,y,xy,yu,hc,hm⟩ := mainOK k t lo hi
  have hd : 0 < t.slope := by cases t <;> decide
  obtain ⟨M⟩ := HelperPhysicalModel.exists_model Crt irr (hd.trans_le slope)
  have gj : t.slope + t.excess ≤ jetDegree G := (Nat.add_le_add_right slope _).trans excess
  have gw : 128411*(t.slope+t.excess) ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw := by
    have h1 := HelperWeightCap.weight_lower M irr.ne_zero (131071-h) (by omega)
    have h2 := Nat.mul_le_mul (show 128411 ≤ 131071-h-1 by omega) gj
    have h3 : (131071-h-1) * jetDegree G + jetDegree G = (131071-h) * jetDegree G := by
      rw [← Nat.succ_mul, show (131071-h-1).succ = 131071-h by omega]
    omega
  exact Oct86.avoid_aux (mainReq k t) xy yu hc (helper_bank_ok k) (by cases t <;> fin_cases k <;> decide)
    lo hi (helper_width k lo (by omega)) hm Crt word M irr (hd.trans_le slope) seeded gj slope gw seed

theorem helper_rect_nonzero (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2415 ≤ h) (hi : h ≤ 2659) :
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
    (lo : 2415 ≤ h) (hi : h ≤ 2659) {G : Jet} (irr : Irreducible G)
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
    (lo : 2415 ≤ h) (hi : h ≤ 2659) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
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
    ((Nat.mul_le_mul_left 2 (show 128411 ≤ 131071-h-1 by omega)).trans hwtGH |>.trans' (by decide : 128411 * 2 ≤ 2 * 128411))
    hr.moment.2 nz hw.le hr.nodes.le hr.moment.1 hm
  intro ax W hW P inside
  apply HelperPrefix.product_power cop
  · exact RectangularHelperShift.common_power hp hW Crt word (helperBank k).shape (Oct86.byAxis ax x y)
      g gs gu hU (fun _ mem => allG _ (Oct86.sub_axis Crt word ax xy hc mem)) P inside
  · exact RectangularHelperShift.common_power hp hW Crt word (helperBank k).shape (Oct86.byAxis ax x y)
      i hs hu hU (fun _ mem => allH _ (Oct86.sub_axis Crt word ax xy hc mem)) P inside
end
end Koala6978.Band78A1.Helper5
