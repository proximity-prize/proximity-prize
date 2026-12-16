import ProximityPrize.SubmissionLower.TopWeight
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
  | ⟨0, _⟩ => 14310
  | ⟨1, _⟩ => 15796
  | ⟨2, _⟩ => 21120
  | ⟨3, _⟩ => 43916
  | ⟨4, _⟩ => 160000

abbrev bankG_501_696_153 (u : ℕ) : P1_7.Bank := ⟨⟨501, 696, 153, u⟩, 3845380374528, 6584325494⟩
theorem bankG_501_696_153_ok (u : ℕ) : P3_7_1.BankOK (bankG_501_696_153 u) := bank_ok_fast 501 696 153 u 3845380374528 6584325494 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_547_760_167 (u : ℕ) : P1_7.Bank := ⟨⟨547, 760, 167, u⟩, 4999780237312, 9348718619⟩
theorem bankG_547_760_167_ok (u : ℕ) : P3_7_1.BankOK (bankG_547_760_167 u) := bank_ok_fast 547 760 167 u 4999780237312 9348718619 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_621_864_190 (u : ℕ) : P1_7.Bank := ⟨⟨621, 864, 190, u⟩, 7320211554304, 15604158292⟩
theorem bankG_621_864_190_ok (u : ℕ) : P3_7_1.BankOK (bankG_621_864_190 u) := bank_ok_fast 621 864 190 u 7320211554304 15604158292 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_1420_1975_434 (u : ℕ) : P1_7.Bank := ⟨⟨1420, 1975, 434, u⟩, 87078478807040, 423494014163⟩
theorem bankG_1420_1975_434_ok (u : ℕ) : P3_7_1.BankOK (bankG_1420_1975_434 u) := bank_ok_fast 1420 1975 434 u 87078478807040 423494014163 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_4106_5710_1255 (u : ℕ) : P1_7.Bank := ⟨⟨4106, 5710, 1255, u⟩, 2100756248264704, 29511176588747⟩
theorem bankG_4106_5710_1255_ok (u : ℕ) : P3_7_1.BankOK (bankG_4106_5710_1255 u) := bank_ok_fast 4106 5710 1255 u 2100756248264704 29511176588747 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def bankAt (k : Fin 5) (u : ℕ) : Bank :=
  match k with
  | ⟨0, _⟩ => bankG_501_696_153 u
  | ⟨1, _⟩ => bankG_547_760_167 u
  | ⟨2, _⟩ => bankG_621_864_190 u
  | ⟨3, _⟩ => bankG_1420_1975_434 u
  | ⟨4, _⟩ => bankG_4106_5710_1255 u

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ :=
  cutoffCount (helperBank k).shape 179516 h (helperReserve k) - 1

abbrev aux1Reserve : ℕ := 0
abbrev aux1U : ℕ := 14310
def auxBank1At (u : ℕ) : Bank := bankG_501_696_153 u
def auxBank1 : Bank := auxBank1At aux1U
def aux1Cutoff (h : ℕ) : ℕ := cutoffCount auxBank1.shape 179516 h aux1Reserve - 1

theorem bankAt_ok (k : Fin 5) (u : ℕ) : P3_7_1.BankOK (bankAt k u) := by
  fin_cases k
  · exact bankG_501_696_153_ok u
  · exact bankG_547_760_167_ok u
  · exact bankG_621_864_190_ok u
  · exact bankG_1420_1975_434_ok u
  · exact bankG_4106_5710_1255_ok u

theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) := bankAt_ok k (helperU k)
theorem auxBank1At_ok (u : ℕ) : P3_7_1.BankOK (auxBank1At u) := bankG_501_696_153_ok u
theorem helperU_even (k : Fin 5) : (helperBank k).shape.U % 2 = 0 := by fin_cases k <;> decide

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2394 ≤ h) (hi : h ≤ 34105) :
    WidthGuard (helperBank k) 179516 h (helperReserve k) := by
  have w0 : WidthGuard (helperBank k) 179516 2394 (helperReserve k) := by
    fin_cases k <;> unfold WidthGuard <;> decide +kernel
  have rfit : 2 * helperReserve k ≤ (helperBank k).shape.B := by fin_cases k <;> decide
  exact width_at_height _ _ 2394 h _ lo (by omega) rfit w0

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2394 ≤ h) (hi : h ≤ 34105) :
    helperCutoff k h + 2 * h * helperReserve k < (helperBank k).shape.m * 179516 :=
  FreeSource.buffered_fit (helperBank k) 179516 h (helperReserve k) (helper_width k lo hi)

theorem aux1_width {h : ℕ} (lo : 2394 ≤ h) (hi : h ≤ 34105) :
    WidthGuard auxBank1 179516 h aux1Reserve := by
  have w0 : WidthGuard auxBank1 179516 2394 aux1Reserve := by unfold WidthGuard; decide +kernel
  exact width_at_height _ _ 2394 h _ lo (by omega) (by decide) w0

theorem aux1_cutoff_fit {h : ℕ} (lo : 2394 ≤ h) (hi : h ≤ 34105) :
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
  ⟨helperBank k,helperReserve k,t.slope+t.excess,t.slope,(match t with | .twoSlopes => 503329 | .jetBoundary => 1027608),1⟩
private theorem mainOK (k:Fin 5) (t:HelperTest) {h : ℕ} (lo:2394≤h) (hi:h≤2619) :
    ∃ x y, x≤y ∧ y≤(helperBank k).shape.U ∧ y≤Oct86.side (helperBank k).shape.U ∧
    Oct86.Margin (mainReq k t) x y h := by
  fin_cases k <;> cases t
  · refine ⟨10119,10119,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 0 .twoSlopes) (ends:=[2395, 2397, 2401, 2408, 2422, 2450, 2506, 2619]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨10119,10119,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 0 .jetBoundary) (ends:=[2394, 2395, 2397, 2401, 2408, 2422, 2450, 2506, 2619]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨11170,11170,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 1 .twoSlopes) (ends:=[2397, 2401, 2408, 2422, 2450, 2506, 2619]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨11170,11170,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 1 .jetBoundary) (ends:=[2394, 2395, 2397, 2401, 2408, 2422, 2450, 2506, 2619]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨14934,14934,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 2 .twoSlopes) (ends:=[2397, 2401, 2408, 2422, 2450, 2506, 2619]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨14934,14934,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 2 .jetBoundary) (ends:=[2394, 2395, 2397, 2401, 2408, 2422, 2450, 2506, 2619]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨31054,31054,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 3 .twoSlopes) (ends:=[2401, 2408, 2422, 2450, 2506, 2619]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨31054,31054,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 3 .jetBoundary) (ends:=[2394, 2395, 2397, 2401, 2408, 2422, 2450, 2506, 2619]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨80000,80000,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 4 .twoSlopes) (ends:=[2408, 2422, 2450, 2506, 2619]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨80000,80000,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 4 .jetBoundary) (ends:=[2397, 2401, 2408, 2422, 2450, 2506, 2619]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi

private def fourReq (k:Fin 5) : Request :=
  ⟨helperBank k,helperReserve k,4,2,513804,1⟩
private theorem fourOK (k:Fin 5) {h : ℕ} (lo:2394≤h) (hi:h≤2619) :
    ∃ x y, x≤y ∧ y≤(helperBank k).shape.U ∧ y≤Oct86.side (helperBank k).shape.U ∧
    Oct86.Margin (fourReq k) x y h := by
  fin_cases k
  · refine ⟨10119,10119,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (fourReq 0) (ends:=[2408, 2422, 2450, 2506, 2619]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨11170,11170,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (fourReq 1) (ends:=[2408, 2422, 2450, 2506, 2619]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨14934,14934,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (fourReq 2) (ends:=[2408, 2422, 2450, 2506, 2619]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨31054,31054,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (fourReq 3) (ends:=[2408, 2422, 2450, 2506, 2619]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨80000,80000,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (fourReq 4) (ends:=[2408, 2422, 2450, 2506, 2619]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi

theorem helper_rect_nonzero (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2394 ≤ h) (hi : h ≤ 2619) :
    ∃ P ∈ helperSub Crt word k, P ≠ 0 :=
  by
  obtain ⟨x,y,xy,yu,hc,hm⟩ := mainOK k .twoSlopes lo hi
  exact Oct86.exists_aux (mainReq k .twoSlopes) x y xy yu hc (by omega) (by omega)
    Crt word (helper_bank_ok k) (helper_width k lo (by omega)) hm

theorem helper_rect_avoids (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2394 ≤ h) (hi : h ≤ 2619) (t : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : t.slope ≤ G.natDegree) (seed : t.seed ≤ seedDegree G)
    (excess : G.natDegree + t.excess ≤ jetDegree G) :
    ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q :=
  by
  classical
  have hd : 0 < t.slope := by cases t <;> decide
  have pos := hd.trans_le slope
  obtain ⟨M⟩ := HelperPhysicalModel.exists_model Crt irr pos
  have gw (a : ℕ) (gj : a ≤ jetDegree G) :
      128451*a ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw := by
    have h1 := HelperWeightCap.weight_lower M irr.ne_zero (131071-h) (by omega)
    have h2 := Nat.mul_le_mul (show 128451 ≤ 131071-h-1 by omega) gj
    have h3 : (131071-h-1) * jetDegree G + jetDegree G = (131071-h) * jetDegree G := by
      rw [← Nat.succ_mul, show (131071-h-1).succ = 131071-h by omega]
    omega
  have hchar : (helperBank k).shape.U < K1.p := by fin_cases k <;> decide
  have hw := helper_width k lo (by omega)
  have gj : t.slope + t.excess ≤ jetDegree G := (Nat.add_le_add_right slope _).trans excess
  obtain ⟨x,y,xy,yu,hc,hm⟩ := mainOK k t lo hi
  cases t with
  | jetBoundary =>
    exact Oct86.avoid_aux (mainReq k .jetBoundary) xy yu hc (helper_bank_ok k) hchar
      lo hi hw hm Crt word M irr pos seeded gj slope (gw _ gj) seed
  | twoSlopes =>
    by_cases large : 4 ≤ jetDegree G
    · obtain ⟨a,b,ab,bu,bc,bm⟩ := fourOK k lo hi
      exact Oct86.avoid_aux (fourReq k) ab bu bc (helper_bank_ok k) hchar
        lo hi hw bm Crt word M irr pos seeded large slope (gw 4 large) seed
    by_contra! common
    have wt := Oct86.doubleWeight M irr slope (by omega) (by omega) hi
      (helper_rect_nonzero k Crt word lo hi) common
    obtain ⟨Q,hQ,hn⟩ := Oct86.avoid_aux (mainReq k .twoSlopes) xy yu hc (helper_bank_ok k) hchar
      lo hi hw hm Crt word M irr pos seeded gj slope wt seed
    exact hn (common Q hQ)

private theorem shape_lower_bound {G : Jet} (nz : G ≠ 0) : G.natDegree ≤ jetDegree G := by
  have coeff : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have cap := (jetDegree_le G _).1 le_rfl _ _ coeff
  omega

theorem helper_rect_common_caps (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2394 ≤ h) (hi : h ≤ 2619) {G : Jet} (irr : Irreducible G)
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
    (lo : 2394 ≤ h) (hi : h ≤ 2619) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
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
  have hwtGH : 503329 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (MG.mul MH).raw := by
    change _ ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (MG.raw * MH.raw)
    rw [RawPhysicalDegree.weight_product _ _ MG.primitive.ne_zero MH.primitive.ne_zero]
    have hG := Oct86.linearWeight MG g gs hp hi (helper_rect_nonzero k Crt word lo hi) allG
    have hH := Oct86.linearWeight MH i hs hp hi (helper_rect_nonzero k Crt word lo hi) allH
    omega
  have hdegGH : 2 + 0 ≤ jetDegree (G * H) := by
    rw [jetDegree_mul g.ne_zero i.ne_zero]; omega
  have hslGH : 2 ≤ (G * H).natDegree := by
    rw [natDegree_mul g.ne_zero i.ne_zero]; omega
  have hsdGH : 1 ≤ seedDegree (G * H) := by
    rw [seedDegree_mul g.ne_zero i.ne_zero]; omega
  apply Oct86.contradiction (mainReq k .twoSlopes) x y xy yu hp hl Crt word (MG.mul MH)
    (mul_ne_zero g.ne_zero i.ne_zero) hsdGH hdegGH hslGH
    hwtGH
    hr.moment.2 nz hw.le hr.nodes.le hr.moment.1 hm
  intro ax W hW P inside
  apply HelperPrefix.product_power cop
  · exact RectangularHelperShift.common_power hp hW Crt word (helperBank k).shape (Oct86.byAxis ax x y)
      g gs gu hU (fun _ mem => allG _ (Oct86.sub_axis Crt word ax xy hc mem)) P inside
  · exact RectangularHelperShift.common_power hp hW Crt word (helperBank k).shape (Oct86.byAxis ax x y)
      i hs hu hU (fun _ mem => allH _ (Oct86.sub_axis Crt word ax xy hc mem)) P inside
end
end Koala6978.Band78A1.Helper5
