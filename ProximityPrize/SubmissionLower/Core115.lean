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
  | ⟨0, _⟩ => 22308
  | ⟨1, _⟩ => 24228
  | ⟨2, _⟩ => 31108
  | ⟨3, _⟩ => 65270
  | ⟨4, _⟩ => 225000

abbrev bankG_527_733_161 (u : ℕ) : P1_7.Bank := ⟨⟨527, 733, 161, u⟩, 4474853130240, 8090007746⟩
theorem bankG_527_733_161_ok (u : ℕ) : P3_7_1.BankOK (bankG_527_733_161 u) := bank_ok_fast 527 733 161 u 4474853130240 8090007746 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_583_810_178 (u : ℕ) : P1_7.Bank := ⟨⟨583, 810, 178, u⟩, 6050351677440, 12055039083⟩
theorem bankG_583_810_178_ok (u : ℕ) : P3_7_1.BankOK (bankG_583_810_178 u) := bank_ok_fast 583 810 178 u 6050351677440 12055039083 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_739_1028_226 (u : ℕ) : P1_7.Bank := ⟨⟨739, 1028, 226, u⟩, 12317051322368, 31217099024⟩
theorem bankG_739_1028_226_ok (u : ℕ) : P3_7_1.BankOK (bankG_739_1028_226 u) := bank_ok_fast 739 1028 226 u 12317051322368 31217099024 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_1610_2239_492 (u : ℕ) : P1_7.Bank := ⟨⟨1610, 2239, 492, u⟩, 126854508052480, 699148573266⟩
theorem bankG_1610_2239_492_ok (u : ℕ) : P3_7_1.BankOK (bankG_1610_2239_492 u) := bank_ok_fast 1610 2239 492 u 126854508052480 699148573266 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankG_5120_7121_1565 (u : ℕ) : P1_7.Bank := ⟨⟨5120, 7121, 1565, u⟩, 4072345613107200, 71359737064154⟩
theorem bankG_5120_7121_1565_ok (u : ℕ) : P3_7_1.BankOK (bankG_5120_7121_1565 u) := bank_ok_fast 5120 7121 1565 u 4072345613107200 71359737064154 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def bankAt (k : Fin 5) (u : ℕ) : Bank :=
  match k with
  | ⟨0, _⟩ => bankG_527_733_161 u
  | ⟨1, _⟩ => bankG_583_810_178 u
  | ⟨2, _⟩ => bankG_739_1028_226 u
  | ⟨3, _⟩ => bankG_1610_2239_492 u
  | ⟨4, _⟩ => bankG_5120_7121_1565 u

def helperBank (k : Fin 5) : Bank := bankAt k (helperU k)

def helperCutoff (k : Fin 5) (h : ℕ) : ℕ :=
  cutoffCount (helperBank k).shape 179497 h (helperReserve k) - 1

abbrev aux1Reserve : ℕ := 0
abbrev aux1U : ℕ := 22308
def auxBank1At (u : ℕ) : Bank := bankG_527_733_161 u
def auxBank1 : Bank := auxBank1At aux1U
def aux1Cutoff (h : ℕ) : ℕ := cutoffCount auxBank1.shape 179497 h aux1Reserve - 1

theorem bankAt_ok (k : Fin 5) (u : ℕ) : P3_7_1.BankOK (bankAt k u) := by
  fin_cases k
  · exact bankG_527_733_161_ok u
  · exact bankG_583_810_178_ok u
  · exact bankG_739_1028_226_ok u
  · exact bankG_1610_2239_492_ok u
  · exact bankG_5120_7121_1565_ok u

theorem helper_bank_ok (k : Fin 5) : P3_7_1.BankOK (helperBank k) := bankAt_ok k (helperU k)
theorem auxBank1At_ok (u : ℕ) : P3_7_1.BankOK (auxBank1At u) := bankG_527_733_161_ok u
theorem helperU_even (k : Fin 5) : (helperBank k).shape.U % 2 = 0 := by fin_cases k <;> decide

theorem helper_width (k : Fin 5) {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 34105) :
    WidthGuard (helperBank k) 179497 h (helperReserve k) := by
  have w0 : WidthGuard (helperBank k) 179497 2401 (helperReserve k) := by
    fin_cases k <;> unfold WidthGuard <;> decide +kernel
  have rfit : 2 * helperReserve k ≤ (helperBank k).shape.B := by fin_cases k <;> decide
  exact width_at_height _ _ 2401 h _ lo (by omega) rfit w0

theorem helper_cutoff_fit (k : Fin 5) {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 34105) :
    helperCutoff k h + 2 * h * helperReserve k < (helperBank k).shape.m * 179497 :=
  FreeSource.buffered_fit (helperBank k) 179497 h (helperReserve k) (helper_width k lo hi)

theorem aux1_width {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 34105) :
    WidthGuard auxBank1 179497 h aux1Reserve := by
  have w0 : WidthGuard auxBank1 179497 2401 aux1Reserve := by unfold WidthGuard; decide +kernel
  exact width_at_height _ _ 2401 h _ lo (by omega) (by decide) w0

theorem aux1_cutoff_fit {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 34105) :
    aux1Cutoff h + 2 * h * aux1Reserve < auxBank1.shape.m * 179497 :=
  FreeSource.buffered_fit auxBank1 179497 h aux1Reserve (aux1_width lo hi)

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
  ⟨helperBank k,helperReserve k,t.slope+t.excess,t.slope,if t.slope=2 then 380000 else 128367*(t.slope+t.excess),1⟩
theorem mainOK (k:Fin 5) (t:HelperTest) {h : ℕ} (lo:2401≤h) (hi:h≤2703) :
    ∃ x y, x≤y ∧ y≤(helperBank k).shape.U ∧ y≤Oct86.side (helperBank k).shape.U ∧
    Oct86.Margin (mainReq k t) x y h := by
  fin_cases k <;> cases t
  · refine ⟨15773,15773,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 0 .twoSlopes) (ends:=[2410, 2458, 2683, 2695, 2703]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨15773,15773,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 0 .jetBoundary) (ends:=[2498, 2695, 2703]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨17131,17131,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 1 .twoSlopes) (ends:=[2405, 2428, 2532, 2695, 2703]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨17131,17131,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 1 .jetBoundary) (ends:=[2493, 2695, 2703]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨21996,21996,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 2 .twoSlopes) (ends:=[2409, 2449, 2624, 2695, 2703]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨21996,21996,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 2 .jetBoundary) (ends:=[2490, 2695, 2703]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨46152,46152,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 3 .twoSlopes) (ends:=[2406, 2430, 2527, 2695, 2703]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨46152,46152,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 3 .jetBoundary) (ends:=[2478, 2695, 2703]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨145000,145000,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 4 .twoSlopes) (ends:=[2452, 2656, 2695, 2703]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
  · refine ⟨145000,145000,by decide,by decide,by decide,?_⟩
    exact Oct86.cert_margin (mainReq 4 .jetBoundary) (ends:=[2522, 2695, 2703]) (Oct86.cover (by decide +kernel)) (by decide) (by decide) lo hi
theorem helper_rect_nonzero (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2401 ≤ h) (hi : h ≤ 2703) :
    ∃ P ∈ helperSub Crt word k, P ≠ 0 :=
  by
  obtain ⟨x,y,xy,yu,hc,hm⟩ := mainOK k .twoSlopes lo hi
  exact Oct86.exists_aux (mainReq k .twoSlopes) x y xy yu hc (by omega) (by omega)
    Crt word (helper_bank_ok k) (helper_width k lo (by omega)) hm

end
end Koala6978.Band78A1.Helper5
