import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band78A1_Helper5
import ProximityPrize.SubmissionLower.Band78_RectHelper
import ProximityPrize.SubmissionLower.Z6969Pack0642

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.HelperForbid
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow PhysicalWindow.Compact
open Koala6978.ShaveS2Core (squareBox)
open Koala6978.RectHelper
  (virtReq subRectReq rect_avoiding_of_virt_tri_cover rect_avoiding_of_subrect_cover
   rect_shrunk_of_virt_tri_cover rectEvaluated_square_mono)
open Koala6978.Band78A1.Helper5
  (bankAt helperBank helperReserve helperU helperCutoff bankAt_ok helper_bank_ok
   auxBank1At aux1U aux1Reserve auxBank1 aux1Cutoff auxBank1At_ok helperSub)
open scoped Classical

def affineCap (k : Fin 5) : ℕ :=
  match k.val with
  | 0 => 72
  | 1 => 74
  | 2 => 76
  | 3 => 74
  | 4 => 76
  | _ => 0

def forbidCutoff (k : Fin 5) (a : ℕ) : ℕ :=
  match k.val, a with
  | 0, 1 => 73
  | 0, 2 => 71
  | 0, 3 => 69
  | 0, 4 => 65
  | 0, 5 => 61
  | 0, 6 => 39
  | 0, 7 => 10
  | 1, 1 => 75
  | 1, 2 => 73
  | 1, 3 => 69
  | 1, 4 => 67
  | 1, 5 => 63
  | 1, 6 => 40
  | 1, 7 => 10
  | 2, 1 => 77
  | 2, 2 => 75
  | 2, 3 => 73
  | 2, 4 => 69
  | 2, 5 => 67
  | 2, 6 => 48
  | 2, 7 => 15
  | 3, 1 => 75
  | 3, 2 => 73
  | 3, 3 => 71
  | 3, 4 => 67
  | 3, 5 => 65
  | 3, 6 => 43
  | 3, 7 => 11
  | 4, 1 => 77
  | 4, 2 => 75
  | 4, 3 => 73
  | 4, 4 => 71
  | 4, 5 => 67
  | 4, 6 => 47
  | 4, 7 => 16
  | _, _ => 0

def naU : Fin 5 → ℕ := ![8868, 12476, 14790, 27080, 81782]
def hvyU : Fin 5 → ℕ := ![7336, 10320, 12294, 22388, 68084]
def dpU : Fin 5 → ℕ := ![5636, 7888, 9354, 16926, 51950]
abbrev aux1HvyU : ℕ := 7336
abbrev aux1DpU : ℕ := 6310

def IsHeavy (a s : ℕ) : Prop :=
  (2 ≤ a ∧ 15 ≤ s) ∨ (3 ≤ a ∧ 11 ≤ s) ∨ (4 ≤ a ∧ 10 ≤ s) ∨ (5 ≤ a ∧ 8 ≤ s) ∨ (6 ≤ a ∧ 7 ≤ s) ∨ 7 ≤ a

def IsDeep (a s : ℕ) : Prop :=
  (2 ≤ a ∧ 33 ≤ s) ∨ (3 ≤ a ∧ 25 ≤ s) ∨ (4 ≤ a ∧ 19 ≤ s) ∨ (5 ≤ a ∧ 14 ≤ s) ∨ (6 ≤ a ∧ 9 ≤ s) ∨ 7 ≤ a

private def reqF_0_1 : Request := ⟨helperBank 0, helperReserve 0, 1, 1, 128603, 73⟩
private theorem covF_0_1 : Cover (Rectangle (subRectReq reqF_0_1 1329) 1329) 2467 2332 [2335, 2352, 2426, 2467] := rectangleCover (by decide +kernel)
private def reqF_0_2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 257207, 71⟩
private theorem covF_0_2 : Cover (Rectangle (subRectReq reqF_0_2 1329) 1329) 2467 2332 [2341, 2385, 2467] := rectangleCover (by decide +kernel)
private def reqF_0_3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 385811, 69⟩
private theorem covF_0_3 : Cover (Rectangle (subRectReq reqF_0_3 1329) 1329) 2467 2332 [2351, 2438, 2467] := rectangleCover (by decide +kernel)
private def reqF_0_4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 514415, 65⟩
private theorem covF_0_4 : Cover (Rectangle (subRectReq reqF_0_4 1329) 1329) 2467 2332 [2335, 2352, 2426, 2467] := rectangleCover (by decide +kernel)
private def reqF_0_5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 643019, 61⟩
private theorem covF_0_5 : Cover (Triangular (virtReq reqF_0_5)) 2467 2332 [2336, 2357, 2448, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqF_0_6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 771623, 39⟩
private theorem covF_0_6 : Cover (Triangular (virtReq reqF_0_6)) 2467 2332 [2337, 2363, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqF_0_7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 900227, 10⟩
private theorem covF_0_7 : Cover (Triangular (virtReq reqF_0_7)) 2467 2332 [2333, 2341, 2376, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqF_1_1 : Request := ⟨helperBank 1, helperReserve 1, 1, 1, 128603, 75⟩
private theorem covF_1_1 : Cover (Rectangle (subRectReq reqF_1_1 1505) 1505) 2467 2332 [2351, 2430, 2467] := rectangleCover (by decide +kernel)
private def reqF_1_2 : Request := ⟨helperBank 1, helperReserve 1, 2, 1, 257207, 73⟩
private theorem covF_1_2 : Cover (Rectangle (subRectReq reqF_1_2 1505) 1505) 2467 2332 [2351, 2430, 2467] := rectangleCover (by decide +kernel)
private def reqF_1_3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 385811, 69⟩
private theorem covF_1_3 : Cover (Rectangle (subRectReq reqF_1_3 1882) 1882) 2467 2332 [2339, 2371, 2467] := rectangleCover (by decide +kernel)
private def reqF_1_4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 514415, 67⟩
private theorem covF_1_4 : Cover (Rectangle (subRectReq reqF_1_4 1505) 1505) 2467 2332 [2333, 2341, 2372, 2467] := rectangleCover (by decide +kernel)
private def reqF_1_5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 643019, 63⟩
private theorem covF_1_5 : Cover (Triangular (virtReq reqF_1_5)) 2467 2332 [2336, 2355, 2430, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqF_1_6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 771623, 40⟩
private theorem covF_1_6 : Cover (Triangular (virtReq reqF_1_6)) 2467 2332 [2337, 2360, 2450, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqF_1_7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 900227, 10⟩
private theorem covF_1_7 : Cover (Triangular (virtReq reqF_1_7)) 2467 2332 [2334, 2345, 2388, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqF_2_1 : Request := ⟨helperBank 2, helperReserve 2, 1, 1, 128603, 77⟩
private theorem covF_2_1 : Cover (Rectangle (subRectReq reqF_2_1 1801) 1801) 2467 2332 [2343, 2390, 2467] := rectangleCover (by decide +kernel)
private def reqF_2_2 : Request := ⟨helperBank 2, helperReserve 2, 2, 1, 257207, 75⟩
private theorem covF_2_2 : Cover (Rectangle (subRectReq reqF_2_2 1801) 1801) 2467 2332 [2345, 2400, 2467] := rectangleCover (by decide +kernel)
private def reqF_2_3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 385811, 73⟩
private theorem covF_2_3 : Cover (Rectangle (subRectReq reqF_2_3 1801) 1801) 2467 2332 [2349, 2420, 2467] := rectangleCover (by decide +kernel)
private def reqF_2_4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 514415, 69⟩
private theorem covF_2_4 : Cover (Rectangle (subRectReq reqF_2_4 1801) 1801) 2467 2332 [2332, 2336, 2352, 2414, 2467] := rectangleCover (by decide +kernel)
private def reqF_2_5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 643019, 67⟩
private theorem covF_2_5 : Cover (Rectangle (subRectReq reqF_2_5 1801) 1801) 2467 2332 [2340, 2375, 2467] := rectangleCover (by decide +kernel)
private def reqF_2_6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 771623, 48⟩
private theorem covF_2_6 : Cover (Triangular (virtReq reqF_2_6)) 2467 2332 [2344, 2394, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqF_2_7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 900227, 15⟩
private theorem covF_2_7 : Cover (Triangular (virtReq reqF_2_7)) 2467 2332 [2334, 2346, 2393, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqF_3_1 : Request := ⟨helperBank 3, helperReserve 3, 1, 1, 128603, 75⟩
private theorem covF_3_1 : Cover (Rectangle (subRectReq reqF_3_1 3314) 3314) 2467 2332 [2342, 2381, 2467] := rectangleCover (by decide +kernel)
private def reqF_3_2 : Request := ⟨helperBank 3, helperReserve 3, 2, 1, 257207, 73⟩
private theorem covF_3_2 : Cover (Rectangle (subRectReq reqF_3_2 3314) 3314) 2467 2332 [2344, 2390, 2467] := rectangleCover (by decide +kernel)
private def reqF_3_3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 385811, 71⟩
private theorem covF_3_3 : Cover (Rectangle (subRectReq reqF_3_3 3314) 3314) 2467 2332 [2347, 2404, 2467] := rectangleCover (by decide +kernel)
private def reqF_3_4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 514415, 67⟩
private theorem covF_3_4 : Cover (Rectangle (subRectReq reqF_3_4 3314) 3314) 2467 2332 [2332, 2335, 2346, 2385, 2467] := rectangleCover (by decide +kernel)
private def reqF_3_5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 643019, 65⟩
private theorem covF_3_5 : Cover (Rectangle (subRectReq reqF_3_5 3314) 3314) 2467 2332 [2339, 2367, 2466, 2467] := rectangleCover (by decide +kernel)
private def reqF_3_6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 771623, 43⟩
private theorem covF_3_6 : Cover (Triangular (virtReq reqF_3_6)) 2467 2332 [2332, 2335, 2346, 2384, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqF_3_7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 900227, 11⟩
private theorem covF_3_7 : Cover (Triangular (virtReq reqF_3_7)) 2467 2332 [2332, 2336, 2350, 2399, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqF_4_1 : Request := ⟨helperBank 4, helperReserve 4, 1, 1, 128603, 77⟩
private theorem covF_4_1 : Cover (Rectangle (subRectReq reqF_4_1 9933) 9933) 2467 2332 [2337, 2357, 2424, 2467] := rectangleCover (by decide +kernel)
private def reqF_4_2 : Request := ⟨helperBank 4, helperReserve 4, 2, 1, 257207, 75⟩
private theorem covF_4_2 : Cover (Rectangle (subRectReq reqF_4_2 9933) 9933) 2467 2332 [2339, 2366, 2455, 2467] := rectangleCover (by decide +kernel)
private def reqF_4_3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 385811, 73⟩
private theorem covF_4_3 : Cover (Rectangle (subRectReq reqF_4_3 9933) 9933) 2467 2332 [2342, 2378, 2467] := rectangleCover (by decide +kernel)
private def reqF_4_4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 514415, 71⟩
private theorem covF_4_4 : Cover (Rectangle (subRectReq reqF_4_4 9933) 9933) 2467 2332 [2346, 2396, 2467] := rectangleCover (by decide +kernel)
private def reqF_4_5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 643019, 67⟩
private theorem covF_4_5 : Cover (Rectangle (subRectReq reqF_4_5 9933) 9933) 2467 2332 [2334, 2344, 2377, 2467] := rectangleCover (by decide +kernel)
private def reqF_4_6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 771623, 47⟩
private theorem covF_4_6 : Cover (Triangular (virtReq reqF_4_6)) 2467 2332 [2335, 2348, 2391, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqF_4_7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 900227, 16⟩
private theorem covF_4_7 : Cover (Triangular (virtReq reqF_4_7)) 2467 2332 [2335, 2348, 2391, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)

theorem forbid_a1_k {h : ℕ} (lo : 2332 ≤ h) (hi : h ≤ 2467)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (helperSub Crt word k) G)
    (hjd : 1 ≤ jetDegree G)
    (hwt : 128603 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G ≤ affineCap k := by
  by_contra! hgt
  have hsd : forbidCutoff k 1 ≤ seedDegree G := by fin_cases k <;> simp [forbidCutoff, affineCap] at hgt ⊢ <;> omega
  have hex : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q := by
    fin_cases k
    · exact rect_avoiding_of_subrect_cover reqF_0_1 1329 2332 2467 _ (by decide) (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_0_1 lo hi Crt word M com.1 com.2.1 com.2.2.1 hjd hwt hsd
    · exact rect_avoiding_of_subrect_cover reqF_1_1 1505 2332 2467 _ (by decide) (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_1_1 lo hi Crt word M com.1 com.2.1 com.2.2.1 hjd hwt hsd
    · exact rect_avoiding_of_subrect_cover reqF_2_1 1801 2332 2467 _ (by decide) (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_2_1 lo hi Crt word M com.1 com.2.1 com.2.2.1 hjd hwt hsd
    · exact rect_avoiding_of_subrect_cover reqF_3_1 3314 2332 2467 _ (by decide) (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_3_1 lo hi Crt word M com.1 com.2.1 com.2.2.1 hjd hwt hsd
    · exact rect_avoiding_of_subrect_cover reqF_4_1 9933 2332 2467 _ (by decide) (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_4_1 lo hi Crt word M com.1 com.2.1 com.2.2.1 hjd hwt hsd
  obtain ⟨Q, hQ, hnd⟩ := hex
  exact hnd (com.2.2.2 Q hQ)

theorem forbid_helper {h : ℕ} (lo : 2332 ≤ h) (hi : h ≤ 2467)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (helperSub Crt word k) G)
    (ha2 : 2 ≤ jetDegree G) (ha7 : jetDegree G ≤ 7)
    (hwt : jetDegree G * 128604 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < forbidCutoff k (jetDegree G) := by
  by_contra! hge
  have hex : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q := by
    have hcases : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨ jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases hcases with ha | ha | ha | ha | ha | ha <;> fin_cases k
    · exact rect_avoiding_of_subrect_cover reqF_0_2 1329 2332 2467 _ (by decide) (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_0_2 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_1_2 1505 2332 2467 _ (by decide) (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_1_2 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_2_2 1801 2332 2467 _ (by decide) (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_2_2 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_3_2 3314 2332 2467 _ (by decide) (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_3_2 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_4_2 9933 2332 2467 _ (by decide) (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_4_2 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_0_3 1329 2332 2467 _ (by decide) (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_0_3 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_1_3 1882 2332 2467 _ (by decide) (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_1_3 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_2_3 1801 2332 2467 _ (by decide) (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_2_3 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_3_3 3314 2332 2467 _ (by decide) (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_3_3 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_4_3 9933 2332 2467 _ (by decide) (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_4_3 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_0_4 1329 2332 2467 _ (by decide) (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_0_4 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_1_4 1505 2332 2467 _ (by decide) (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_1_4 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_2_4 1801 2332 2467 _ (by decide) (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_2_4 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_3_4 3314 2332 2467 _ (by decide) (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_3_4 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_4_4 9933 2332 2467 _ (by decide) (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_4_4 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover reqF_0_5 2332 2467 _ (by decide) (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_0_5 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover reqF_1_5 2332 2467 _ (by decide) (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_1_5 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_2_5 1801 2332 2467 _ (by decide) (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_2_5 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_3_5 3314 2332 2467 _ (by decide) (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_3_5 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover reqF_4_5 9933 2332 2467 _ (by decide) (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_4_5 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover reqF_0_6 2332 2467 _ (by decide) (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_0_6 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover reqF_1_6 2332 2467 _ (by decide) (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_1_6 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover reqF_2_6 2332 2467 _ (by decide) (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_2_6 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover reqF_3_6 2332 2467 _ (by decide) (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_3_6 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover reqF_4_6 2332 2467 _ (by decide) (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_4_6 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover reqF_0_7 2332 2467 _ (by decide) (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_0_7 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover reqF_1_7 2332 2467 _ (by decide) (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_1_7 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover reqF_2_7 2332 2467 _ (by decide) (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_2_7 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover reqF_3_7 2332 2467 _ (by decide) (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_3_7 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover reqF_4_7 2332 2467 _ (by decide) (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_4_7 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
  obtain ⟨Q, hQ, hnd⟩ := hex
  exact hnd (com.2.2.2 Q hQ)

-- Shrunk helper covers (77 virt_tri certs across na, hvy, dp, aux1_hvy, aux1_dp)
private theorem shrink_bank_rect (big small : P1_7.Bank) (r deg wt sd : ℕ) (ends : List ℕ)
    (hUeven : small.shape.U % 2 = 0) (hsmallOk : P3_7_1.BankOK small)
    (hm : small.shape.m = big.shape.m) (hB : small.shape.B = big.shape.B)
    (hJeq : small.shape.J = big.shape.J) (hu : small.shape.U ≤ big.shape.U)
    (hJ : small.shape.J < 131071 - 2467) (hU : small.shape.U < K1.p)
    (hres : 2 * r ≤ small.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard small 179633 2332 r)
    (hcov : Cover (Triangular (virtReq ⟨small, r, deg + 1, 2, wt + 128603, sd + 1⟩)) 2467 2332 ends)
    {h : ℕ} (lo : 2332 ≤ h) (hi : h ≤ 2467)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (KoalaRect.rectEvaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179633 h r - 1) (squareBox big.shape.U)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179633 h r - 1) (squareBox small.shape.U)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179633 h r - 1) (squareBox small.shape.U), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179633 h r - 1) (squareBox small.shape.U)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179633 h r - 1) (squareBox small.shape.U)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hcut : Lower6960.HelperSource.cutoffCount small.shape 179633 h r - 1 =
      Lower6960.HelperSource.cutoffCount big.shape 179633 h r - 1 := by
    simp only [Lower6960.HelperSource.cutoffCount, hm]
  have hsub : KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179633 h r - 1) (squareBox small.shape.U) ≤
      KoalaRect.rectEvaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179633 h r - 1) (squareBox big.shape.U) := by
    cases hs : small.shape; cases hb : big.shape
    simp only [hs, hb] at hm hB hJeq hu ⊢
    subst hm hB hJeq
    exact rectEvaluated_square_mono Crt word hu
  have hcom : PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179633 h r - 1) (squareBox small.shape.U)) G :=
    ⟨common.1, common.2.1, common.2.2.1, fun Q hQ => common.2.2.2 Q (hsub hQ)⟩
  have hres2 := rect_shrunk_of_virt_tri_cover small r deg wt sd 128603 2332 2467 ends hUeven hsmallOk hJ hU (by decide) (by decide) hres hw hcov lo hi Crt word phys (by simpa only [hcut] using hcom) jd wd ud (by omega)
  refine ⟨hcom, ?_, ?_⟩
  · simpa only [hcut] using hres2.1
  · intro Q₁ Q₂ hQ₁ hQ₂ hcop
    exact hres2.2 Q₁ Q₂ (by simpa only [hcut] using hQ₁) (by simpa only [hcut] using hQ₂) hcop

private theorem cov_na_0 : Cover (Triangular (virtReq ⟨bankAt 0 (naU 0), helperReserve 0, 3, 2, 385810, 2⟩)) 2467 2332 [2332, 2336, 2353, 2427, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_na_1 : Cover (Triangular (virtReq ⟨bankAt 1 (naU 1), helperReserve 1, 3, 2, 385810, 2⟩)) 2467 2332 [2332, 2335, 2347, 2394, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_na_2 : Cover (Triangular (virtReq ⟨bankAt 2 (naU 2), helperReserve 2, 3, 2, 385810, 2⟩)) 2467 2332 [2332, 2335, 2347, 2394, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_na_3 : Cover (Triangular (virtReq ⟨bankAt 3 (naU 3), helperReserve 3, 3, 2, 385810, 2⟩)) 2467 2332 [2332, 2335, 2346, 2384, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_na_4 : Cover (Triangular (virtReq ⟨bankAt 4 (naU 4), helperReserve 4, 3, 2, 385810, 2⟩)) 2467 2332 [2332, 2335, 2345, 2378, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem shr_na (k : Fin 5) {h : ℕ} (lo : 2332 ≤ h) (hi : h ≤ 2467)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (jd : 2 ≤ jetDegree G) (ud : 1 ≤ seedDegree G)
    (wd : 2 * 128604 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (squareBox (naU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (squareBox (naU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (squareBox (naU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (squareBox (naU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (naU 0)) (helperReserve 0) 2 257207 1 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_0 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (naU 1)) (helperReserve 1) 2 257207 1 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_1 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (naU 2)) (helperReserve 2) 2 257207 1 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_2 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (naU 3)) (helperReserve 3) 2 257207 1 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_3 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (naU 4)) (helperReserve 4) 2 257207 1 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_4 lo hi Crt word phys common jd wd ud
private theorem cov_hvy_0_2 : Cover (Triangular (virtReq ⟨bankAt 0 (hvyU 0), helperReserve 0, 3, 2, 385810, 16⟩)) 2467 2332 [2332, 2336, 2353, 2427, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_0_3 : Cover (Triangular (virtReq ⟨bankAt 0 (hvyU 0), helperReserve 0, 4, 2, 514414, 12⟩)) 2467 2332 [2377, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_0_4 : Cover (Triangular (virtReq ⟨bankAt 0 (hvyU 0), helperReserve 0, 5, 2, 643018, 11⟩)) 2467 2332 [2452, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_0_5 : Cover (Triangular (virtReq ⟨bankAt 0 (hvyU 0), helperReserve 0, 6, 2, 771622, 9⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_0_6 : Cover (Triangular (virtReq ⟨bankAt 0 (hvyU 0), helperReserve 0, 7, 2, 900226, 8⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_0_7 : Cover (Triangular (virtReq ⟨bankAt 0 (hvyU 0), helperReserve 0, 8, 2, 1028830, 2⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_1_2 : Cover (Triangular (virtReq ⟨bankAt 1 (hvyU 1), helperReserve 1, 3, 2, 385810, 16⟩)) 2467 2332 [2332, 2335, 2347, 2394, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_1_3 : Cover (Triangular (virtReq ⟨bankAt 1 (hvyU 1), helperReserve 1, 4, 2, 514414, 12⟩)) 2467 2332 [2374, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_1_4 : Cover (Triangular (virtReq ⟨bankAt 1 (hvyU 1), helperReserve 1, 5, 2, 643018, 11⟩)) 2467 2332 [2441, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_1_5 : Cover (Triangular (virtReq ⟨bankAt 1 (hvyU 1), helperReserve 1, 6, 2, 771622, 9⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_1_6 : Cover (Triangular (virtReq ⟨bankAt 1 (hvyU 1), helperReserve 1, 7, 2, 900226, 8⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_1_7 : Cover (Triangular (virtReq ⟨bankAt 1 (hvyU 1), helperReserve 1, 8, 2, 1028830, 2⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_2_2 : Cover (Triangular (virtReq ⟨bankAt 2 (hvyU 2), helperReserve 2, 3, 2, 385810, 16⟩)) 2467 2332 [2332, 2335, 2347, 2394, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_2_3 : Cover (Triangular (virtReq ⟨bankAt 2 (hvyU 2), helperReserve 2, 4, 2, 514414, 12⟩)) 2467 2332 [2375, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_2_4 : Cover (Triangular (virtReq ⟨bankAt 2 (hvyU 2), helperReserve 2, 5, 2, 643018, 11⟩)) 2467 2332 [2441, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_2_5 : Cover (Triangular (virtReq ⟨bankAt 2 (hvyU 2), helperReserve 2, 6, 2, 771622, 9⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_2_6 : Cover (Triangular (virtReq ⟨bankAt 2 (hvyU 2), helperReserve 2, 7, 2, 900226, 8⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_2_7 : Cover (Triangular (virtReq ⟨bankAt 2 (hvyU 2), helperReserve 2, 8, 2, 1028830, 2⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_3_2 : Cover (Triangular (virtReq ⟨bankAt 3 (hvyU 3), helperReserve 3, 3, 2, 385810, 16⟩)) 2467 2332 [2332, 2335, 2346, 2384, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_3_3 : Cover (Triangular (virtReq ⟨bankAt 3 (hvyU 3), helperReserve 3, 4, 2, 514414, 12⟩)) 2467 2332 [2371, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_3_4 : Cover (Triangular (virtReq ⟨bankAt 3 (hvyU 3), helperReserve 3, 5, 2, 643018, 11⟩)) 2467 2332 [2432, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_3_5 : Cover (Triangular (virtReq ⟨bankAt 3 (hvyU 3), helperReserve 3, 6, 2, 771622, 9⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_3_6 : Cover (Triangular (virtReq ⟨bankAt 3 (hvyU 3), helperReserve 3, 7, 2, 900226, 8⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_3_7 : Cover (Triangular (virtReq ⟨bankAt 3 (hvyU 3), helperReserve 3, 8, 2, 1028830, 2⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_4_2 : Cover (Triangular (virtReq ⟨bankAt 4 (hvyU 4), helperReserve 4, 3, 2, 385810, 16⟩)) 2467 2332 [2332, 2335, 2345, 2378, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_4_3 : Cover (Triangular (virtReq ⟨bankAt 4 (hvyU 4), helperReserve 4, 4, 2, 514414, 12⟩)) 2467 2332 [2368, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_4_4 : Cover (Triangular (virtReq ⟨bankAt 4 (hvyU 4), helperReserve 4, 5, 2, 643018, 11⟩)) 2467 2332 [2423, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_4_5 : Cover (Triangular (virtReq ⟨bankAt 4 (hvyU 4), helperReserve 4, 6, 2, 771622, 9⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_4_6 : Cover (Triangular (virtReq ⟨bankAt 4 (hvyU 4), helperReserve 4, 7, 2, 900226, 8⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_hvy_4_7 : Cover (Triangular (virtReq ⟨bankAt 4 (hvyU 4), helperReserve 4, 8, 2, 1028830, 2⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem shr_heavy (k : Fin 5) {h : ℕ} (lo : 2332 ≤ h) (hi : h ≤ 2467)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128604 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsHeavy (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (squareBox (hvyU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (squareBox (hvyU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (squareBox (hvyU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (squareBox (hvyU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128604 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128604 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha <;> fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 2 257207 15 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 2 257207 15 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 2 257207 15 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 2 257207 15 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 2 257207 15 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 3 385811 11 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 3 385811 11 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 3 385811 11 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 3 385811 11 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 3 385811 11 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 4 514415 10 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 4 514415 10 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 4 514415 10 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 4 514415 10 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 4 514415 10 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 5 643019 8 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 5 643019 8 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 5 643019 8 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 5 643019 8 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 5 643019 8 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 6 771623 7 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 6 771623 7 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 6 771623 7 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 6 771623 7 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 6 771623 7 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 7 900227 1 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 7 900227 1 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 7 900227 1 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 7 900227 1 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 7 900227 1 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_7 lo hi Crt word phys common ha (wstep 7 ha) us
private theorem cov_dp_0_2 : Cover (Triangular (virtReq ⟨bankAt 0 (dpU 0), helperReserve 0, 3, 2, 385810, 34⟩)) 2467 2332 [2340, 2379, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_0_3 : Cover (Triangular (virtReq ⟨bankAt 0 (dpU 0), helperReserve 0, 4, 2, 514414, 26⟩)) 2467 2332 [2332, 2336, 2353, 2427, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_0_4 : Cover (Triangular (virtReq ⟨bankAt 0 (dpU 0), helperReserve 0, 5, 2, 643018, 20⟩)) 2467 2332 [2347, 2417, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_0_5 : Cover (Triangular (virtReq ⟨bankAt 0 (dpU 0), helperReserve 0, 6, 2, 771622, 15⟩)) 2467 2332 [2378, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_0_6 : Cover (Triangular (virtReq ⟨bankAt 0 (dpU 0), helperReserve 0, 7, 2, 900226, 10⟩)) 2467 2332 [2416, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_0_7 : Cover (Triangular (virtReq ⟨bankAt 0 (dpU 0), helperReserve 0, 8, 2, 1028830, 2⟩)) 2467 2332 [2440, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_1_2 : Cover (Triangular (virtReq ⟨bankAt 1 (dpU 1), helperReserve 1, 3, 2, 385810, 34⟩)) 2467 2332 [2337, 2361, 2455, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_1_3 : Cover (Triangular (virtReq ⟨bankAt 1 (dpU 1), helperReserve 1, 4, 2, 514414, 26⟩)) 2467 2332 [2332, 2335, 2347, 2394, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_1_4 : Cover (Triangular (virtReq ⟨bankAt 1 (dpU 1), helperReserve 1, 5, 2, 643018, 20⟩)) 2467 2332 [2347, 2410, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_1_5 : Cover (Triangular (virtReq ⟨bankAt 1 (dpU 1), helperReserve 1, 6, 2, 771622, 15⟩)) 2467 2332 [2376, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_1_6 : Cover (Triangular (virtReq ⟨bankAt 1 (dpU 1), helperReserve 1, 7, 2, 900226, 10⟩)) 2467 2332 [2412, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_1_7 : Cover (Triangular (virtReq ⟨bankAt 1 (dpU 1), helperReserve 1, 8, 2, 1028830, 2⟩)) 2467 2332 [2435, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_2_2 : Cover (Triangular (virtReq ⟨bankAt 2 (dpU 2), helperReserve 2, 3, 2, 385810, 34⟩)) 2467 2332 [2332, 2336, 2352, 2414, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_2_3 : Cover (Triangular (virtReq ⟨bankAt 2 (dpU 2), helperReserve 2, 4, 2, 514414, 26⟩)) 2467 2332 [2332, 2335, 2347, 2394, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_2_4 : Cover (Triangular (virtReq ⟨bankAt 2 (dpU 2), helperReserve 2, 5, 2, 643018, 20⟩)) 2467 2332 [2350, 2425, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_2_5 : Cover (Triangular (virtReq ⟨bankAt 2 (dpU 2), helperReserve 2, 6, 2, 771622, 15⟩)) 2467 2332 [2382, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_2_6 : Cover (Triangular (virtReq ⟨bankAt 2 (dpU 2), helperReserve 2, 7, 2, 900226, 10⟩)) 2467 2332 [2419, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_2_7 : Cover (Triangular (virtReq ⟨bankAt 2 (dpU 2), helperReserve 2, 8, 2, 1028830, 2⟩)) 2467 2332 [2445, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_3_2 : Cover (Triangular (virtReq ⟨bankAt 3 (dpU 3), helperReserve 3, 3, 2, 385810, 34⟩)) 2467 2332 [2333, 2340, 2365, 2453, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_3_3 : Cover (Triangular (virtReq ⟨bankAt 3 (dpU 3), helperReserve 3, 4, 2, 514414, 26⟩)) 2467 2332 [2332, 2335, 2346, 2384, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_3_4 : Cover (Triangular (virtReq ⟨bankAt 3 (dpU 3), helperReserve 3, 5, 2, 643018, 20⟩)) 2467 2332 [2348, 2408, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_3_5 : Cover (Triangular (virtReq ⟨bankAt 3 (dpU 3), helperReserve 3, 6, 2, 771622, 15⟩)) 2467 2332 [2376, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_3_6 : Cover (Triangular (virtReq ⟨bankAt 3 (dpU 3), helperReserve 3, 7, 2, 900226, 10⟩)) 2467 2332 [2410, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_3_7 : Cover (Triangular (virtReq ⟨bankAt 3 (dpU 3), helperReserve 3, 8, 2, 1028830, 2⟩)) 2467 2332 [2433, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_4_2 : Cover (Triangular (virtReq ⟨bankAt 4 (dpU 4), helperReserve 4, 3, 2, 385810, 34⟩)) 2467 2332 [2332, 2335, 2345, 2378, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_4_3 : Cover (Triangular (virtReq ⟨bankAt 4 (dpU 4), helperReserve 4, 4, 2, 514414, 26⟩)) 2467 2332 [2332, 2335, 2345, 2378, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_4_4 : Cover (Triangular (virtReq ⟨bankAt 4 (dpU 4), helperReserve 4, 5, 2, 643018, 20⟩)) 2467 2332 [2347, 2401, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_4_5 : Cover (Triangular (virtReq ⟨bankAt 4 (dpU 4), helperReserve 4, 6, 2, 771622, 15⟩)) 2467 2332 [2373, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_4_6 : Cover (Triangular (virtReq ⟨bankAt 4 (dpU 4), helperReserve 4, 7, 2, 900226, 10⟩)) 2467 2332 [2404, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_dp_4_7 : Cover (Triangular (virtReq ⟨bankAt 4 (dpU 4), helperReserve 4, 8, 2, 1028830, 2⟩)) 2467 2332 [2426, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem shr_deep (k : Fin 5) {h : ℕ} (lo : 2332 ≤ h) (hi : h ≤ 2467)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128604 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsDeep (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (squareBox (dpU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (squareBox (dpU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (squareBox (dpU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (squareBox (dpU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128604 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128604 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha <;> fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 2 257207 33 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 2 257207 33 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 2 257207 33 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 2 257207 33 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 2 257207 33 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 3 385811 25 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 3 385811 25 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 3 385811 25 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 3 385811 25 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 3 385811 25 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 4 514415 19 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 4 514415 19 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 4 514415 19 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 4 514415 19 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 4 514415 19 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 5 643019 14 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 5 643019 14 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 5 643019 14 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 5 643019 14 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 5 643019 14 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 6 771623 9 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 6 771623 9 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 6 771623 9 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 6 771623 9 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 6 771623 9 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 7 900227 1 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 7 900227 1 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 7 900227 1 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 7 900227 1 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 7 900227 1 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_7 lo hi Crt word phys common ha (wstep 7 ha) us
private theorem cov_aux1_hvy_2 : Cover (Triangular (virtReq ⟨auxBank1At aux1HvyU, aux1Reserve, 3, 2, 385810, 16⟩)) 2467 2332 [2332, 2336, 2353, 2427, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_aux1_hvy_3 : Cover (Triangular (virtReq ⟨auxBank1At aux1HvyU, aux1Reserve, 4, 2, 514414, 12⟩)) 2467 2332 [2377, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_aux1_hvy_4 : Cover (Triangular (virtReq ⟨auxBank1At aux1HvyU, aux1Reserve, 5, 2, 643018, 11⟩)) 2467 2332 [2452, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_aux1_hvy_5 : Cover (Triangular (virtReq ⟨auxBank1At aux1HvyU, aux1Reserve, 6, 2, 771622, 9⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_aux1_hvy_6 : Cover (Triangular (virtReq ⟨auxBank1At aux1HvyU, aux1Reserve, 7, 2, 900226, 8⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_aux1_hvy_7 : Cover (Triangular (virtReq ⟨auxBank1At aux1HvyU, aux1Reserve, 8, 2, 1028830, 2⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem shr_aux1_hvy {h : ℕ} (lo : 2332 ≤ h) (hi : h ≤ 2467)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (KoalaRect.rectEvaluated Crt word auxBank1.shape (aux1Cutoff h) (squareBox aux1U)) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128604 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsHeavy (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (auxBank1At aux1HvyU).shape (aux1Cutoff h) (squareBox aux1HvyU)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (auxBank1At aux1HvyU).shape (aux1Cutoff h) (squareBox aux1HvyU), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (auxBank1At aux1HvyU).shape (aux1Cutoff h) (squareBox aux1HvyU)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (auxBank1At aux1HvyU).shape (aux1Cutoff h) (squareBox aux1HvyU)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128604 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128604 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1HvyU) aux1Reserve 2 257207 15 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_hvy_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1HvyU) aux1Reserve 3 385811 11 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_hvy_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1HvyU) aux1Reserve 4 514415 10 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_hvy_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1HvyU) aux1Reserve 5 643019 8 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_hvy_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1HvyU) aux1Reserve 6 771623 7 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_hvy_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1HvyU) aux1Reserve 7 900227 1 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_hvy_7 lo hi Crt word phys common ha (wstep 7 ha) us
private theorem cov_aux1_dp_2 : Cover (Triangular (virtReq ⟨auxBank1At aux1DpU, aux1Reserve, 3, 2, 385810, 26⟩)) 2467 2332 [2332, 2336, 2353, 2427, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_aux1_dp_3 : Cover (Triangular (virtReq ⟨auxBank1At aux1DpU, aux1Reserve, 4, 2, 514414, 21⟩)) 2467 2332 [2359, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_aux1_dp_4 : Cover (Triangular (virtReq ⟨auxBank1At aux1DpU, aux1Reserve, 5, 2, 643018, 17⟩)) 2467 2332 [2400, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_aux1_dp_5 : Cover (Triangular (virtReq ⟨auxBank1At aux1DpU, aux1Reserve, 6, 2, 771622, 11⟩)) 2467 2332 [2431, 2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_aux1_dp_6 : Cover (Triangular (virtReq ⟨auxBank1At aux1DpU, aux1Reserve, 7, 2, 900226, 10⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem cov_aux1_dp_7 : Cover (Triangular (virtReq ⟨auxBank1At aux1DpU, aux1Reserve, 8, 2, 1028830, 2⟩)) 2467 2332 [2467] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem shr_aux1_dp {h : ℕ} (lo : 2332 ≤ h) (hi : h ≤ 2467)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (KoalaRect.rectEvaluated Crt word auxBank1.shape (aux1Cutoff h) (squareBox aux1U)) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128604 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsDeep (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (auxBank1At aux1DpU).shape (aux1Cutoff h) (squareBox aux1DpU)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (auxBank1At aux1DpU).shape (aux1Cutoff h) (squareBox aux1DpU), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (auxBank1At aux1DpU).shape (aux1Cutoff h) (squareBox aux1DpU)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (auxBank1At aux1DpU).shape (aux1Cutoff h) (squareBox aux1DpU)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128604 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128604 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1DpU) aux1Reserve 2 257207 25 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_dp_2 lo hi Crt word phys common ha (wstep 2 ha) (by omega)
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1DpU) aux1Reserve 3 385811 20 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_dp_3 lo hi Crt word phys common ha (wstep 3 ha) (by omega)
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1DpU) aux1Reserve 4 514415 16 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_dp_4 lo hi Crt word phys common ha (wstep 4 ha) (by omega)
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1DpU) aux1Reserve 5 643019 10 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_dp_5 lo hi Crt word phys common ha (wstep 5 ha) (by omega)
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1DpU) aux1Reserve 6 771623 9 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_dp_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1DpU) aux1Reserve 7 900227 1 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_dp_7 lo hi Crt word phys common ha (wstep 7 ha) us

end
end Koala6978.Band78A1.HelperForbid
