import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band78A1_Helper5
import ProximityPrize.SubmissionLower.Band78_RectHelper
import ProximityPrize.SubmissionLower.Z6969Pack0642

set_option Elab.async false
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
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

open Koala6978.RectHelper
  (virtReq subRectReq rect_avoiding_of_virt_tri_cover rect_avoiding_of_subrect_cover
   rect_shrunk_of_virt_tri_cover rectEvaluated_square_mono)
open Koala6978.Band78A1.Helper5
  (bankAt helperBank helperReserve helperU helperCutoff bankAt_ok helper_bank_ok
   auxBank1At aux1U aux1Reserve auxBank1 aux1Cutoff auxBank1At_ok helperSub)
open scoped Classical

def affineCap (k : Fin 5) : ℕ :=
  match k.val with
  | 0 => 70
  | 1 => 72
  | 2 => 74
  | 3 => 72
  | 4 => 74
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
  | 4, 6 => 49
  | 4, 7 => 16
  | _, _ => 0

def naU : Fin 5 → ℕ := ![12228, 13452, 17600, 36852, 114692]
def hvyU : Fin 5 → ℕ := ![10076, 11088, 14494, 30394, 94602]
def dpU : Fin 5 → ℕ := ![7614, 8372, 10750, 22786, 70448]
abbrev aux1HvyU : ℕ := 7300
abbrev aux1DpU : ℕ := 6270

def IsHeavy (a s : ℕ) : Prop :=
  (2 ≤ a ∧ 15 ≤ s) ∨ (3 ≤ a ∧ 11 ≤ s) ∨ (4 ≤ a ∧ 10 ≤ s) ∨ (5 ≤ a ∧ 8 ≤ s) ∨ (6 ≤ a ∧ 7 ≤ s) ∨ 7 ≤ a

def IsDeep (a s : ℕ) : Prop :=
  (2 ≤ a ∧ 33 ≤ s) ∨ (3 ≤ a ∧ 25 ≤ s) ∨ (4 ≤ a ∧ 19 ≤ s) ∨ (5 ≤ a ∧ 14 ≤ s) ∨ (6 ≤ a ∧ 9 ≤ s) ∨ 7 ≤ a

private def reqF_0_1 : Request := ⟨helperBank 0, helperReserve 0, 1, 1, 128451, 71⟩
private theorem covF_0_1 : Cover (Oct86.Check reqF_0_1 1876 12488) 2619 2402 [2503, 2619] := Oct86.cover (by decide +kernel)
private def reqF_0_2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 256903, 71⟩
private theorem covF_0_2 : Cover (Oct86.Check reqF_0_2 1986 12488) 2619 2402 [2540, 2619] := Oct86.cover (by decide +kernel)
private def reqF_0_3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 385355, 69⟩
private theorem covF_0_3 : Cover (Oct86.Check reqF_0_3 2097 12488) 2619 2402 [2548, 2619] := Oct86.cover (by decide +kernel)
private def reqF_0_4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 513807, 65⟩
private theorem covF_0_4 : Cover (Oct86.Check reqF_0_4 2097 12488) 2619 2402 [2531, 2619] := Oct86.cover (by decide +kernel)
private def reqF_0_5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 642259, 61⟩
private theorem covF_0_5 : Cover (Oct86.Check reqF_0_5 2317 12488) 2619 2402 [2523, 2619] := Oct86.cover (by decide +kernel)
private def reqF_0_6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 770711, 39⟩
private theorem covF_0_6 : Cover (Oct86.Check reqF_0_6 11037 11037) 2619 2402 [2402, 2407, 2428, 2520, 2619] := Oct86.cover (by decide +kernel)
private def reqF_0_7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 899163, 10⟩
private theorem covF_0_7 : Cover (Oct86.Check reqF_0_7 11037 11037) 2619 2402 [2425, 2530, 2619] := Oct86.cover (by decide +kernel)
private def reqF_1_1 : Request := ⟨helperBank 1, helperReserve 1, 1, 1, 128451, 73⟩
private theorem covF_1_1 : Cover (Oct86.Check reqF_1_1 2125 13358) 2619 2402 [2524, 2619] := Oct86.cover (by decide +kernel)
private def reqF_1_2 : Request := ⟨helperBank 1, helperReserve 1, 2, 1, 256903, 73⟩
private theorem covF_1_2 : Cover (Oct86.Check reqF_1_2 2243 13358) 2619 2402 [2559, 2619] := Oct86.cover (by decide +kernel)
private def reqF_1_3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 385355, 69⟩
private theorem covF_1_3 : Cover (Oct86.Check reqF_1_3 2243 13358) 2619 2402 [2538, 2619] := Oct86.cover (by decide +kernel)
private def reqF_1_4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 513807, 67⟩
private theorem covF_1_4 : Cover (Oct86.Check reqF_1_4 2361 13358) 2619 2402 [2552, 2619] := Oct86.cover (by decide +kernel)
private def reqF_1_5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 642259, 63⟩
private theorem covF_1_5 : Cover (Oct86.Check reqF_1_5 2479 13358) 2619 2402 [2544, 2619] := Oct86.cover (by decide +kernel)
private def reqF_1_6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 770711, 40⟩
private theorem covF_1_6 : Cover (Oct86.Check reqF_1_6 11807 11807) 2619 2402 [2402, 2406, 2424, 2500, 2619] := Oct86.cover (by decide +kernel)
private def reqF_1_7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 899163, 10⟩
private theorem covF_1_7 : Cover (Oct86.Check reqF_1_7 11807 11807) 2619 2402 [2412, 2459, 2619] := Oct86.cover (by decide +kernel)
private def reqF_2_1 : Request := ⟨helperBank 2, helperReserve 2, 1, 1, 128451, 75⟩
private theorem covF_2_1 : Cover (Oct86.Check reqF_2_1 2351 17736) 2619 2402 [2495, 2619] := Oct86.cover (by decide +kernel)
private def reqF_2_2 : Request := ⟨helperBank 2, helperReserve 2, 2, 1, 256903, 75⟩
private theorem covF_2_2 : Cover (Oct86.Check reqF_2_2 2508 17736) 2619 2402 [2527, 2619] := Oct86.cover (by decide +kernel)
private def reqF_2_3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 385355, 73⟩
private theorem covF_2_3 : Cover (Oct86.Check reqF_2_3 2508 17736) 2619 2402 [2535, 2619] := Oct86.cover (by decide +kernel)
private def reqF_2_4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 513807, 69⟩
private theorem covF_2_4 : Cover (Oct86.Check reqF_2_4 2664 17736) 2619 2402 [2520, 2619] := Oct86.cover (by decide +kernel)
private def reqF_2_5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 642259, 67⟩
private theorem covF_2_5 : Cover (Oct86.Check reqF_2_5 2821 17736) 2619 2402 [2539, 2619] := Oct86.cover (by decide +kernel)
private def reqF_2_6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 770711, 48⟩
private theorem covF_2_6 : Cover (Oct86.Check reqF_2_6 15676 15676) 2619 2402 [2405, 2422, 2492, 2619] := Oct86.cover (by decide +kernel)
private def reqF_2_7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 899163, 15⟩
private theorem covF_2_7 : Cover (Oct86.Check reqF_2_7 15676 15676) 2619 2402 [2424, 2520, 2619] := Oct86.cover (by decide +kernel)
private def reqF_3_1 : Request := ⟨helperBank 3, helperReserve 3, 1, 1, 128451, 73⟩
private theorem covF_3_1 : Cover (Oct86.Check reqF_3_1 5594 37230) 2619 2402 [2487, 2619] := Oct86.cover (by decide +kernel)
private def reqF_3_2 : Request := ⟨helperBank 3, helperReserve 3, 2, 1, 256903, 73⟩
private theorem covF_3_2 : Cover (Oct86.Check reqF_3_2 5594 37230) 2619 2402 [2517, 2619] := Oct86.cover (by decide +kernel)
private def reqF_3_3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 385355, 71⟩
private theorem covF_3_3 : Cover (Oct86.Check reqF_3_3 5923 37230) 2619 2402 [2524, 2619] := Oct86.cover (by decide +kernel)
private def reqF_3_4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 513807, 67⟩
private theorem covF_3_4 : Cover (Oct86.Check reqF_3_4 6252 37230) 2619 2402 [2510, 2619] := Oct86.cover (by decide +kernel)
private def reqF_3_5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 642259, 65⟩
private theorem covF_3_5 : Cover (Oct86.Check reqF_3_5 6581 37230) 2619 2402 [2529, 2619] := Oct86.cover (by decide +kernel)
private def reqF_3_6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 770711, 43⟩
private theorem covF_3_6 : Cover (Oct86.Check reqF_3_6 32907 32907) 2619 2402 [2402, 2406, 2421, 2478, 2619] := Oct86.cover (by decide +kernel)
private def reqF_3_7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 899163, 11⟩
private theorem covF_3_7 : Cover (Oct86.Check reqF_3_7 32907 32907) 2619 2402 [2412, 2453, 2609, 2619] := Oct86.cover (by decide +kernel)
private def reqF_4_1 : Request := ⟨helperBank 4, helperReserve 4, 1, 1, 128451, 75⟩
private theorem covF_4_1 : Cover (Oct86.Check reqF_4_1 16259 81298) 2619 2402 [2463, 2619] := Oct86.cover (by decide +kernel)
private def reqF_4_2 : Request := ⟨helperBank 4, helperReserve 4, 2, 1, 256903, 75⟩
private theorem covF_4_2 : Cover (Oct86.Check reqF_4_2 17072 81298) 2619 2402 [2491, 2619] := Oct86.cover (by decide +kernel)
private def reqF_4_3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 385355, 73⟩
private theorem covF_4_3 : Cover (Oct86.Check reqF_4_3 17885 81298) 2619 2402 [2498, 2619] := Oct86.cover (by decide +kernel)
private def reqF_4_4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 513807, 71⟩
private theorem covF_4_4 : Cover (Oct86.Check reqF_4_4 18698 81298) 2619 2402 [2509, 2619] := Oct86.cover (by decide +kernel)
private def reqF_4_5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 642259, 67⟩
private theorem covF_4_5 : Cover (Oct86.Check reqF_4_5 19511 81298) 2619 2402 [2504, 2619] := Oct86.cover (by decide +kernel)
private def reqF_4_6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 770711, 49⟩
private theorem covF_4_6 : Cover (Oct86.Check reqF_4_6 81298 81298) 2619 2402 [2416, 2471, 2619] := Oct86.cover (by decide +kernel)
private def reqF_4_7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 899163, 16⟩
private theorem covF_4_7 : Cover (Oct86.Check reqF_4_7 81298 81298) 2619 2402 [2424, 2508, 2619] := Oct86.cover (by decide +kernel)

theorem forbid_a1_k {h : ℕ} (lo : 2402 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (helperSub Crt word k) G)
    (hjd : 1 ≤ jetDegree G)
    (hwt : 128451 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G ≤ affineCap k := by
  by_contra! hgt
  have hsd : affineCap k + 1 ≤ seedDegree G := hgt
  have hex : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q := by
    fin_cases k
    · exact Oct86.avoid_aux reqF_0_1 (x:=1876) (y:=12488) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_1_1 (x:=2125) (y:=13358) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_2_1 (x:=2351) (y:=17736) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_3_1 (x:=5594) (y:=37230) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_4_1 (x:=16259) (y:=81298) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
  obtain ⟨Q, hQ, hnd⟩ := hex
  exact hnd (com.2.2.2 Q hQ)

theorem forbid_helper {h : ℕ} (lo : 2402 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (helperSub Crt word k) G)
    (ha2 : 2 ≤ jetDegree G) (ha7 : jetDegree G ≤ 7)
    (hwt : jetDegree G * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < forbidCutoff k (jetDegree G) := by
  by_contra! hge
  have hex : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q := by
    have hcases : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨ jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases hcases with ha | ha | ha | ha | ha | ha <;> fin_cases k
    · exact Oct86.avoid_aux reqF_0_2 (x:=1986) (y:=12488) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_2 (x:=2243) (y:=13358) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_2 (x:=2508) (y:=17736) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_2 (x:=5594) (y:=37230) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_2 (x:=17072) (y:=81298) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_3 (x:=2097) (y:=12488) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_3 (x:=2243) (y:=13358) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_3 (x:=2508) (y:=17736) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_3 (x:=5923) (y:=37230) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_3 (x:=17885) (y:=81298) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_4 (x:=2097) (y:=12488) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_4 (x:=2361) (y:=13358) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_4 (x:=2664) (y:=17736) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_4 (x:=6252) (y:=37230) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_4 (x:=18698) (y:=81298) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_5 (x:=2317) (y:=12488) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_5 (x:=2479) (y:=13358) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_5 (x:=2821) (y:=17736) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_5 (x:=6581) (y:=37230) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_5 (x:=19511) (y:=81298) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_6 (x:=11037) (y:=11037) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_6 (x:=11807) (y:=11807) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_6 (x:=15676) (y:=15676) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_6 (x:=32907) (y:=32907) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_6 (x:=81298) (y:=81298) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_7 (x:=11037) (y:=11037) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_7 (x:=11807) (y:=11807) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_7 (x:=15676) (y:=15676) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_7 (x:=32907) (y:=32907) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_7 (x:=81298) (y:=81298) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
  obtain ⟨Q, hQ, hnd⟩ := hex
  exact hnd (com.2.2.2 Q hQ)

-- Shrunk helper covers (77 virt_tri certs across na, hvy, dp, aux1_hvy, aux1_dp)
private theorem shrink_bank_rect (big small : P1_7.Bank) (r deg wt sd : ℕ) (ends : List ℕ)
    {x y : ℕ} (xy : x ≤ y) (yu : y ≤ small.shape.U) (hc : y ≤ Oct86.side small.shape.U) (hsmallOk : P3_7_1.BankOK small)
    (hm : small.shape.m = big.shape.m) (hB : small.shape.B = big.shape.B)
    (hJeq : small.shape.J = big.shape.J) (hu : small.shape.U ≤ big.shape.U)
    (hJ : small.shape.J < 131071 - 2619) (hU : small.shape.U < K1.p)
    (hres : 2 * r ≤ small.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard small 179536 2402 r)
    (hcov : Cover (Oct86.Check ⟨small, r, deg + 1, 2, wt + 128451, sd + 1⟩ x y) 2619 2402 ends)
    {h : ℕ} (lo : 2402 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (KoalaRect.rectEvaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179536 h r - 1) (Oct86.auxBox big.shape.U)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179536 h r - 1) (Oct86.auxBox small.shape.U)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179536 h r - 1) (Oct86.auxBox small.shape.U), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179536 h r - 1) (Oct86.auxBox small.shape.U)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179536 h r - 1) (Oct86.auxBox small.shape.U)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hcut : Lower6960.HelperSource.cutoffCount small.shape 179536 h r - 1 =
      Lower6960.HelperSource.cutoffCount big.shape 179536 h r - 1 := by
    simp only [Lower6960.HelperSource.cutoffCount, hm]
  have hsub : KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179536 h r - 1) (Oct86.auxBox small.shape.U) ≤
      KoalaRect.rectEvaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179536 h r - 1) (Oct86.auxBox big.shape.U) := by
    cases hs : small.shape; cases hb : big.shape
    simp only [hs, hb] at hm hB hJeq hu ⊢
    subst hm hB hJeq
    exact Oct86.aux_mono Crt word hu
  have hcom : PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179536 h r - 1) (Oct86.auxBox small.shape.U)) G :=
    ⟨common.1, common.2.1, common.2.2.1, fun Q hQ => common.2.2.2 Q (hsub hQ)⟩
  have hres2 := Oct86.shrunk small r deg wt sd 128451 2402 2619 ends xy yu hc hsmallOk hJ hU (by decide) (by decide) hres hw hcov lo hi Crt word phys (by simpa only [hcut] using hcom) jd wd ud (by omega)
  refine ⟨hcom, ?_, ?_⟩
  · simpa only [hcut] using hres2.1
  · intro Q₁ Q₂ hQ₁ hQ₂ hcop
    exact hres2.2 Q₁ Q₂ (by simpa only [hcut] using hQ₁) (by simpa only [hcut] using hQ₂) hcop

private theorem cov_na_0 : Cover (Oct86.Check ⟨bankAt 0 (naU 0), helperReserve 0, 3, 2, 385354, 2⟩ 8646 8646) 2619 2402 [2402, 2407, 2428, 2520, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_na_1 : Cover (Oct86.Check ⟨bankAt 1 (naU 1), helperReserve 1, 3, 2, 385354, 2⟩ 9511 9511) 2619 2402 [2402, 2406, 2424, 2500, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_na_2 : Cover (Oct86.Check ⟨bankAt 2 (naU 2), helperReserve 2, 3, 2, 385354, 2⟩ 12444 12444) 2619 2402 [2402, 2406, 2423, 2494, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_na_3 : Cover (Oct86.Check ⟨bankAt 3 (naU 3), helperReserve 3, 3, 2, 385354, 2⟩ 26058 26058) 2619 2402 [2402, 2406, 2421, 2478, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_na_4 : Cover (Oct86.Check ⟨bankAt 4 (naU 4), helperReserve 4, 3, 2, 385354, 2⟩ 81098 81098) 2619 2402 [2413, 2457, 2616, 2619] := Oct86.cover (by decide +kernel)
theorem shr_na (k : Fin 5) {h : ℕ} (lo : 2402 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (jd : 2 ≤ jetDegree G) (ud : 1 ≤ seedDegree G)
    (wd : 2 * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (naU 0)) (helperReserve 0) 2 256903 1 _ (x:=8646) (y:=8646) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_0 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (naU 1)) (helperReserve 1) 2 256903 1 _ (x:=9511) (y:=9511) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_1 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (naU 2)) (helperReserve 2) 2 256903 1 _ (x:=12444) (y:=12444) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_2 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (naU 3)) (helperReserve 3) 2 256903 1 _ (x:=26058) (y:=26058) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_3 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (naU 4)) (helperReserve 4) 2 256903 1 _ (x:=81098) (y:=81098) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_4 lo hi Crt word phys common jd wd ud
private theorem cov_hvy_0_2 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 3, 2, 385354, 16⟩ 7124 7124) 2619 2402 [2402, 2407, 2428, 2520, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_3 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 4, 2, 513806, 12⟩ 7124 7124) 2619 2402 [2453, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_4 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 5, 2, 642258, 11⟩ 7124 7124) 2619 2402 [2531, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_5 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 6, 2, 770710, 9⟩ 7124 7124) 2619 2402 [2609, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_6 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 7, 2, 899162, 8⟩ 7124 7124) 2619 2402 [2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_7 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 8, 2, 1027614, 2⟩ 7124 7124) 2619 2402 [2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_2 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 3, 2, 385354, 16⟩ 7840 7840) 2619 2402 [2402, 2407, 2428, 2518, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_3 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 4, 2, 513806, 12⟩ 7840 7840) 2619 2402 [2452, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_4 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 5, 2, 642258, 11⟩ 7840 7840) 2619 2402 [2529, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_5 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 6, 2, 770710, 9⟩ 7840 7840) 2619 2402 [2605, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_6 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 7, 2, 899162, 8⟩ 7840 7840) 2619 2402 [2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_7 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 8, 2, 1027614, 2⟩ 7840 7840) 2619 2402 [2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_2 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 3, 2, 385354, 16⟩ 10248 10248) 2619 2402 [2402, 2406, 2423, 2494, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_3 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 4, 2, 513806, 12⟩ 10248 10248) 2619 2402 [2455, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_4 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 5, 2, 642258, 11⟩ 10248 10248) 2619 2402 [2532, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_5 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 6, 2, 770710, 9⟩ 10248 10248) 2619 2402 [2610, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_6 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 7, 2, 899162, 8⟩ 10248 10248) 2619 2402 [2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_7 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 8, 2, 1027614, 2⟩ 10248 10248) 2619 2402 [2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_2 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 3, 2, 385354, 16⟩ 21491 21491) 2619 2402 [2402, 2406, 2421, 2478, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_3 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 4, 2, 513806, 12⟩ 21491 21491) 2619 2402 [2447, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_4 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 5, 2, 642258, 11⟩ 21491 21491) 2619 2402 [2515, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_5 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 6, 2, 770710, 9⟩ 21491 21491) 2619 2402 [2583, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_6 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 7, 2, 899162, 8⟩ 21491 21491) 2619 2402 [2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_7 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 8, 2, 1027614, 2⟩ 21491 21491) 2619 2402 [2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_2 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 3, 2, 385354, 16⟩ 66893 66893) 2619 2402 [2413, 2457, 2616, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_3 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 4, 2, 513806, 12⟩ 66893 66893) 2619 2402 [2459, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_4 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 5, 2, 642258, 11⟩ 66893 66893) 2619 2402 [2525, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_5 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 6, 2, 770710, 9⟩ 66893 66893) 2619 2402 [2591, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_6 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 7, 2, 899162, 8⟩ 66893 66893) 2619 2402 [2619] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_7 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 8, 2, 1027614, 2⟩ 66893 66893) 2619 2402 [2619] := Oct86.cover (by decide +kernel)
theorem shr_heavy (k : Fin 5) {h : ℕ} (lo : 2402 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsHeavy (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128452 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha <;> fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 2 256903 15 _ (x:=7124) (y:=7124) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 2 256903 15 _ (x:=7840) (y:=7840) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 2 256903 15 _ (x:=10248) (y:=10248) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 2 256903 15 _ (x:=21491) (y:=21491) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 2 256903 15 _ (x:=66893) (y:=66893) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 3 385355 11 _ (x:=7124) (y:=7124) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 3 385355 11 _ (x:=7840) (y:=7840) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 3 385355 11 _ (x:=10248) (y:=10248) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 3 385355 11 _ (x:=21491) (y:=21491) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 3 385355 11 _ (x:=66893) (y:=66893) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 4 513807 10 _ (x:=7124) (y:=7124) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 4 513807 10 _ (x:=7840) (y:=7840) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 4 513807 10 _ (x:=10248) (y:=10248) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 4 513807 10 _ (x:=21491) (y:=21491) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 4 513807 10 _ (x:=66893) (y:=66893) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 5 642259 8 _ (x:=7124) (y:=7124) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 5 642259 8 _ (x:=7840) (y:=7840) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 5 642259 8 _ (x:=10248) (y:=10248) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 5 642259 8 _ (x:=21491) (y:=21491) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 5 642259 8 _ (x:=66893) (y:=66893) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 6 770711 7 _ (x:=7124) (y:=7124) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 6 770711 7 _ (x:=7840) (y:=7840) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 6 770711 7 _ (x:=10248) (y:=10248) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 6 770711 7 _ (x:=21491) (y:=21491) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 6 770711 7 _ (x:=66893) (y:=66893) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 7 899163 1 _ (x:=7124) (y:=7124) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 7 899163 1 _ (x:=7840) (y:=7840) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 7 899163 1 _ (x:=10248) (y:=10248) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 7 899163 1 _ (x:=21491) (y:=21491) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 7 899163 1 _ (x:=66893) (y:=66893) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_7 lo hi Crt word phys common ha (wstep 7 ha) us
private theorem cov_dp_0_2 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 3, 2, 385354, 34⟩ 5383 5383) 2619 2402 [2410, 2449, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_3 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 4, 2, 513806, 26⟩ 5383 5383) 2619 2402 [2402, 2407, 2428, 2520, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_4 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 5, 2, 642258, 20⟩ 5383 5383) 2619 2402 [2421, 2508, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_5 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 6, 2, 770710, 15⟩ 5383 5383) 2619 2402 [2455, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_6 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 7, 2, 899162, 10⟩ 5383 5383) 2619 2402 [2497, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_7 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 8, 2, 1027614, 2⟩ 5383 5383) 2619 2402 [2525, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_2 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 3, 2, 385354, 34⟩ 5919 5919) 2619 2402 [2409, 2443, 2589, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_3 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 4, 2, 513806, 26⟩ 5919 5919) 2619 2402 [2402, 2407, 2428, 2518, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_4 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 5, 2, 642258, 20⟩ 5919 5919) 2619 2402 [2421, 2507, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_5 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 6, 2, 770710, 15⟩ 5919 5919) 2619 2402 [2454, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_6 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 7, 2, 899162, 10⟩ 5919 5919) 2619 2402 [2496, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_7 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 8, 2, 1027614, 2⟩ 5919 5919) 2619 2402 [2524, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_2 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 3, 2, 385354, 34⟩ 7601 7601) 2619 2402 [2402, 2406, 2423, 2494, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_3 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 4, 2, 513806, 26⟩ 7601 7601) 2619 2402 [2405, 2422, 2492, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_4 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 5, 2, 642258, 20⟩ 7601 7601) 2619 2402 [2430, 2552, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_5 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 6, 2, 770710, 15⟩ 7601 7601) 2619 2402 [2469, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_6 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 7, 2, 899162, 10⟩ 7601 7601) 2619 2402 [2515, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_7 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 8, 2, 1027614, 2⟩ 7601 7601) 2619 2402 [2550, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_2 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 3, 2, 385354, 34⟩ 16111 16111) 2619 2402 [2405, 2420, 2477, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_3 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 4, 2, 513806, 26⟩ 16111 16111) 2619 2402 [2402, 2406, 2421, 2478, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_4 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 5, 2, 642258, 20⟩ 16111 16111) 2619 2402 [2421, 2497, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_5 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 6, 2, 770710, 15⟩ 16111 16111) 2619 2402 [2452, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_6 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 7, 2, 899162, 10⟩ 16111 16111) 2619 2402 [2491, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_7 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 8, 2, 1027614, 2⟩ 16111 16111) 2619 2402 [2518, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_2 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 3, 2, 385354, 34⟩ 49813 49813) 2619 2402 [2414, 2461, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_3 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 4, 2, 513806, 26⟩ 49813 49813) 2619 2402 [2416, 2470, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_4 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 5, 2, 642258, 20⟩ 49813 49813) 2619 2402 [2437, 2569, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_5 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 6, 2, 770710, 15⟩ 49813 49813) 2619 2402 [2470, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_6 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 7, 2, 899162, 10⟩ 49813 49813) 2619 2402 [2510, 2619] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_7 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 8, 2, 1027614, 2⟩ 49813 49813) 2619 2402 [2539, 2619] := Oct86.cover (by decide +kernel)
theorem shr_deep (k : Fin 5) {h : ℕ} (lo : 2402 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsDeep (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128452 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha <;> fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 2 256903 33 _ (x:=5383) (y:=5383) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 2 256903 33 _ (x:=5919) (y:=5919) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 2 256903 33 _ (x:=7601) (y:=7601) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 2 256903 33 _ (x:=16111) (y:=16111) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 2 256903 33 _ (x:=49813) (y:=49813) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 3 385355 25 _ (x:=5383) (y:=5383) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 3 385355 25 _ (x:=5919) (y:=5919) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 3 385355 25 _ (x:=7601) (y:=7601) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 3 385355 25 _ (x:=16111) (y:=16111) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 3 385355 25 _ (x:=49813) (y:=49813) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 4 513807 19 _ (x:=5383) (y:=5383) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 4 513807 19 _ (x:=5919) (y:=5919) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 4 513807 19 _ (x:=7601) (y:=7601) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 4 513807 19 _ (x:=16111) (y:=16111) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 4 513807 19 _ (x:=49813) (y:=49813) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 5 642259 14 _ (x:=5383) (y:=5383) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 5 642259 14 _ (x:=5919) (y:=5919) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 5 642259 14 _ (x:=7601) (y:=7601) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 5 642259 14 _ (x:=16111) (y:=16111) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 5 642259 14 _ (x:=49813) (y:=49813) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 6 770711 9 _ (x:=5383) (y:=5383) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 6 770711 9 _ (x:=5919) (y:=5919) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 6 770711 9 _ (x:=7601) (y:=7601) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 6 770711 9 _ (x:=16111) (y:=16111) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 6 770711 9 _ (x:=49813) (y:=49813) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 7 899163 1 _ (x:=5383) (y:=5383) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 7 899163 1 _ (x:=5919) (y:=5919) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 7 899163 1 _ (x:=7601) (y:=7601) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 7 899163 1 _ (x:=16111) (y:=16111) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 7 899163 1 _ (x:=49813) (y:=49813) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_7 lo hi Crt word phys common ha (wstep 7 ha) us
end
end Koala6978.Band78A1.HelperForbid
