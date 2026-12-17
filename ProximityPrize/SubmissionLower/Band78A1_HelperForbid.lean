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
  | 0, 6 => 50
  | 0, 7 => 9
  | 1, 1 => 75
  | 1, 2 => 73
  | 1, 3 => 69
  | 1, 4 => 67
  | 1, 5 => 63
  | 1, 6 => 50
  | 1, 7 => 9
  | 2, 1 => 77
  | 2, 2 => 75
  | 2, 3 => 73
  | 2, 4 => 69
  | 2, 5 => 67
  | 2, 6 => 50
  | 2, 7 => 10
  | 3, 1 => 75
  | 3, 2 => 73
  | 3, 3 => 71
  | 3, 4 => 67
  | 3, 5 => 65
  | 3, 6 => 49
  | 3, 7 => 10
  | 4, 1 => 77
  | 4, 2 => 75
  | 4, 3 => 73
  | 4, 4 => 71
  | 4, 5 => 67
  | 4, 6 => 45
  | 4, 7 => 9
  | _, _ => 0

def naU : Fin 5 → ℕ := ![14780, 16198, 20674, 44004, 133712]
def hvyU : Fin 5 → ℕ := ![12162, 13332, 17024, 36270, 110298]
def dpU : Fin 5 → ℕ := ![8992, 9868, 12604, 26920, 82138]
abbrev aux1HvyU : ℕ := 7300
abbrev aux1DpU : ℕ := 6270

def IsHeavy (a s : ℕ) : Prop :=
  (2 ≤ a ∧ 15 ≤ s) ∨ (3 ≤ a ∧ 11 ≤ s) ∨ (4 ≤ a ∧ 10 ≤ s) ∨ (5 ≤ a ∧ 8 ≤ s) ∨ (6 ≤ a ∧ 7 ≤ s) ∨ 7 ≤ a

def IsDeep (a s : ℕ) : Prop :=
  (2 ≤ a ∧ 33 ≤ s) ∨ (3 ≤ a ∧ 25 ≤ s) ∨ (4 ≤ a ∧ 19 ≤ s) ∨ (5 ≤ a ∧ 14 ≤ s) ∨ (6 ≤ a ∧ 9 ≤ s) ∨ 7 ≤ a

private def reqF_0_1 : Request := ⟨helperBank 0, helperReserve 0, 1, 1, 128411, 71⟩
private theorem covF_0_1 : Cover (Oct86.Check reqF_0_1 1879 15192) 2659 2415 [2445, 2587, 2659] := Oct86.cover (by decide +kernel)
private def reqF_0_2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 256823, 71⟩
private theorem covF_0_2 : Cover (Oct86.Check reqF_0_2 1879 15192) 2659 2415 [2481, 2659] := Oct86.cover (by decide +kernel)
private def reqF_0_3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 385235, 69⟩
private theorem covF_0_3 : Cover (Oct86.Check reqF_0_3 2014 15192) 2659 2415 [2489, 2659] := Oct86.cover (by decide +kernel)
private def reqF_0_4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 513647, 65⟩
private theorem covF_0_4 : Cover (Oct86.Check reqF_0_4 2014 15192) 2659 2415 [2472, 2659] := Oct86.cover (by decide +kernel)
private def reqF_0_5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 642059, 61⟩
private theorem covF_0_5 : Cover (Oct86.Check reqF_0_5 2148 15192) 2659 2415 [2463, 2659] := Oct86.cover (by decide +kernel)
private def reqF_0_6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 770471, 50⟩
private theorem covF_0_6 : Cover (Oct86.Check reqF_0_6 13427 13427) 2659 2415 [2417, 2431, 2494, 2659] := Oct86.cover (by decide +kernel)
private def reqF_0_7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 898883, 9⟩
private theorem covF_0_7 : Cover (Oct86.Check reqF_0_7 13427 13427) 2659 2415 [2417, 2430, 2489, 2659] := Oct86.cover (by decide +kernel)
private def reqF_1_1 : Request := ⟨helperBank 1, helperReserve 1, 1, 1, 128411, 73⟩
private theorem covF_1_1 : Cover (Oct86.Check reqF_1_1 2053 16593) 2659 2415 [2477, 2659] := Oct86.cover (by decide +kernel)
private def reqF_1_2 : Request := ⟨helperBank 1, helperReserve 1, 2, 1, 256823, 73⟩
private theorem covF_1_2 : Cover (Oct86.Check reqF_1_2 2053 16593) 2659 2415 [2511, 2659] := Oct86.cover (by decide +kernel)
private def reqF_1_3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 385235, 69⟩
private theorem covF_1_3 : Cover (Oct86.Check reqF_1_3 2199 16593) 2659 2415 [2490, 2659] := Oct86.cover (by decide +kernel)
private def reqF_1_4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 513647, 67⟩
private theorem covF_1_4 : Cover (Oct86.Check reqF_1_4 2346 16593) 2659 2415 [2502, 2659] := Oct86.cover (by decide +kernel)
private def reqF_1_5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 642059, 63⟩
private theorem covF_1_5 : Cover (Oct86.Check reqF_1_5 2493 16593) 2659 2415 [2494, 2659] := Oct86.cover (by decide +kernel)
private def reqF_1_6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 770471, 50⟩
private theorem covF_1_6 : Cover (Oct86.Check reqF_1_6 14666 14666) 2659 2415 [2420, 2447, 2566, 2659] := Oct86.cover (by decide +kernel)
private def reqF_1_7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 898883, 9⟩
private theorem covF_1_7 : Cover (Oct86.Check reqF_1_7 14666 14666) 2659 2415 [2416, 2425, 2464, 2636, 2659] := Oct86.cover (by decide +kernel)
private def reqF_2_1 : Request := ⟨helperBank 2, helperReserve 2, 1, 1, 128411, 75⟩
private theorem covF_2_1 : Cover (Oct86.Check reqF_2_1 2624 21206) 2659 2415 [2499, 2659] := Oct86.cover (by decide +kernel)
private def reqF_2_2 : Request := ⟨helperBank 2, helperReserve 2, 2, 1, 256823, 75⟩
private theorem covF_2_2 : Cover (Oct86.Check reqF_2_2 2811 21206) 2659 2415 [2530, 2659] := Oct86.cover (by decide +kernel)
private def reqF_2_3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 385235, 73⟩
private theorem covF_2_3 : Cover (Oct86.Check reqF_2_3 2811 21206) 2659 2415 [2539, 2659] := Oct86.cover (by decide +kernel)
private def reqF_2_4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 513647, 69⟩
private theorem covF_2_4 : Cover (Oct86.Check reqF_2_4 2998 21206) 2659 2415 [2523, 2659] := Oct86.cover (by decide +kernel)
private def reqF_2_5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 642059, 67⟩
private theorem covF_2_5 : Cover (Oct86.Check reqF_2_5 3186 21206) 2659 2415 [2542, 2659] := Oct86.cover (by decide +kernel)
private def reqF_2_6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 770471, 50⟩
private theorem covF_2_6 : Cover (Oct86.Check reqF_2_6 18743 18743) 2659 2415 [2417, 2429, 2480, 2659] := Oct86.cover (by decide +kernel)
private def reqF_2_7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 898883, 10⟩
private theorem covF_2_7 : Cover (Oct86.Check reqF_2_7 18743 18743) 2659 2415 [2419, 2440, 2529, 2659] := Oct86.cover (by decide +kernel)
private def reqF_3_1 : Request := ⟨helperBank 3, helperReserve 3, 1, 1, 128411, 73⟩
private theorem covF_3_1 : Cover (Oct86.Check reqF_3_1 5547 44830) 2659 2415 [2468, 2659] := Oct86.cover (by decide +kernel)
private def reqF_3_2 : Request := ⟨helperBank 3, helperReserve 3, 2, 1, 256823, 73⟩
private theorem covF_3_2 : Cover (Oct86.Check reqF_3_2 5943 44830) 2659 2415 [2498, 2659] := Oct86.cover (by decide +kernel)
private def reqF_3_3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 385235, 71⟩
private theorem covF_3_3 : Cover (Oct86.Check reqF_3_3 5943 44830) 2659 2415 [2505, 2659] := Oct86.cover (by decide +kernel)
private def reqF_3_4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 513647, 67⟩
private theorem covF_3_4 : Cover (Oct86.Check reqF_3_4 6339 44830) 2659 2415 [2491, 2659] := Oct86.cover (by decide +kernel)
private def reqF_3_5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 642059, 65⟩
private theorem covF_3_5 : Cover (Oct86.Check reqF_3_5 6736 44830) 2659 2415 [2509, 2659] := Oct86.cover (by decide +kernel)
private def reqF_3_6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 770471, 49⟩
private theorem covF_3_6 : Cover (Oct86.Check reqF_3_6 39624 39624) 2659 2415 [2415, 2419, 2434, 2492, 2659] := Oct86.cover (by decide +kernel)
private def reqF_3_7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 898883, 10⟩
private theorem covF_3_7 : Cover (Oct86.Check reqF_3_7 39624 39624) 2659 2415 [2416, 2424, 2455, 2575, 2659] := Oct86.cover (by decide +kernel)
private def reqF_4_1 : Request := ⟨helperBank 4, helperReserve 4, 1, 1, 128411, 75⟩
private theorem covF_4_1 : Cover (Oct86.Check reqF_4_1 19164 95824) 2659 2415 [2489, 2659] := Oct86.cover (by decide +kernel)
private def reqF_4_2 : Request := ⟨helperBank 4, helperReserve 4, 2, 1, 256823, 75⟩
private theorem covF_4_2 : Cover (Oct86.Check reqF_4_2 20123 95824) 2659 2415 [2518, 2659] := Oct86.cover (by decide +kernel)
private def reqF_4_3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 385235, 73⟩
private theorem covF_4_3 : Cover (Oct86.Check reqF_4_3 20123 95824) 2659 2415 [2525, 2659] := Oct86.cover (by decide +kernel)
private def reqF_4_4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 513647, 71⟩
private theorem covF_4_4 : Cover (Oct86.Check reqF_4_4 21081 95824) 2659 2415 [2537, 2659] := Oct86.cover (by decide +kernel)
private def reqF_4_5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 642059, 67⟩
private theorem covF_4_5 : Cover (Oct86.Check reqF_4_5 22997 95824) 2659 2415 [2531, 2659] := Oct86.cover (by decide +kernel)
private def reqF_4_6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 770471, 45⟩
private theorem covF_4_6 : Cover (Oct86.Check reqF_4_6 95824 95824) 2659 2415 [2418, 2433, 2488, 2659] := Oct86.cover (by decide +kernel)
private def reqF_4_7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 898883, 9⟩
private theorem covF_4_7 : Cover (Oct86.Check reqF_4_7 95824 95824) 2659 2415 [2418, 2433, 2488, 2659] := Oct86.cover (by decide +kernel)

theorem forbid_a1_k {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 2659)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (helperSub Crt word k) G)
    (hjd : 1 ≤ jetDegree G)
    (hwt : 128411 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G ≤ affineCap k := by
  by_contra! hgt
  have hsd : affineCap k + 1 ≤ seedDegree G := hgt
  have hex : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q := by
    fin_cases k
    · exact Oct86.avoid_aux reqF_0_1 (x:=1879) (y:=15192) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_1_1 (x:=2053) (y:=16593) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_2_1 (x:=2624) (y:=21206) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_3_1 (x:=5547) (y:=44830) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_4_1 (x:=19164) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
  obtain ⟨Q, hQ, hnd⟩ := hex
  exact hnd (com.2.2.2 Q hQ)

theorem forbid_helper {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 2659)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (helperSub Crt word k) G)
    (ha2 : 2 ≤ jetDegree G) (ha7 : jetDegree G ≤ 7)
    (hwt : jetDegree G * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < forbidCutoff k (jetDegree G) := by
  by_contra! hge
  have hex : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q := by
    have hcases : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨ jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases hcases with ha | ha | ha | ha | ha | ha <;> fin_cases k
    · exact Oct86.avoid_aux reqF_0_2 (x:=1879) (y:=15192) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_2 (x:=2053) (y:=16593) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_2 (x:=2811) (y:=21206) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_2 (x:=5943) (y:=44830) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_2 (x:=20123) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_3 (x:=2014) (y:=15192) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_3 (x:=2199) (y:=16593) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_3 (x:=2811) (y:=21206) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_3 (x:=5943) (y:=44830) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_3 (x:=20123) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_4 (x:=2014) (y:=15192) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_4 (x:=2346) (y:=16593) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_4 (x:=2998) (y:=21206) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_4 (x:=6339) (y:=44830) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_4 (x:=21081) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_5 (x:=2148) (y:=15192) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_5 (x:=2493) (y:=16593) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_5 (x:=3186) (y:=21206) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_5 (x:=6736) (y:=44830) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_5 (x:=22997) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_6 (x:=13427) (y:=13427) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_6 (x:=14666) (y:=14666) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_6 (x:=18743) (y:=18743) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_6 (x:=39624) (y:=39624) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_6 (x:=95824) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_7 (x:=13427) (y:=13427) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_7 (x:=14666) (y:=14666) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_7 (x:=18743) (y:=18743) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_7 (x:=39624) (y:=39624) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_7 (x:=95824) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
  obtain ⟨Q, hQ, hnd⟩ := hex
  exact hnd (com.2.2.2 Q hQ)

-- Shrunk helper covers (77 virt_tri certs across na, hvy, dp, aux1_hvy, aux1_dp)
private theorem shrink_bank_rect (big small : P1_7.Bank) (r deg wt sd : ℕ) (ends : List ℕ)
    {x y : ℕ} (xy : x ≤ y) (yu : y ≤ small.shape.U) (hc : y ≤ Oct86.side small.shape.U) (hsmallOk : P3_7_1.BankOK small)
    (hm : small.shape.m = big.shape.m) (hB : small.shape.B = big.shape.B)
    (hJeq : small.shape.J = big.shape.J) (hu : small.shape.U ≤ big.shape.U)
    (hJ : small.shape.J < 131071 - 2659) (hU : small.shape.U < K1.p)
    (hres : 2 * r ≤ small.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard small 179516 2415 r)
    (hcov : Cover (Oct86.Check ⟨small, r, deg + 1, 2, wt + 128411, sd + 1⟩ x y) 2659 2415 ends)
    {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 2659)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (KoalaRect.rectEvaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179516 h r - 1) (Oct86.auxBox big.shape.U)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179516 h r - 1) (Oct86.auxBox small.shape.U)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179516 h r - 1) (Oct86.auxBox small.shape.U), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179516 h r - 1) (Oct86.auxBox small.shape.U)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179516 h r - 1) (Oct86.auxBox small.shape.U)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hcut : Lower6960.HelperSource.cutoffCount small.shape 179516 h r - 1 =
      Lower6960.HelperSource.cutoffCount big.shape 179516 h r - 1 := by
    simp only [Lower6960.HelperSource.cutoffCount, hm]
  have hsub : KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179516 h r - 1) (Oct86.auxBox small.shape.U) ≤
      KoalaRect.rectEvaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179516 h r - 1) (Oct86.auxBox big.shape.U) := by
    cases hs : small.shape; cases hb : big.shape
    simp only [hs, hb] at hm hB hJeq hu ⊢
    subst hm hB hJeq
    exact Oct86.aux_mono Crt word hu
  have hcom : PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179516 h r - 1) (Oct86.auxBox small.shape.U)) G :=
    ⟨common.1, common.2.1, common.2.2.1, fun Q hQ => common.2.2.2 Q (hsub hQ)⟩
  have hres2 := Oct86.shrunk small r deg wt sd 128411 2415 2659 ends xy yu hc hsmallOk hJ hU (by decide) (by decide) hres hw hcov lo hi Crt word phys (by simpa only [hcut] using hcom) jd wd ud (by omega)
  refine ⟨hcom, ?_, ?_⟩
  · simpa only [hcut] using hres2.1
  · intro Q₁ Q₂ hQ₁ hQ₂ hcop
    exact hres2.2 Q₁ Q₂ (by simpa only [hcut] using hQ₁) (by simpa only [hcut] using hQ₂) hcop

private theorem cov_na_0 : Cover (Oct86.Check ⟨bankAt 0 (naU 0), helperReserve 0, 3, 2, 385234, 2⟩ 10450 10450) 2659 2415 [2429, 2498, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_na_1 : Cover (Oct86.Check ⟨bankAt 1 (naU 1), helperReserve 1, 3, 2, 385234, 2⟩ 11453 11453) 2659 2415 [2429, 2496, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_na_2 : Cover (Oct86.Check ⟨bankAt 2 (naU 2), helperReserve 2, 3, 2, 385234, 2⟩ 14618 14618) 2659 2415 [2428, 2487, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_na_3 : Cover (Oct86.Check ⟨bankAt 3 (naU 3), helperReserve 3, 3, 2, 385234, 2⟩ 31115 31115) 2659 2415 [2427, 2477, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_na_4 : Cover (Oct86.Check ⟨bankAt 4 (naU 4), helperReserve 4, 3, 2, 385234, 2⟩ 94547 94547) 2659 2415 [2437, 2523, 2659] := Oct86.cover (by decide +kernel)
theorem shr_na (k : Fin 5) {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 2659)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (jd : 2 ≤ jetDegree G) (ud : 1 ≤ seedDegree G)
    (wd : 2 * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (naU 0)) (helperReserve 0) 2 256823 1 _ (x:=10450) (y:=10450) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_0 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (naU 1)) (helperReserve 1) 2 256823 1 _ (x:=11453) (y:=11453) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_1 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (naU 2)) (helperReserve 2) 2 256823 1 _ (x:=14618) (y:=14618) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_2 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (naU 3)) (helperReserve 3) 2 256823 1 _ (x:=31115) (y:=31115) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_3 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (naU 4)) (helperReserve 4) 2 256823 1 _ (x:=94547) (y:=94547) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_4 lo hi Crt word phys common jd wd ud
private theorem cov_hvy_0_2 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 3, 2, 385234, 16⟩ 8599 8599) 2659 2415 [2429, 2498, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_3 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 4, 2, 513646, 12⟩ 8599 8599) 2659 2415 [2491, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_4 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 5, 2, 642058, 11⟩ 8599 8599) 2659 2415 [2578, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_5 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 6, 2, 770470, 9⟩ 8599 8599) 2659 2415 [2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_6 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 7, 2, 898882, 8⟩ 8599 8599) 2659 2415 [2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_7 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 8, 2, 1027294, 2⟩ 8599 8599) 2659 2415 [2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_2 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 3, 2, 385234, 16⟩ 9427 9427) 2659 2415 [2429, 2495, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_3 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 4, 2, 513646, 12⟩ 9427 9427) 2659 2415 [2488, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_4 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 5, 2, 642058, 11⟩ 9427 9427) 2659 2415 [2573, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_5 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 6, 2, 770470, 9⟩ 9427 9427) 2659 2415 [2658, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_6 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 7, 2, 898882, 8⟩ 9427 9427) 2659 2415 [2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_7 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 8, 2, 1027294, 2⟩ 9427 9427) 2659 2415 [2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_2 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 3, 2, 385234, 16⟩ 12037 12037) 2659 2415 [2428, 2487, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_3 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 4, 2, 513646, 12⟩ 12037 12037) 2659 2415 [2485, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_4 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 5, 2, 642058, 11⟩ 12037 12037) 2659 2415 [2565, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_5 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 6, 2, 770470, 9⟩ 12037 12037) 2659 2415 [2646, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_6 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 7, 2, 898882, 8⟩ 12037 12037) 2659 2415 [2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_7 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 8, 2, 1027294, 2⟩ 12037 12037) 2659 2415 [2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_2 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 3, 2, 385234, 16⟩ 25646 25646) 2659 2415 [2427, 2477, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_3 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 4, 2, 513646, 12⟩ 25646 25646) 2659 2415 [2478, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_4 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 5, 2, 642058, 11⟩ 25646 25646) 2659 2415 [2550, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_5 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 6, 2, 770470, 9⟩ 25646 25646) 2659 2415 [2623, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_6 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 7, 2, 898882, 8⟩ 25646 25646) 2659 2415 [2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_7 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 8, 2, 1027294, 2⟩ 25646 25646) 2659 2415 [2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_2 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 3, 2, 385234, 16⟩ 77991 77991) 2659 2415 [2437, 2523, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_3 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 4, 2, 513646, 12⟩ 77991 77991) 2659 2415 [2485, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_4 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 5, 2, 642058, 11⟩ 77991 77991) 2659 2415 [2554, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_5 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 6, 2, 770470, 9⟩ 77991 77991) 2659 2415 [2622, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_6 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 7, 2, 898882, 8⟩ 77991 77991) 2659 2415 [2659] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_7 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 8, 2, 1027294, 2⟩ 77991 77991) 2659 2415 [2659] := Oct86.cover (by decide +kernel)
theorem shr_heavy (k : Fin 5) {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 2659)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsHeavy (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128412 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha <;> fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 2 256823 15 _ (x:=8599) (y:=8599) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 2 256823 15 _ (x:=9427) (y:=9427) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 2 256823 15 _ (x:=12037) (y:=12037) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 2 256823 15 _ (x:=25646) (y:=25646) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 2 256823 15 _ (x:=77991) (y:=77991) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 3 385235 11 _ (x:=8599) (y:=8599) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 3 385235 11 _ (x:=9427) (y:=9427) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 3 385235 11 _ (x:=12037) (y:=12037) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 3 385235 11 _ (x:=25646) (y:=25646) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 3 385235 11 _ (x:=77991) (y:=77991) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 4 513647 10 _ (x:=8599) (y:=8599) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 4 513647 10 _ (x:=9427) (y:=9427) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 4 513647 10 _ (x:=12037) (y:=12037) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 4 513647 10 _ (x:=25646) (y:=25646) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 4 513647 10 _ (x:=77991) (y:=77991) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 5 642059 8 _ (x:=8599) (y:=8599) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 5 642059 8 _ (x:=9427) (y:=9427) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 5 642059 8 _ (x:=12037) (y:=12037) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 5 642059 8 _ (x:=25646) (y:=25646) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 5 642059 8 _ (x:=77991) (y:=77991) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 6 770471 7 _ (x:=8599) (y:=8599) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 6 770471 7 _ (x:=9427) (y:=9427) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 6 770471 7 _ (x:=12037) (y:=12037) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 6 770471 7 _ (x:=25646) (y:=25646) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 6 770471 7 _ (x:=77991) (y:=77991) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 7 898883 1 _ (x:=8599) (y:=8599) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 7 898883 1 _ (x:=9427) (y:=9427) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 7 898883 1 _ (x:=12037) (y:=12037) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 7 898883 1 _ (x:=25646) (y:=25646) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 7 898883 1 _ (x:=77991) (y:=77991) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_7 lo hi Crt word phys common ha (wstep 7 ha) us
private theorem cov_dp_0_2 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 3, 2, 385234, 34⟩ 6358 6358) 2659 2415 [2429, 2498, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_3 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 4, 2, 513646, 26⟩ 6358 6358) 2659 2415 [2438, 2548, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_4 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 5, 2, 642058, 20⟩ 6358 6358) 2659 2415 [2470, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_5 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 6, 2, 770470, 15⟩ 6358 6358) 2659 2415 [2517, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_6 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 7, 2, 898882, 10⟩ 6358 6358) 2659 2415 [2573, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_7 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 8, 2, 1027294, 2⟩ 6358 6358) 2659 2415 [2617, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_2 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 3, 2, 385234, 34⟩ 6977 6977) 2659 2415 [2429, 2496, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_3 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 4, 2, 513646, 26⟩ 6977 6977) 2659 2415 [2437, 2539, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_4 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 5, 2, 642058, 20⟩ 6977 6977) 2659 2415 [2467, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_5 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 6, 2, 770470, 15⟩ 6977 6977) 2659 2415 [2513, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_6 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 7, 2, 898882, 10⟩ 6977 6977) 2659 2415 [2566, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_7 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 8, 2, 1027294, 2⟩ 6977 6977) 2659 2415 [2608, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_2 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 3, 2, 385234, 34⟩ 8912 8912) 2659 2415 [2428, 2487, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_3 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 4, 2, 513646, 26⟩ 8912 8912) 2659 2415 [2436, 2530, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_4 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 5, 2, 642058, 20⟩ 8912 8912) 2659 2415 [2466, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_5 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 6, 2, 770470, 15⟩ 8912 8912) 2659 2415 [2509, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_6 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 7, 2, 898882, 10⟩ 8912 8912) 2659 2415 [2560, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_7 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 8, 2, 1027294, 2⟩ 8912 8912) 2659 2415 [2600, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_2 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 3, 2, 385234, 34⟩ 19035 19035) 2659 2415 [2427, 2477, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_3 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 4, 2, 513646, 26⟩ 19035 19035) 2659 2415 [2433, 2507, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_4 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 5, 2, 642058, 20⟩ 19035 19035) 2659 2415 [2459, 2636, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_5 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 6, 2, 770470, 15⟩ 19035 19035) 2659 2415 [2498, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_6 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 7, 2, 898882, 10⟩ 19035 19035) 2659 2415 [2543, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_7 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 8, 2, 1027294, 2⟩ 19035 19035) 2659 2415 [2578, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_2 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 3, 2, 385234, 34⟩ 58079 58079) 2659 2415 [2438, 2527, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_3 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 4, 2, 513646, 26⟩ 58079 58079) 2659 2415 [2440, 2537, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_4 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 5, 2, 642058, 20⟩ 58079 58079) 2659 2415 [2462, 2643, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_5 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 6, 2, 770470, 15⟩ 58079 58079) 2659 2415 [2497, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_6 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 7, 2, 898882, 10⟩ 58079 58079) 2659 2415 [2538, 2659] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_7 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 8, 2, 1027294, 2⟩ 58079 58079) 2659 2415 [2569, 2659] := Oct86.cover (by decide +kernel)
theorem shr_deep (k : Fin 5) {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 2659)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsDeep (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128412 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha <;> fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 2 256823 33 _ (x:=6358) (y:=6358) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 2 256823 33 _ (x:=6977) (y:=6977) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 2 256823 33 _ (x:=8912) (y:=8912) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 2 256823 33 _ (x:=19035) (y:=19035) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 2 256823 33 _ (x:=58079) (y:=58079) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 3 385235 25 _ (x:=6358) (y:=6358) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 3 385235 25 _ (x:=6977) (y:=6977) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 3 385235 25 _ (x:=8912) (y:=8912) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 3 385235 25 _ (x:=19035) (y:=19035) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 3 385235 25 _ (x:=58079) (y:=58079) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 4 513647 19 _ (x:=6358) (y:=6358) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 4 513647 19 _ (x:=6977) (y:=6977) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 4 513647 19 _ (x:=8912) (y:=8912) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 4 513647 19 _ (x:=19035) (y:=19035) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 4 513647 19 _ (x:=58079) (y:=58079) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 5 642059 14 _ (x:=6358) (y:=6358) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 5 642059 14 _ (x:=6977) (y:=6977) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 5 642059 14 _ (x:=8912) (y:=8912) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 5 642059 14 _ (x:=19035) (y:=19035) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 5 642059 14 _ (x:=58079) (y:=58079) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 6 770471 9 _ (x:=6358) (y:=6358) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 6 770471 9 _ (x:=6977) (y:=6977) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 6 770471 9 _ (x:=8912) (y:=8912) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 6 770471 9 _ (x:=19035) (y:=19035) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 6 770471 9 _ (x:=58079) (y:=58079) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 7 898883 1 _ (x:=6358) (y:=6358) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 7 898883 1 _ (x:=6977) (y:=6977) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 7 898883 1 _ (x:=8912) (y:=8912) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 7 898883 1 _ (x:=19035) (y:=19035) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 7 898883 1 _ (x:=58079) (y:=58079) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_7 lo hi Crt word phys common ha (wstep 7 ha) us
end
end Koala6978.Band78A1.HelperForbid
