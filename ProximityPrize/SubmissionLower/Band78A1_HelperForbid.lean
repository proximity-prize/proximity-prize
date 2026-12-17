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
  | 0 => 74
  | 1 => 74
  | 2 => 74
  | 3 => 74
  | 4 => 73
  | _ => 0

def forbidCutoff (k : Fin 5) (a : ℕ) : ℕ :=
  match k.val, a with
  | 0, 1 => 75
  | 0, 2 => 75
  | 0, 3 => 73
  | 0, 4 => 69
  | 0, 5 => 67
  | 0, 6 => 62
  | 0, 7 => 29
  | 1, 1 => 75
  | 1, 2 => 75
  | 1, 3 => 73
  | 1, 4 => 69
  | 1, 5 => 67
  | 1, 6 => 62
  | 1, 7 => 29
  | 2, 1 => 75
  | 2, 2 => 75
  | 2, 3 => 73
  | 2, 4 => 69
  | 2, 5 => 67
  | 2, 6 => 62
  | 2, 7 => 29
  | 3, 1 => 75
  | 3, 2 => 75
  | 3, 3 => 73
  | 3, 4 => 69
  | 3, 5 => 67
  | 3, 6 => 61
  | 3, 7 => 29
  | 4, 1 => 74
  | 4, 2 => 73
  | 4, 3 => 71
  | 4, 4 => 69
  | 4, 5 => 65
  | 4, 6 => 60
  | 4, 7 => 20
  | _, _ => 0

def naU : Fin 5 → ℕ := ![16922, 18678, 23646, 50378, 149180]
def hvyU : Fin 5 → ℕ := ![14126, 15584, 19740, 42086, 124698]
def dpU : Fin 5 → ℕ := ![10714, 11814, 14978, 31988, 94992]
abbrev aux1HvyU : ℕ := 7300
abbrev aux1DpU : ℕ := 6270

def IsHeavy (a s : ℕ) : Prop :=
  (2 ≤ a ∧ 15 ≤ s) ∨ (3 ≤ a ∧ 11 ≤ s) ∨ (4 ≤ a ∧ 10 ≤ s) ∨ (5 ≤ a ∧ 8 ≤ s) ∨ (6 ≤ a ∧ 7 ≤ s) ∨ 7 ≤ a

def IsDeep (a s : ℕ) : Prop :=
  (2 ≤ a ∧ 33 ≤ s) ∨ (3 ≤ a ∧ 25 ≤ s) ∨ (4 ≤ a ∧ 19 ≤ s) ∨ (5 ≤ a ∧ 14 ≤ s) ∨ (6 ≤ a ∧ 9 ≤ s) ∨ 7 ≤ a

private def reqF_0_1 : Request := ⟨helperBank 0, helperReserve 0, 1, 1, 245800, 75⟩
private theorem covF_0_1 : Cover (Oct86.Check reqF_0_1 2050 17846) 2703 2401 [2405, 2429, 2542, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_0_2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 256735, 75⟩
private theorem covF_0_2 : Cover (Oct86.Check reqF_0_2 2050 17846) 2703 2401 [2410, 2458, 2687, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_0_3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 385103, 73⟩
private theorem covF_0_3 : Cover (Oct86.Check reqF_0_3 2208 17846) 2703 2401 [2419, 2509, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_0_4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 513471, 69⟩
private theorem covF_0_4 : Cover (Oct86.Check reqF_0_4 2208 17846) 2703 2401 [2403, 2417, 2483, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_0_5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 641839, 67⟩
private theorem covF_0_5 : Cover (Oct86.Check reqF_0_5 2365 17846) 2703 2401 [2422, 2528, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_0_6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 770207, 62⟩
private theorem covF_0_6 : Cover (Oct86.Check reqF_0_6 2681 17846) 2703 2401 [2402, 2411, 2454, 2658, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_0_7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 898575, 29⟩
private theorem covF_0_7 : Cover (Oct86.Check reqF_0_7 15773 15773) 2703 2401 [2401, 2406, 2430, 2544, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_1_1 : Request := ⟨helperBank 1, helperReserve 1, 1, 1, 245800, 75⟩
private theorem covF_1_1 : Cover (Oct86.Check reqF_1_1 2398 19382) 2703 2401 [2405, 2428, 2534, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_1_2 : Request := ⟨helperBank 1, helperReserve 1, 2, 1, 256735, 75⟩
private theorem covF_1_2 : Cover (Oct86.Check reqF_1_2 2398 19382) 2703 2401 [2412, 2468, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_1_3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 385103, 73⟩
private theorem covF_1_3 : Cover (Oct86.Check reqF_1_3 2398 19382) 2703 2401 [2420, 2514, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_1_4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 513471, 69⟩
private theorem covF_1_4 : Cover (Oct86.Check reqF_1_4 2398 19382) 2703 2401 [2404, 2423, 2511, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_1_5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 641839, 67⟩
private theorem covF_1_5 : Cover (Oct86.Check reqF_1_5 2569 19382) 2703 2401 [2424, 2536, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_1_6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 770207, 62⟩
private theorem covF_1_6 : Cover (Oct86.Check reqF_1_6 3083 19382) 2703 2401 [2404, 2423, 2511, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_1_7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 898575, 29⟩
private theorem covF_1_7 : Cover (Oct86.Check reqF_1_7 17131 17131) 2703 2401 [2401, 2406, 2429, 2536, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_2_1 : Request := ⟨helperBank 2, helperReserve 2, 1, 1, 245800, 75⟩
private theorem covF_2_1 : Cover (Oct86.Check reqF_2_1 2859 24886) 2703 2401 [2405, 2427, 2524, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_2_2 : Request := ⟨helperBank 2, helperReserve 2, 2, 1, 256735, 75⟩
private theorem covF_2_2 : Cover (Oct86.Check reqF_2_2 2859 24886) 2703 2401 [2410, 2454, 2650, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_2_3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 385103, 73⟩
private theorem covF_2_3 : Cover (Oct86.Check reqF_2_3 3079 24886) 2703 2401 [2418, 2498, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_2_4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 513471, 69⟩
private theorem covF_2_4 : Cover (Oct86.Check reqF_2_4 3079 24886) 2703 2401 [2403, 2416, 2474, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_2_5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 641839, 67⟩
private theorem covF_2_5 : Cover (Oct86.Check reqF_2_5 3299 24886) 2703 2401 [2421, 2515, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_2_6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 770207, 62⟩
private theorem covF_2_6 : Cover (Oct86.Check reqF_2_6 3959 24886) 2703 2401 [2402, 2411, 2451, 2628, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_2_7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 898575, 29⟩
private theorem covF_2_7 : Cover (Oct86.Check reqF_2_7 21996 21996) 2703 2401 [2401, 2406, 2428, 2525, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_3_1 : Request := ⟨helperBank 3, helperReserve 3, 1, 1, 245800, 75⟩
private theorem covF_3_1 : Cover (Oct86.Check reqF_3_1 6461 52216) 2703 2401 [2408, 2441, 2574, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_3_2 : Request := ⟨helperBank 3, helperReserve 3, 2, 1, 256735, 75⟩
private theorem covF_3_2 : Cover (Oct86.Check reqF_3_2 6461 52216) 2703 2401 [2413, 2466, 2684, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_3_3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 385103, 73⟩
private theorem covF_3_3 : Cover (Oct86.Check reqF_3_3 6461 52216) 2703 2401 [2420, 2502, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_3_4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 513471, 69⟩
private theorem covF_3_4 : Cover (Oct86.Check reqF_3_4 6922 52216) 2703 2401 [2406, 2431, 2533, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_3_5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 641839, 67⟩
private theorem covF_3_5 : Cover (Oct86.Check reqF_3_5 7384 52216) 2703 2401 [2423, 2518, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_3_6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 770207, 61⟩
private theorem covF_3_6 : Cover (Oct86.Check reqF_3_6 8307 52216) 2703 2401 [2404, 2421, 2490, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_3_7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 898575, 29⟩
private theorem covF_3_7 : Cover (Oct86.Check reqF_3_7 46152 46152) 2703 2401 [2401, 2405, 2422, 2491, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_4_1 : Request := ⟨helperBank 4, helperReserve 4, 1, 1, 245800, 74⟩
private theorem covF_4_1 : Cover (Oct86.Check reqF_4_1 20300 145000) 2703 2401 [2402, 2409, 2436, 2541, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_4_2 : Request := ⟨helperBank 4, helperReserve 4, 2, 1, 256735, 73⟩
private theorem covF_4_2 : Cover (Oct86.Check reqF_4_2 20300 145000) 2703 2401 [2405, 2424, 2499, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_4_3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 385103, 71⟩
private theorem covF_4_3 : Cover (Oct86.Check reqF_4_3 21750 145000) 2703 2401 [2411, 2454, 2622, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_4_4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 513471, 69⟩
private theorem covF_4_4 : Cover (Oct86.Check reqF_4_4 21750 145000) 2703 2401 [2422, 2509, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_4_5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 641839, 65⟩
private theorem covF_4_5 : Cover (Oct86.Check reqF_4_5 23200 145000) 2703 2401 [2415, 2474, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_4_6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 770207, 60⟩
private theorem covF_4_6 : Cover (Oct86.Check reqF_4_6 29000 145000) 2703 2401 [2401, 2405, 2421, 2483, 2695, 2703] := Oct86.cover (by decide +kernel)
private def reqF_4_7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 898575, 20⟩
private theorem covF_4_7 : Cover (Oct86.Check reqF_4_7 145000 145000) 2703 2401 [2403, 2414, 2457, 2625, 2695, 2703] := Oct86.cover (by decide +kernel)


theorem forbid_a1_k {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 2703)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (helperSub Crt word k) G)
    (hjd : 1 ≤ jetDegree G)
    (hwt : 128367 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G ≤ affineCap k := by
  by_contra! hgt
  have hwt := Helper5.weight115 hi Crt word (Helper5.helper_rect_nonzero k Crt word lo hi) com M
  have hsd : affineCap k + 1 ≤ seedDegree G := hgt
  have hex : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q := by
    fin_cases k
    · exact Oct86.avoid_aux reqF_0_1 (x:=2050) (y:=17846) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_1_1 (x:=2398) (y:=19382) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_2_1 (x:=2859) (y:=24886) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_3_1 (x:=6461) (y:=52216) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_4_1 (x:=20300) (y:=145000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
  obtain ⟨Q, hQ, hnd⟩ := hex
  exact hnd (com.2.2.2 Q hQ)

theorem forbid_helper {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 2703)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (helperSub Crt word k) G)
    (ha2 : 2 ≤ jetDegree G) (ha7 : jetDegree G ≤ 7)
    (hwt : jetDegree G * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < forbidCutoff k (jetDegree G) := by
  by_contra! hge
  have hex : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q := by
    have hcases : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨ jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases hcases with ha | ha | ha | ha | ha | ha <;> fin_cases k
    · exact Oct86.avoid_aux reqF_0_2 (x:=2050) (y:=17846) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_2 (x:=2398) (y:=19382) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_2 (x:=2859) (y:=24886) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_2 (x:=6461) (y:=52216) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_2 (x:=20300) (y:=145000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_3 (x:=2208) (y:=17846) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_3 (x:=2398) (y:=19382) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_3 (x:=3079) (y:=24886) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_3 (x:=6461) (y:=52216) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_3 (x:=21750) (y:=145000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_4 (x:=2208) (y:=17846) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_4 (x:=2398) (y:=19382) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_4 (x:=3079) (y:=24886) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_4 (x:=6922) (y:=52216) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_4 (x:=21750) (y:=145000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_5 (x:=2365) (y:=17846) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_5 (x:=2569) (y:=19382) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_5 (x:=3299) (y:=24886) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_5 (x:=7384) (y:=52216) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_5 (x:=23200) (y:=145000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_6 (x:=2681) (y:=17846) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_6 (x:=3083) (y:=19382) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_6 (x:=3959) (y:=24886) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_6 (x:=8307) (y:=52216) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_6 (x:=29000) (y:=145000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_7 (x:=15773) (y:=15773) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_7 (x:=17131) (y:=17131) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_7 (x:=21996) (y:=21996) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_7 (x:=46152) (y:=46152) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_7 (x:=145000) (y:=145000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
  obtain ⟨Q, hQ, hnd⟩ := hex
  exact hnd (com.2.2.2 Q hQ)

-- Shrunk helper covers (77 virt_tri certs across na, hvy, dp, aux1_hvy, aux1_dp)
private theorem shrink_bank_rect (big small : P1_7.Bank) (r deg wt sd : ℕ) (ends : List ℕ)
    {x y : ℕ} (xy : x ≤ y) (yu : y ≤ small.shape.U) (hc : y ≤ Oct86.side small.shape.U) (hsmallOk : P3_7_1.BankOK small)
    (hm : small.shape.m = big.shape.m) (hB : small.shape.B = big.shape.B)
    (hJeq : small.shape.J = big.shape.J) (hu : small.shape.U ≤ big.shape.U)
    (hJ : small.shape.J < 131071 - 2703) (hU : small.shape.U < K1.p)
    (hres : 2 * r ≤ small.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard small 179497 2401 r)
    (hcov : Cover (Oct86.Check ⟨small, r, deg + 1, 2, wt + 245800, sd + 1⟩ x y) 2703 2401 ends)
    {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 2703)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (KoalaRect.rectEvaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179497 h r - 1) (Oct86.auxBox big.shape.U)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179497 h r - 1) (Oct86.auxBox small.shape.U)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179497 h r - 1) (Oct86.auxBox small.shape.U), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179497 h r - 1) (Oct86.auxBox small.shape.U)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179497 h r - 1) (Oct86.auxBox small.shape.U)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hcut : Lower6960.HelperSource.cutoffCount small.shape 179497 h r - 1 =
      Lower6960.HelperSource.cutoffCount big.shape 179497 h r - 1 := by
    simp only [Lower6960.HelperSource.cutoffCount, hm]
  have hsub : KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179497 h r - 1) (Oct86.auxBox small.shape.U) ≤
      KoalaRect.rectEvaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179497 h r - 1) (Oct86.auxBox big.shape.U) := by
    cases hs : small.shape; cases hb : big.shape
    simp only [hs, hb] at hm hB hJeq hu ⊢
    subst hm hB hJeq
    exact Oct86.aux_mono Crt word hu
  have hcom : PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179497 h r - 1) (Oct86.auxBox small.shape.U)) G :=
    ⟨common.1, common.2.1, common.2.2.1, fun Q hQ => common.2.2.2 Q (hsub hQ)⟩
  have hres2 := Oct86.shrunk small r deg wt sd 245800 2401 2703 ends xy yu hc hsmallOk hJ hU (by decide) (by decide) hres hw hcov lo hi Crt word phys (by simpa only [hcut] using hcom) jd wd ud (Helper5.weight115 hi Crt word)
  refine ⟨hcom, ?_, ?_⟩
  · simpa only [hcut] using hres2.1
  · intro Q₁ Q₂ hQ₁ hQ₂ hcop
    exact hres2.2 Q₁ Q₂ (by simpa only [hcut] using hQ₁) (by simpa only [hcut] using hQ₂) hcop

private theorem cov_na_0 : Cover (Oct86.Check ⟨bankAt 0 (naU 0), helperReserve 0, 3, 2, 502535, 2⟩ 11965 11965) 2703 2401 [2401, 2406, 2429, 2536, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_na_1 : Cover (Oct86.Check ⟨bankAt 1 (naU 1), helperReserve 1, 3, 2, 502535, 2⟩ 13207 13207) 2703 2401 [2401, 2406, 2429, 2534, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_na_2 : Cover (Oct86.Check ⟨bankAt 2 (naU 2), helperReserve 2, 3, 2, 502535, 2⟩ 16720 16720) 2703 2401 [2401, 2406, 2427, 2519, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_na_3 : Cover (Oct86.Check ⟨bankAt 3 (naU 3), helperReserve 3, 3, 2, 502535, 2⟩ 35622 35622) 2703 2401 [2401, 2405, 2421, 2486, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_na_4 : Cover (Oct86.Check ⟨bankAt 4 (naU 4), helperReserve 4, 3, 2, 502535, 2⟩ 105485 105485) 2703 2401 [2401, 2405, 2420, 2478, 2695, 2703] := Oct86.cover (by decide +kernel)
theorem shr_na (k : Fin 5) {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 2703)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (jd : 2 ≤ jetDegree G) (ud : 1 ≤ seedDegree G)
    (wd : 2 * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (naU 0)) (helperReserve 0) 2 256735 1 _ (x:=11965) (y:=11965) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_0 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (naU 1)) (helperReserve 1) 2 256735 1 _ (x:=13207) (y:=13207) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_1 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (naU 2)) (helperReserve 2) 2 256735 1 _ (x:=16720) (y:=16720) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_2 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (naU 3)) (helperReserve 3) 2 256735 1 _ (x:=35622) (y:=35622) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_3 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (naU 4)) (helperReserve 4) 2 256735 1 _ (x:=105485) (y:=105485) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_4 lo hi Crt word phys common jd wd ud
private theorem cov_hvy_0_2 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 3, 2, 502535, 16⟩ 9988 9988) 2703 2401 [2401, 2406, 2429, 2537, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_3 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 4, 2, 630903, 12⟩ 9988 9988) 2703 2401 [2467, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_4 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 5, 2, 759271, 11⟩ 9988 9988) 2703 2401 [2557, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_5 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 6, 2, 887639, 9⟩ 9988 9988) 2703 2401 [2649, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_6 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 7, 2, 1016007, 8⟩ 9988 9988) 2703 2401 [2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_7 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 8, 2, 1144375, 2⟩ 9988 9988) 2703 2401 [2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_2 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 3, 2, 502535, 16⟩ 11019 11019) 2703 2401 [2401, 2406, 2429, 2534, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_3 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 4, 2, 630903, 12⟩ 11019 11019) 2703 2401 [2465, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_4 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 5, 2, 759271, 11⟩ 11019 11019) 2703 2401 [2553, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_5 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 6, 2, 887639, 9⟩ 11019 11019) 2703 2401 [2642, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_6 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 7, 2, 1016007, 8⟩ 11019 11019) 2703 2401 [2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_7 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 8, 2, 1144375, 2⟩ 11019 11019) 2703 2401 [2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_2 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 3, 2, 502535, 16⟩ 13958 13958) 2703 2401 [2401, 2406, 2427, 2519, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_3 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 4, 2, 630903, 12⟩ 13958 13958) 2703 2401 [2462, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_4 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 5, 2, 759271, 11⟩ 13958 13958) 2703 2401 [2546, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_5 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 6, 2, 887639, 9⟩ 13958 13958) 2703 2401 [2631, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_6 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 7, 2, 1016007, 8⟩ 13958 13958) 2703 2401 [2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_7 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 8, 2, 1144375, 2⟩ 13958 13958) 2703 2401 [2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_2 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 3, 2, 502535, 16⟩ 29759 29759) 2703 2401 [2401, 2405, 2421, 2486, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_3 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 4, 2, 630903, 12⟩ 29759 29759) 2703 2401 [2456, 2687, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_4 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 5, 2, 759271, 11⟩ 29759 29759) 2703 2401 [2532, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_5 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 6, 2, 887639, 9⟩ 29759 29759) 2703 2401 [2609, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_6 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 7, 2, 1016007, 8⟩ 29759 29759) 2703 2401 [2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_7 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 8, 2, 1144375, 2⟩ 29759 29759) 2703 2401 [2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_2 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 3, 2, 502535, 16⟩ 88173 88173) 2703 2401 [2401, 2405, 2420, 2478, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_3 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 4, 2, 630903, 12⟩ 88173 88173) 2703 2401 [2452, 2656, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_4 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 5, 2, 759271, 11⟩ 88173 88173) 2703 2401 [2523, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_5 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 6, 2, 887639, 9⟩ 88173 88173) 2703 2401 [2595, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_6 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 7, 2, 1016007, 8⟩ 88173 88173) 2703 2401 [2677, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_7 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 8, 2, 1144375, 2⟩ 88173 88173) 2703 2401 [2695, 2703] := Oct86.cover (by decide +kernel)
theorem shr_heavy (k : Fin 5) {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 2703)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsHeavy (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128368 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha <;> fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 2 256735 15 _ (x:=9988) (y:=9988) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 2 256735 15 _ (x:=11019) (y:=11019) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 2 256735 15 _ (x:=13958) (y:=13958) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 2 256735 15 _ (x:=29759) (y:=29759) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 2 256735 15 _ (x:=88173) (y:=88173) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 3 385103 11 _ (x:=9988) (y:=9988) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 3 385103 11 _ (x:=11019) (y:=11019) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 3 385103 11 _ (x:=13958) (y:=13958) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 3 385103 11 _ (x:=29759) (y:=29759) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 3 385103 11 _ (x:=88173) (y:=88173) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 4 513471 10 _ (x:=9988) (y:=9988) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 4 513471 10 _ (x:=11019) (y:=11019) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 4 513471 10 _ (x:=13958) (y:=13958) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 4 513471 10 _ (x:=29759) (y:=29759) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 4 513471 10 _ (x:=88173) (y:=88173) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 5 641839 8 _ (x:=9988) (y:=9988) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 5 641839 8 _ (x:=11019) (y:=11019) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 5 641839 8 _ (x:=13958) (y:=13958) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 5 641839 8 _ (x:=29759) (y:=29759) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 5 641839 8 _ (x:=88173) (y:=88173) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 6 770207 7 _ (x:=9988) (y:=9988) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 6 770207 7 _ (x:=11019) (y:=11019) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 6 770207 7 _ (x:=13958) (y:=13958) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 6 770207 7 _ (x:=29759) (y:=29759) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 6 770207 7 _ (x:=88173) (y:=88173) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 7 898575 1 _ (x:=9988) (y:=9988) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 7 898575 1 _ (x:=11019) (y:=11019) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 7 898575 1 _ (x:=13958) (y:=13958) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 7 898575 1 _ (x:=29759) (y:=29759) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 7 898575 1 _ (x:=88173) (y:=88173) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_7 lo hi Crt word phys common ha (wstep 7 ha) us
private theorem cov_dp_0_2 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 3, 2, 502535, 34⟩ 7575 7575) 2703 2401 [2401, 2406, 2429, 2537, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_3 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 4, 2, 630903, 26⟩ 7575 7575) 2703 2401 [2421, 2519, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_4 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 5, 2, 759271, 20⟩ 7575 7575) 2703 2401 [2461, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_5 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 6, 2, 887639, 15⟩ 7575 7575) 2703 2401 [2517, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_6 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 7, 2, 1016007, 10⟩ 7575 7575) 2703 2401 [2581, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_7 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 8, 2, 1144375, 2⟩ 7575 7575) 2703 2401 [2638, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_2 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 3, 2, 502535, 34⟩ 8353 8353) 2703 2401 [2401, 2406, 2429, 2534, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_3 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 4, 2, 630903, 26⟩ 8353 8353) 2703 2401 [2420, 2512, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_4 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 5, 2, 759271, 20⟩ 8353 8353) 2703 2401 [2460, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_5 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 6, 2, 887639, 15⟩ 8353 8353) 2703 2401 [2514, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_6 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 7, 2, 1016007, 10⟩ 8353 8353) 2703 2401 [2576, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_7 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 8, 2, 1144375, 2⟩ 8353 8353) 2703 2401 [2631, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_2 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 3, 2, 502535, 34⟩ 10590 10590) 2703 2401 [2401, 2406, 2427, 2519, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_3 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 4, 2, 630903, 26⟩ 10590 10590) 2703 2401 [2419, 2503, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_4 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 5, 2, 759271, 20⟩ 10590 10590) 2703 2401 [2457, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_5 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 6, 2, 887639, 15⟩ 10590 10590) 2703 2401 [2509, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_6 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 7, 2, 1016007, 10⟩ 10590 10590) 2703 2401 [2568, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_7 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 8, 2, 1144375, 2⟩ 10590 10590) 2703 2401 [2620, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_2 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 3, 2, 502535, 34⟩ 22618 22618) 2703 2401 [2401, 2405, 2421, 2486, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_3 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 4, 2, 630903, 26⟩ 22618 22618) 2703 2401 [2416, 2481, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_4 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 5, 2, 759271, 20⟩ 22618 22618) 2703 2401 [2450, 2656, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_5 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 6, 2, 887639, 15⟩ 22618 22618) 2703 2401 [2496, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_6 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 7, 2, 1016007, 10⟩ 22618 22618) 2703 2401 [2549, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_7 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 8, 2, 1144375, 2⟩ 22618 22618) 2703 2401 [2595, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_2 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 3, 2, 502535, 34⟩ 67168 67168) 2703 2401 [2401, 2405, 2420, 2478, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_3 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 4, 2, 630903, 26⟩ 67168 67168) 2703 2401 [2412, 2458, 2636, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_4 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 5, 2, 759271, 20⟩ 67168 67168) 2703 2401 [2441, 2601, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_5 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 6, 2, 887639, 15⟩ 67168 67168) 2703 2401 [2482, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_6 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 7, 2, 1016007, 10⟩ 67168 67168) 2703 2401 [2530, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_7 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 8, 2, 1144375, 2⟩ 67168 67168) 2703 2401 [2570, 2695, 2703] := Oct86.cover (by decide +kernel)
theorem shr_deep (k : Fin 5) {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 2703)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsDeep (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128368 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha <;> fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 2 256735 33 _ (x:=7575) (y:=7575) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 2 256735 33 _ (x:=8353) (y:=8353) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 2 256735 33 _ (x:=10590) (y:=10590) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 2 256735 33 _ (x:=22618) (y:=22618) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 2 256735 33 _ (x:=67168) (y:=67168) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 3 385103 25 _ (x:=7575) (y:=7575) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 3 385103 25 _ (x:=8353) (y:=8353) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 3 385103 25 _ (x:=10590) (y:=10590) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 3 385103 25 _ (x:=22618) (y:=22618) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 3 385103 25 _ (x:=67168) (y:=67168) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 4 513471 19 _ (x:=7575) (y:=7575) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 4 513471 19 _ (x:=8353) (y:=8353) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 4 513471 19 _ (x:=10590) (y:=10590) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 4 513471 19 _ (x:=22618) (y:=22618) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 4 513471 19 _ (x:=67168) (y:=67168) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 5 641839 14 _ (x:=7575) (y:=7575) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 5 641839 14 _ (x:=8353) (y:=8353) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 5 641839 14 _ (x:=10590) (y:=10590) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 5 641839 14 _ (x:=22618) (y:=22618) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 5 641839 14 _ (x:=67168) (y:=67168) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 6 770207 9 _ (x:=7575) (y:=7575) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 6 770207 9 _ (x:=8353) (y:=8353) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 6 770207 9 _ (x:=10590) (y:=10590) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 6 770207 9 _ (x:=22618) (y:=22618) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 6 770207 9 _ (x:=67168) (y:=67168) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 7 898575 1 _ (x:=7575) (y:=7575) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 7 898575 1 _ (x:=8353) (y:=8353) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 7 898575 1 _ (x:=10590) (y:=10590) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 7 898575 1 _ (x:=22618) (y:=22618) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 7 898575 1 _ (x:=67168) (y:=67168) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_7 lo hi Crt word phys common ha (wstep 7 ha) us
end
end Koala6978.Band78A1.HelperForbid
