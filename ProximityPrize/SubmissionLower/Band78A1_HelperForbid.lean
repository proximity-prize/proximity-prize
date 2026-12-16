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

def naU : Fin 5 → ℕ := ![11052, 12194, 15454, 33406, 102954]
def hvyU : Fin 5 → ℕ := ![9102, 10046, 12738, 27548, 84908]
def dpU : Fin 5 → ℕ := ![6880, 7580, 9642, 20692, 63150]
abbrev aux1HvyU : ℕ := 7300
abbrev aux1DpU : ℕ := 6270

def IsHeavy (a s : ℕ) : Prop :=
  (2 ≤ a ∧ 15 ≤ s) ∨ (3 ≤ a ∧ 11 ≤ s) ∨ (4 ≤ a ∧ 10 ≤ s) ∨ (5 ≤ a ∧ 8 ≤ s) ∨ (6 ≤ a ∧ 7 ≤ s) ∨ 7 ≤ a

def IsDeep (a s : ℕ) : Prop :=
  (2 ≤ a ∧ 33 ≤ s) ∨ (3 ≤ a ∧ 25 ≤ s) ∨ (4 ≤ a ∧ 19 ≤ s) ∨ (5 ≤ a ∧ 14 ≤ s) ∨ (6 ≤ a ∧ 9 ≤ s) ∨ 7 ≤ a

private def reqF_0_1 : Request := ⟨helperBank 0, helperReserve 0, 1, 1, 128471, 71⟩
private theorem covF_0_1 : Cover (Oct86.Check reqF_0_1 1753 11020) 2599 2404 [2507, 2599] := Oct86.cover (by decide +kernel)
private def reqF_0_2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 256943, 71⟩
private theorem covF_0_2 : Cover (Oct86.Check reqF_0_2 1850 11020) 2599 2404 [2543, 2599] := Oct86.cover (by decide +kernel)
private def reqF_0_3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 385415, 69⟩
private theorem covF_0_3 : Cover (Oct86.Check reqF_0_3 1850 11020) 2599 2404 [2552, 2599] := Oct86.cover (by decide +kernel)
private def reqF_0_4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 513887, 65⟩
private theorem covF_0_4 : Cover (Oct86.Check reqF_0_4 1948 11020) 2599 2404 [2535, 2599] := Oct86.cover (by decide +kernel)
private def reqF_0_5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 642359, 61⟩
private theorem covF_0_5 : Cover (Oct86.Check reqF_0_5 2143 11020) 2599 2404 [2527, 2599] := Oct86.cover (by decide +kernel)
private def reqF_0_6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 770831, 39⟩
private theorem covF_0_6 : Cover (Oct86.Check reqF_0_6 9741 9741) 2599 2404 [2404, 2409, 2430, 2522, 2599] := Oct86.cover (by decide +kernel)
private def reqF_0_7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 899303, 10⟩
private theorem covF_0_7 : Cover (Oct86.Check reqF_0_7 9741 9741) 2599 2404 [2420, 2495, 2599] := Oct86.cover (by decide +kernel)
private def reqF_1_1 : Request := ⟨helperBank 1, helperReserve 1, 1, 1, 128471, 73⟩
private theorem covF_1_1 : Cover (Oct86.Check reqF_1_1 1919 12064) 2599 2404 [2526, 2599] := Oct86.cover (by decide +kernel)
private def reqF_1_2 : Request := ⟨helperBank 1, helperReserve 1, 2, 1, 256943, 73⟩
private theorem covF_1_2 : Cover (Oct86.Check reqF_1_2 2025 12064) 2599 2404 [2561, 2599] := Oct86.cover (by decide +kernel)
private def reqF_1_3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 385415, 69⟩
private theorem covF_1_3 : Cover (Oct86.Check reqF_1_3 2025 12064) 2599 2404 [2540, 2599] := Oct86.cover (by decide +kernel)
private def reqF_1_4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 513887, 67⟩
private theorem covF_1_4 : Cover (Oct86.Check reqF_1_4 2132 12064) 2599 2404 [2553, 2599] := Oct86.cover (by decide +kernel)
private def reqF_1_5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 642359, 63⟩
private theorem covF_1_5 : Cover (Oct86.Check reqF_1_5 2239 12064) 2599 2404 [2545, 2599] := Oct86.cover (by decide +kernel)
private def reqF_1_6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 770831, 40⟩
private theorem covF_1_6 : Cover (Oct86.Check reqF_1_6 10663 10663) 2599 2404 [2404, 2408, 2425, 2498, 2599] := Oct86.cover (by decide +kernel)
private def reqF_1_7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 899303, 10⟩
private theorem covF_1_7 : Cover (Oct86.Check reqF_1_7 10663 10663) 2599 2404 [2414, 2461, 2599] := Oct86.cover (by decide +kernel)
private def reqF_2_1 : Request := ⟨helperBank 2, helperReserve 2, 1, 1, 128471, 75⟩
private theorem covF_2_1 : Cover (Oct86.Check reqF_2_1 2525 15040) 2599 2404 [2553, 2599] := Oct86.cover (by decide +kernel)
private def reqF_2_2 : Request := ⟨helperBank 2, helperReserve 2, 2, 1, 256943, 75⟩
private theorem covF_2_2 : Cover (Oct86.Check reqF_2_2 2658 15040) 2599 2404 [2585, 2599] := Oct86.cover (by decide +kernel)
private def reqF_2_3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 385415, 73⟩
private theorem covF_2_3 : Cover (Oct86.Check reqF_2_3 2658 15040) 2599 2404 [2594, 2599] := Oct86.cover (by decide +kernel)
private def reqF_2_4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 513887, 69⟩
private theorem covF_2_4 : Cover (Oct86.Check reqF_2_4 2791 15040) 2599 2404 [2579, 2599] := Oct86.cover (by decide +kernel)
private def reqF_2_5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 642359, 67⟩
private theorem covF_2_5 : Cover (Oct86.Check reqF_2_5 13293 13293) 2599 2404 [2441, 2598, 2599] := Oct86.cover (by decide +kernel)
private def reqF_2_6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 770831, 48⟩
private theorem covF_2_6 : Cover (Oct86.Check reqF_2_6 13293 13293) 2599 2404 [2465, 2599] := Oct86.cover (by decide +kernel)
private def reqF_2_7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 899303, 15⟩
private theorem covF_2_7 : Cover (Oct86.Check reqF_2_7 13293 13293) 2599 2404 [2439, 2587, 2599] := Oct86.cover (by decide +kernel)
private def reqF_3_1 : Request := ⟨helperBank 3, helperReserve 3, 1, 1, 128471, 73⟩
private theorem covF_3_1 : Cover (Oct86.Check reqF_3_1 4937 32857) 2599 2404 [2491, 2599] := Oct86.cover (by decide +kernel)
private def reqF_3_2 : Request := ⟨helperBank 3, helperReserve 3, 2, 1, 256943, 73⟩
private theorem covF_3_2 : Cover (Oct86.Check reqF_3_2 5227 32857) 2599 2404 [2521, 2599] := Oct86.cover (by decide +kernel)
private def reqF_3_3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 385415, 71⟩
private theorem covF_3_3 : Cover (Oct86.Check reqF_3_3 5517 32857) 2599 2404 [2528, 2599] := Oct86.cover (by decide +kernel)
private def reqF_3_4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 513887, 67⟩
private theorem covF_3_4 : Cover (Oct86.Check reqF_3_4 5517 32857) 2599 2404 [2514, 2599] := Oct86.cover (by decide +kernel)
private def reqF_3_5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 642359, 65⟩
private theorem covF_3_5 : Cover (Oct86.Check reqF_3_5 6098 32857) 2599 2404 [2533, 2599] := Oct86.cover (by decide +kernel)
private def reqF_3_6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 770831, 43⟩
private theorem covF_3_6 : Cover (Oct86.Check reqF_3_6 29042 29042) 2599 2404 [2407, 2422, 2478, 2599] := Oct86.cover (by decide +kernel)
private def reqF_3_7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 899303, 11⟩
private theorem covF_3_7 : Cover (Oct86.Check reqF_3_7 29042 29042) 2599 2404 [2408, 2427, 2498, 2599] := Oct86.cover (by decide +kernel)
private def reqF_4_1 : Request := ⟨helperBank 4, helperReserve 4, 1, 1, 128471, 75⟩
private theorem covF_4_1 : Cover (Oct86.Check reqF_4_1 14663 77174) 2599 2404 [2455, 2599] := Oct86.cover (by decide +kernel)
private def reqF_4_2 : Request := ⟨helperBank 4, helperReserve 4, 2, 1, 256943, 75⟩
private theorem covF_4_2 : Cover (Oct86.Check reqF_4_2 14663 77174) 2599 2404 [2481, 2599] := Oct86.cover (by decide +kernel)
private def reqF_4_3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 385415, 73⟩
private theorem covF_4_3 : Cover (Oct86.Check reqF_4_3 15434 77174) 2599 2404 [2488, 2599] := Oct86.cover (by decide +kernel)
private def reqF_4_4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 513887, 71⟩
private theorem covF_4_4 : Cover (Oct86.Check reqF_4_4 16206 77174) 2599 2404 [2499, 2599] := Oct86.cover (by decide +kernel)
private def reqF_4_5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 642359, 67⟩
private theorem covF_4_5 : Cover (Oct86.Check reqF_4_5 16978 77174) 2599 2404 [2493, 2599] := Oct86.cover (by decide +kernel)
private def reqF_4_6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 770831, 49⟩
private theorem covF_4_6 : Cover (Oct86.Check reqF_4_6 77174 77174) 2599 2404 [2406, 2417, 2456, 2595, 2599] := Oct86.cover (by decide +kernel)
private def reqF_4_7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 899303, 16⟩
private theorem covF_4_7 : Cover (Oct86.Check reqF_4_7 77174 77174) 2599 2404 [2426, 2509, 2599] := Oct86.cover (by decide +kernel)

theorem forbid_a1_k {h : ℕ} (lo : 2404 ≤ h) (hi : h ≤ 2599)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (helperSub Crt word k) G)
    (hjd : 1 ≤ jetDegree G)
    (hwt : 128471 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G ≤ affineCap k := by
  by_contra! hgt
  have hsd : affineCap k + 1 ≤ seedDegree G := hgt
  have hex : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q := by
    fin_cases k
    · exact Oct86.avoid_aux reqF_0_1 (x:=1753) (y:=11020) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_1_1 (x:=1919) (y:=12064) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_2_1 (x:=2525) (y:=15040) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_3_1 (x:=4937) (y:=32857) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_4_1 (x:=14663) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
  obtain ⟨Q, hQ, hnd⟩ := hex
  exact hnd (com.2.2.2 Q hQ)

theorem forbid_helper {h : ℕ} (lo : 2404 ≤ h) (hi : h ≤ 2599)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (helperSub Crt word k) G)
    (ha2 : 2 ≤ jetDegree G) (ha7 : jetDegree G ≤ 7)
    (hwt : jetDegree G * 128472 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < forbidCutoff k (jetDegree G) := by
  by_contra! hge
  have hex : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q := by
    have hcases : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨ jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases hcases with ha | ha | ha | ha | ha | ha <;> fin_cases k
    · exact Oct86.avoid_aux reqF_0_2 (x:=1850) (y:=11020) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_2 (x:=2025) (y:=12064) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_2 (x:=2658) (y:=15040) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_2 (x:=5227) (y:=32857) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_2 (x:=14663) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_3 (x:=1850) (y:=11020) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_3 (x:=2025) (y:=12064) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_3 (x:=2658) (y:=15040) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_3 (x:=5517) (y:=32857) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_3 (x:=15434) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_4 (x:=1948) (y:=11020) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_4 (x:=2132) (y:=12064) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_4 (x:=2791) (y:=15040) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_4 (x:=5517) (y:=32857) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_4 (x:=16206) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_5 (x:=2143) (y:=11020) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_5 (x:=2239) (y:=12064) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_5 (x:=13293) (y:=13293) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_5 (x:=6098) (y:=32857) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_5 (x:=16978) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_6 (x:=9741) (y:=9741) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_6 (x:=10663) (y:=10663) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_6 (x:=13293) (y:=13293) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_6 (x:=29042) (y:=29042) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_6 (x:=77174) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_7 (x:=9741) (y:=9741) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_7 (x:=10663) (y:=10663) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_7 (x:=13293) (y:=13293) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_7 (x:=29042) (y:=29042) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_7 (x:=77174) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
  obtain ⟨Q, hQ, hnd⟩ := hex
  exact hnd (com.2.2.2 Q hQ)

-- Shrunk helper covers (77 virt_tri certs across na, hvy, dp, aux1_hvy, aux1_dp)
private theorem shrink_bank_rect (big small : P1_7.Bank) (r deg wt sd : ℕ) (ends : List ℕ)
    {x y : ℕ} (xy : x ≤ y) (yu : y ≤ small.shape.U) (hc : y ≤ Oct86.side small.shape.U) (hsmallOk : P3_7_1.BankOK small)
    (hm : small.shape.m = big.shape.m) (hB : small.shape.B = big.shape.B)
    (hJeq : small.shape.J = big.shape.J) (hu : small.shape.U ≤ big.shape.U)
    (hJ : small.shape.J < 131071 - 2599) (hU : small.shape.U < K1.p)
    (hres : 2 * r ≤ small.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard small 179545 2404 r)
    (hcov : Cover (Oct86.Check ⟨small, r, deg + 1, 2, wt + 128471, sd + 1⟩ x y) 2599 2404 ends)
    {h : ℕ} (lo : 2404 ≤ h) (hi : h ≤ 2599)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (KoalaRect.rectEvaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179545 h r - 1) (Oct86.auxBox big.shape.U)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179545 h r - 1) (Oct86.auxBox small.shape.U)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179545 h r - 1) (Oct86.auxBox small.shape.U), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179545 h r - 1) (Oct86.auxBox small.shape.U)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179545 h r - 1) (Oct86.auxBox small.shape.U)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hcut : Lower6960.HelperSource.cutoffCount small.shape 179545 h r - 1 =
      Lower6960.HelperSource.cutoffCount big.shape 179545 h r - 1 := by
    simp only [Lower6960.HelperSource.cutoffCount, hm]
  have hsub : KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179545 h r - 1) (Oct86.auxBox small.shape.U) ≤
      KoalaRect.rectEvaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179545 h r - 1) (Oct86.auxBox big.shape.U) := by
    cases hs : small.shape; cases hb : big.shape
    simp only [hs, hb] at hm hB hJeq hu ⊢
    subst hm hB hJeq
    exact Oct86.aux_mono Crt word hu
  have hcom : PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179545 h r - 1) (Oct86.auxBox small.shape.U)) G :=
    ⟨common.1, common.2.1, common.2.2.1, fun Q hQ => common.2.2.2 Q (hsub hQ)⟩
  have hres2 := Oct86.shrunk small r deg wt sd 128471 2404 2599 ends xy yu hc hsmallOk hJ hU (by decide) (by decide) hres hw hcov lo hi Crt word phys (by simpa only [hcut] using hcom) jd wd ud (by omega)
  refine ⟨hcom, ?_, ?_⟩
  · simpa only [hcut] using hres2.1
  · intro Q₁ Q₂ hQ₁ hQ₂ hcop
    exact hres2.2 Q₁ Q₂ (by simpa only [hcut] using hQ₁) (by simpa only [hcut] using hQ₂) hcop

private theorem cov_na_0 : Cover (Oct86.Check ⟨bankAt 0 (naU 0), helperReserve 0, 3, 2, 385414, 2⟩ 7814 7814) 2599 2404 [2404, 2409, 2430, 2522, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_na_1 : Cover (Oct86.Check ⟨bankAt 1 (naU 1), helperReserve 1, 3, 2, 385414, 2⟩ 8622 8622) 2599 2404 [2404, 2409, 2430, 2519, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_na_2 : Cover (Oct86.Check ⟨bankAt 2 (naU 2), helperReserve 2, 3, 2, 385414, 2⟩ 10927 10927) 2599 2404 [2404, 2408, 2424, 2489, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_na_3 : Cover (Oct86.Check ⟨bankAt 3 (naU 3), helperReserve 3, 3, 2, 385414, 2⟩ 23621 23621) 2599 2404 [2404, 2408, 2423, 2479, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_na_4 : Cover (Oct86.Check ⟨bankAt 4 (naU 4), helperReserve 4, 3, 2, 385414, 2⟩ 72798 72798) 2599 2404 [2404, 2408, 2422, 2472, 2599] := Oct86.cover (by decide +kernel)
theorem shr_na (k : Fin 5) {h : ℕ} (lo : 2404 ≤ h) (hi : h ≤ 2599)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (jd : 2 ≤ jetDegree G) (ud : 1 ≤ seedDegree G)
    (wd : 2 * 128472 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (naU 0)) (helperReserve 0) 2 256943 1 _ (x:=7814) (y:=7814) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_0 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (naU 1)) (helperReserve 1) 2 256943 1 _ (x:=8622) (y:=8622) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_1 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (naU 2)) (helperReserve 2) 2 256943 1 _ (x:=10927) (y:=10927) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_2 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (naU 3)) (helperReserve 3) 2 256943 1 _ (x:=23621) (y:=23621) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_3 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (naU 4)) (helperReserve 4) 2 256943 1 _ (x:=72798) (y:=72798) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_4 lo hi Crt word phys common jd wd ud
private theorem cov_hvy_0_2 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 3, 2, 385414, 16⟩ 6436 6436) 2599 2404 [2404, 2409, 2430, 2522, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_3 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 4, 2, 513886, 12⟩ 6436 6436) 2599 2404 [2454, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_4 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 5, 2, 642358, 11⟩ 6436 6436) 2599 2404 [2533, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_5 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 6, 2, 770830, 9⟩ 6436 6436) 2599 2404 [2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_6 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 7, 2, 899302, 8⟩ 6436 6436) 2599 2404 [2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_7 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 8, 2, 1027774, 2⟩ 6436 6436) 2599 2404 [2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_2 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 3, 2, 385414, 16⟩ 7103 7103) 2599 2404 [2404, 2408, 2426, 2502, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_3 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 4, 2, 513886, 12⟩ 7103 7103) 2599 2404 [2454, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_4 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 5, 2, 642358, 11⟩ 7103 7103) 2599 2404 [2531, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_5 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 6, 2, 770830, 9⟩ 7103 7103) 2599 2404 [2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_6 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 7, 2, 899302, 8⟩ 7103 7103) 2599 2404 [2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_7 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 8, 2, 1027774, 2⟩ 7103 7103) 2599 2404 [2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_2 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 3, 2, 385414, 16⟩ 9007 9007) 2599 2404 [2404, 2408, 2424, 2489, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_3 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 4, 2, 513886, 12⟩ 9007 9007) 2599 2404 [2451, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_4 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 5, 2, 642358, 11⟩ 9007 9007) 2599 2404 [2523, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_5 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 6, 2, 770830, 9⟩ 9007 9007) 2599 2404 [2595, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_6 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 7, 2, 899302, 8⟩ 9007 9007) 2599 2404 [2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_7 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 8, 2, 1027774, 2⟩ 9007 9007) 2599 2404 [2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_2 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 3, 2, 385414, 16⟩ 19479 19479) 2599 2404 [2404, 2408, 2423, 2479, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_3 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 4, 2, 513886, 12⟩ 19479 19479) 2599 2404 [2448, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_4 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 5, 2, 642358, 11⟩ 19479 19479) 2599 2404 [2515, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_5 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 6, 2, 770830, 9⟩ 19479 19479) 2599 2404 [2581, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_6 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 7, 2, 899302, 8⟩ 19479 19479) 2599 2404 [2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_7 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 8, 2, 1027774, 2⟩ 19479 19479) 2599 2404 [2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_2 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 3, 2, 385414, 16⟩ 60038 60038) 2599 2404 [2404, 2408, 2422, 2472, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_3 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 4, 2, 513886, 12⟩ 60038 60038) 2599 2404 [2449, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_4 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 5, 2, 642358, 11⟩ 60038 60038) 2599 2404 [2513, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_5 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 6, 2, 770830, 9⟩ 60038 60038) 2599 2404 [2577, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_6 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 7, 2, 899302, 8⟩ 60038 60038) 2599 2404 [2599] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_7 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 8, 2, 1027774, 2⟩ 60038 60038) 2599 2404 [2599] := Oct86.cover (by decide +kernel)
theorem shr_heavy (k : Fin 5) {h : ℕ} (lo : 2404 ≤ h) (hi : h ≤ 2599)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128472 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsHeavy (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128472 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128472 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha <;> fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 2 256943 15 _ (x:=6436) (y:=6436) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 2 256943 15 _ (x:=7103) (y:=7103) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 2 256943 15 _ (x:=9007) (y:=9007) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 2 256943 15 _ (x:=19479) (y:=19479) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 2 256943 15 _ (x:=60038) (y:=60038) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 3 385415 11 _ (x:=6436) (y:=6436) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 3 385415 11 _ (x:=7103) (y:=7103) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 3 385415 11 _ (x:=9007) (y:=9007) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 3 385415 11 _ (x:=19479) (y:=19479) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 3 385415 11 _ (x:=60038) (y:=60038) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 4 513887 10 _ (x:=6436) (y:=6436) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 4 513887 10 _ (x:=7103) (y:=7103) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 4 513887 10 _ (x:=9007) (y:=9007) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 4 513887 10 _ (x:=19479) (y:=19479) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 4 513887 10 _ (x:=60038) (y:=60038) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 5 642359 8 _ (x:=6436) (y:=6436) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 5 642359 8 _ (x:=7103) (y:=7103) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 5 642359 8 _ (x:=9007) (y:=9007) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 5 642359 8 _ (x:=19479) (y:=19479) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 5 642359 8 _ (x:=60038) (y:=60038) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 6 770831 7 _ (x:=6436) (y:=6436) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 6 770831 7 _ (x:=7103) (y:=7103) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 6 770831 7 _ (x:=9007) (y:=9007) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 6 770831 7 _ (x:=19479) (y:=19479) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 6 770831 7 _ (x:=60038) (y:=60038) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 7 899303 1 _ (x:=6436) (y:=6436) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 7 899303 1 _ (x:=7103) (y:=7103) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 7 899303 1 _ (x:=9007) (y:=9007) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 7 899303 1 _ (x:=19479) (y:=19479) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 7 899303 1 _ (x:=60038) (y:=60038) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_7 lo hi Crt word phys common ha (wstep 7 ha) us
private theorem cov_dp_0_2 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 3, 2, 385414, 34⟩ 4864 4864) 2599 2404 [2412, 2451, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_3 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 4, 2, 513886, 26⟩ 4864 4864) 2599 2404 [2404, 2409, 2430, 2522, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_4 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 5, 2, 642358, 20⟩ 4864 4864) 2599 2404 [2422, 2505, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_5 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 6, 2, 770830, 15⟩ 4864 4864) 2599 2404 [2456, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_6 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 7, 2, 899302, 10⟩ 4864 4864) 2599 2404 [2498, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_7 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 8, 2, 1027774, 2⟩ 4864 4864) 2599 2404 [2526, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_2 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 3, 2, 385414, 34⟩ 5359 5359) 2599 2404 [2411, 2445, 2590, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_3 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 4, 2, 513886, 26⟩ 5359 5359) 2599 2404 [2404, 2409, 2430, 2519, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_4 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 5, 2, 642358, 20⟩ 5359 5359) 2599 2404 [2423, 2509, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_5 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 6, 2, 770830, 15⟩ 5359 5359) 2599 2404 [2457, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_6 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 7, 2, 899302, 10⟩ 5359 5359) 2599 2404 [2498, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_7 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 8, 2, 1027774, 2⟩ 5359 5359) 2599 2404 [2526, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_2 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 3, 2, 385414, 34⟩ 6817 6817) 2599 2404 [2412, 2448, 2594, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_3 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 4, 2, 513886, 26⟩ 6817 6817) 2599 2404 [2404, 2408, 2424, 2489, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_4 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 5, 2, 642358, 20⟩ 6817 6817) 2599 2404 [2421, 2494, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_5 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 6, 2, 770830, 15⟩ 6817 6817) 2599 2404 [2452, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_6 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 7, 2, 899302, 10⟩ 6817 6817) 2599 2404 [2491, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_7 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 8, 2, 1027774, 2⟩ 6817 6817) 2599 2404 [2516, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_2 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 3, 2, 385414, 34⟩ 14631 14631) 2599 2404 [2407, 2422, 2478, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_3 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 4, 2, 513886, 26⟩ 14631 14631) 2599 2404 [2404, 2408, 2423, 2479, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_4 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 5, 2, 642358, 20⟩ 14631 14631) 2599 2404 [2422, 2493, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_5 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 6, 2, 770830, 15⟩ 14631 14631) 2599 2404 [2453, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_6 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 7, 2, 899302, 10⟩ 14631 14631) 2599 2404 [2490, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_7 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 8, 2, 1027774, 2⟩ 14631 14631) 2599 2404 [2516, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_2 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 3, 2, 385414, 34⟩ 44653 44653) 2599 2404 [2404, 2408, 2422, 2472, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_3 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 4, 2, 513886, 26⟩ 44653 44653) 2599 2404 [2407, 2421, 2471, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_4 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 5, 2, 642358, 20⟩ 44653 44653) 2599 2404 [2428, 2517, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_5 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 6, 2, 770830, 15⟩ 44653 44653) 2599 2404 [2461, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_6 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 7, 2, 899302, 10⟩ 44653 44653) 2599 2404 [2499, 2599] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_7 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 8, 2, 1027774, 2⟩ 44653 44653) 2599 2404 [2529, 2599] := Oct86.cover (by decide +kernel)
theorem shr_deep (k : Fin 5) {h : ℕ} (lo : 2404 ≤ h) (hi : h ≤ 2599)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128472 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsDeep (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128472 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128472 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha <;> fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 2 256943 33 _ (x:=4864) (y:=4864) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 2 256943 33 _ (x:=5359) (y:=5359) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 2 256943 33 _ (x:=6817) (y:=6817) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 2 256943 33 _ (x:=14631) (y:=14631) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 2 256943 33 _ (x:=44653) (y:=44653) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 3 385415 25 _ (x:=4864) (y:=4864) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 3 385415 25 _ (x:=5359) (y:=5359) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 3 385415 25 _ (x:=6817) (y:=6817) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 3 385415 25 _ (x:=14631) (y:=14631) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 3 385415 25 _ (x:=44653) (y:=44653) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 4 513887 19 _ (x:=4864) (y:=4864) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 4 513887 19 _ (x:=5359) (y:=5359) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 4 513887 19 _ (x:=6817) (y:=6817) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 4 513887 19 _ (x:=14631) (y:=14631) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 4 513887 19 _ (x:=44653) (y:=44653) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 5 642359 14 _ (x:=4864) (y:=4864) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 5 642359 14 _ (x:=5359) (y:=5359) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 5 642359 14 _ (x:=6817) (y:=6817) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 5 642359 14 _ (x:=14631) (y:=14631) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 5 642359 14 _ (x:=44653) (y:=44653) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 6 770831 9 _ (x:=4864) (y:=4864) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 6 770831 9 _ (x:=5359) (y:=5359) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 6 770831 9 _ (x:=6817) (y:=6817) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 6 770831 9 _ (x:=14631) (y:=14631) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 6 770831 9 _ (x:=44653) (y:=44653) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 7 899303 1 _ (x:=4864) (y:=4864) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 7 899303 1 _ (x:=5359) (y:=5359) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 7 899303 1 _ (x:=6817) (y:=6817) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 7 899303 1 _ (x:=14631) (y:=14631) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 7 899303 1 _ (x:=44653) (y:=44653) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_7 lo hi Crt word phys common ha (wstep 7 ha) us
end
end Koala6978.Band78A1.HelperForbid
