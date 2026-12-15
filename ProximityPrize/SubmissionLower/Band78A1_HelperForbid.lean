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
  | 4, 6 => 47
  | 4, 7 => 16
  | _, _ => 0

def naU : Fin 5 → ℕ := ![8772, 12336, 14506, 26536, 81432]
def hvyU : Fin 5 → ℕ := ![7270, 10262, 12102, 21988, 68040]
def dpU : Fin 5 → ℕ := ![5676, 8016, 9400, 16954, 52902]
abbrev aux1HvyU : ℕ := 7270
abbrev aux1DpU : ℕ := 6270

def IsHeavy (a s : ℕ) : Prop :=
  (2 ≤ a ∧ 15 ≤ s) ∨ (3 ≤ a ∧ 11 ≤ s) ∨ (4 ≤ a ∧ 10 ≤ s) ∨ (5 ≤ a ∧ 8 ≤ s) ∨ (6 ≤ a ∧ 7 ≤ s) ∨ 7 ≤ a

def IsDeep (a s : ℕ) : Prop :=
  (2 ≤ a ∧ 33 ≤ s) ∨ (3 ≤ a ∧ 25 ≤ s) ∨ (4 ≤ a ∧ 19 ≤ s) ∨ (5 ≤ a ∧ 14 ≤ s) ∨ (6 ≤ a ∧ 9 ≤ s) ∨ 7 ≤ a

private def reqF_0_1 : Request := ⟨helperBank 0, helperReserve 0, 1, 1, 128531, 71⟩
private theorem covF_0_1 : Cover (Oct86.Check reqF_0_1 1403 7761) 2539 2416 [2538, 2539] := Oct86.cover (by decide +kernel)
private def reqF_0_2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 257063, 71⟩
private theorem covF_0_2 : Cover (Oct86.Check reqF_0_2 1475 7761) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private def reqF_0_3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 385595, 69⟩
private theorem covF_0_3 : Cover (Oct86.Check reqF_0_3 1505 7761) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private def reqF_0_4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 514127, 65⟩
private theorem covF_0_4 : Cover (Oct86.Check reqF_0_4 1583 7761) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private def reqF_0_5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 642659, 61⟩
private theorem covF_0_5 : Cover (Oct86.Check reqF_0_5 7552 7552) 2539 2416 [2443, 2539] := Oct86.cover (by decide +kernel)
private def reqF_0_6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 771191, 39⟩
private theorem covF_0_6 : Cover (Oct86.Check reqF_0_6 7552 7552) 2539 2416 [2452, 2539] := Oct86.cover (by decide +kernel)
private def reqF_0_7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 899723, 10⟩
private theorem covF_0_7 : Cover (Oct86.Check reqF_0_7 7552 7552) 2539 2416 [2460, 2539] := Oct86.cover (by decide +kernel)
private def reqF_1_1 : Request := ⟨helperBank 1, helperReserve 1, 1, 1, 128531, 73⟩
private theorem covF_1_1 : Cover (Oct86.Check reqF_1_1 1960 10985) 2539 2416 [2524, 2539] := Oct86.cover (by decide +kernel)
private def reqF_1_2 : Request := ⟨helperBank 1, helperReserve 1, 2, 1, 257063, 73⟩
private theorem covF_1_2 : Cover (Oct86.Check reqF_1_2 2034 10985) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private def reqF_1_3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 385595, 69⟩
private theorem covF_1_3 : Cover (Oct86.Check reqF_1_3 2064 10985) 2539 2416 [2537, 2539] := Oct86.cover (by decide +kernel)
private def reqF_1_4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 514127, 67⟩
private theorem covF_1_4 : Cover (Oct86.Check reqF_1_4 2175 10985) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private def reqF_1_5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 642659, 63⟩
private theorem covF_1_5 : Cover (Oct86.Check reqF_1_5 10689 10689) 2539 2416 [2422, 2450, 2539] := Oct86.cover (by decide +kernel)
private def reqF_1_6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 771191, 40⟩
private theorem covF_1_6 : Cover (Oct86.Check reqF_1_6 10689 10689) 2539 2416 [2428, 2480, 2539] := Oct86.cover (by decide +kernel)
private def reqF_1_7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 899723, 10⟩
private theorem covF_1_7 : Cover (Oct86.Check reqF_1_7 10689 10689) 2539 2416 [2435, 2514, 2539] := Oct86.cover (by decide +kernel)
private def reqF_2_1 : Request := ⟨helperBank 2, helperReserve 2, 1, 1, 128531, 75⟩
private theorem covF_2_1 : Cover (Oct86.Check reqF_2_1 2164 13144) 2539 2416 [2504, 2539] := Oct86.cover (by decide +kernel)
private def reqF_2_2 : Request := ⟨helperBank 2, helperReserve 2, 2, 1, 257063, 75⟩
private theorem covF_2_2 : Cover (Oct86.Check reqF_2_2 2241 13144) 2539 2416 [2535, 2539] := Oct86.cover (by decide +kernel)
private def reqF_2_3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 385595, 73⟩
private theorem covF_2_3 : Cover (Oct86.Check reqF_2_3 2293 13144) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private def reqF_2_4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 514127, 69⟩
private theorem covF_2_4 : Cover (Oct86.Check reqF_2_4 2379 13144) 2539 2416 [2529, 2539] := Oct86.cover (by decide +kernel)
private def reqF_2_5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 642659, 67⟩
private theorem covF_2_5 : Cover (Oct86.Check reqF_2_5 2583 13144) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private def reqF_2_6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 771191, 48⟩
private theorem covF_2_6 : Cover (Oct86.Check reqF_2_6 12788 12788) 2539 2416 [2441, 2539] := Oct86.cover (by decide +kernel)
private def reqF_2_7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 899723, 15⟩
private theorem covF_2_7 : Cover (Oct86.Check reqF_2_7 12788 12788) 2539 2416 [2442, 2539] := Oct86.cover (by decide +kernel)
private def reqF_3_1 : Request := ⟨helperBank 3, helperReserve 3, 1, 1, 128531, 73⟩
private theorem covF_3_1 : Cover (Oct86.Check reqF_3_1 3920 24189) 2539 2416 [2494, 2539] := Oct86.cover (by decide +kernel)
private def reqF_3_2 : Request := ⟨helperBank 3, helperReserve 3, 2, 1, 257063, 73⟩
private theorem covF_3_2 : Cover (Oct86.Check reqF_3_2 4069 24189) 2539 2416 [2523, 2539] := Oct86.cover (by decide +kernel)
private def reqF_3_3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 385595, 71⟩
private theorem covF_3_3 : Cover (Oct86.Check reqF_3_3 4211 24189) 2539 2416 [2530, 2539] := Oct86.cover (by decide +kernel)
private def reqF_3_4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 514127, 67⟩
private theorem covF_3_4 : Cover (Oct86.Check reqF_3_4 4352 24189) 2539 2416 [2517, 2539] := Oct86.cover (by decide +kernel)
private def reqF_3_5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 642659, 65⟩
private theorem covF_3_5 : Cover (Oct86.Check reqF_3_5 4717 24189) 2539 2416 [2535, 2539] := Oct86.cover (by decide +kernel)
private def reqF_3_6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 771191, 43⟩
private theorem covF_3_6 : Cover (Oct86.Check reqF_3_6 23533 23533) 2539 2416 [2426, 2465, 2539] := Oct86.cover (by decide +kernel)
private def reqF_3_7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 899723, 11⟩
private theorem covF_3_7 : Cover (Oct86.Check reqF_3_7 23533 23533) 2539 2416 [2436, 2511, 2539] := Oct86.cover (by decide +kernel)
private def reqF_4_1 : Request := ⟨helperBank 4, helperReserve 4, 1, 1, 128531, 75⟩
private theorem covF_4_1 : Cover (Oct86.Check reqF_4_1 11742 57000) 2539 2416 [2490, 2539] := Oct86.cover (by decide +kernel)
private def reqF_4_2 : Request := ⟨helperBank 4, helperReserve 4, 2, 1, 257063, 75⟩
private theorem covF_4_2 : Cover (Oct86.Check reqF_4_2 12198 57000) 2539 2416 [2515, 2539] := Oct86.cover (by decide +kernel)
private def reqF_4_3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 385595, 73⟩
private theorem covF_4_3 : Cover (Oct86.Check reqF_4_3 12655 57000) 2539 2416 [2522, 2539] := Oct86.cover (by decide +kernel)
private def reqF_4_4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 514127, 71⟩
private theorem covF_4_4 : Cover (Oct86.Check reqF_4_4 13277 57000) 2539 2416 [2533, 2539] := Oct86.cover (by decide +kernel)
private def reqF_4_5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 642659, 67⟩
private theorem covF_4_5 : Cover (Oct86.Check reqF_4_5 14208 57000) 2539 2416 [2528, 2539] := Oct86.cover (by decide +kernel)
private def reqF_4_6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 771191, 47⟩
private theorem covF_4_6 : Cover (Oct86.Check reqF_4_6 57000 57000) 2539 2416 [2434, 2498, 2539] := Oct86.cover (by decide +kernel)
private def reqF_4_7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 899723, 16⟩
private theorem covF_4_7 : Cover (Oct86.Check reqF_4_7 57000 57000) 2539 2416 [2442, 2533, 2539] := Oct86.cover (by decide +kernel)

theorem forbid_a1_k {h : ℕ} (lo : 2416 ≤ h) (hi : h ≤ 2539)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (helperSub Crt word k) G)
    (hjd : 1 ≤ jetDegree G)
    (hwt : 128531 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G ≤ affineCap k := by
  by_contra! hgt
  have hsd : affineCap k + 1 ≤ seedDegree G := hgt
  have hex : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q := by
    fin_cases k
    · exact Oct86.avoid_aux reqF_0_1 (x:=1403) (y:=7761) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_1_1 (x:=1960) (y:=10985) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_2_1 (x:=2164) (y:=13144) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_3_1 (x:=3920) (y:=24189) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
    · exact Oct86.avoid_aux reqF_4_1 (x:=11742) (y:=57000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_1 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 hjd com.2.1 hwt hsd
  obtain ⟨Q, hQ, hnd⟩ := hex
  exact hnd (com.2.2.2 Q hQ)

theorem forbid_helper {h : ℕ} (lo : 2416 ≤ h) (hi : h ≤ 2539)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (helperSub Crt word k) G)
    (ha2 : 2 ≤ jetDegree G) (ha7 : jetDegree G ≤ 7)
    (hwt : jetDegree G * 128532 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < forbidCutoff k (jetDegree G) := by
  by_contra! hge
  have hex : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q := by
    have hcases : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨ jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases hcases with ha | ha | ha | ha | ha | ha <;> fin_cases k
    · exact Oct86.avoid_aux reqF_0_2 (x:=1475) (y:=7761) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_2 (x:=2034) (y:=10985) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_2 (x:=2241) (y:=13144) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_2 (x:=4069) (y:=24189) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_2 (x:=12198) (y:=57000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_2 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_3 (x:=1505) (y:=7761) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_3 (x:=2064) (y:=10985) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_3 (x:=2293) (y:=13144) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_3 (x:=4211) (y:=24189) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_3 (x:=12655) (y:=57000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_3 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_4 (x:=1583) (y:=7761) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_4 (x:=2175) (y:=10985) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_4 (x:=2379) (y:=13144) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_4 (x:=4352) (y:=24189) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_4 (x:=13277) (y:=57000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_4 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_5 (x:=7552) (y:=7552) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_5 (x:=10689) (y:=10689) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_5 (x:=2583) (y:=13144) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_5 (x:=4717) (y:=24189) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_5 (x:=14208) (y:=57000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_5 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_6 (x:=7552) (y:=7552) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_6 (x:=10689) (y:=10689) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_6 (x:=12788) (y:=12788) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_6 (x:=23533) (y:=23533) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_6 (x:=57000) (y:=57000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_6 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_0_7 (x:=7552) (y:=7552) (by decide) (by decide) (by decide) (helper_bank_ok 0) (by decide) lo hi (Helper5.helper_width 0 lo (by omega)) (Oct86.cert_margin _ covF_0_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_1_7 (x:=10689) (y:=10689) (by decide) (by decide) (by decide) (helper_bank_ok 1) (by decide) lo hi (Helper5.helper_width 1 lo (by omega)) (Oct86.cert_margin _ covF_1_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_2_7 (x:=12788) (y:=12788) (by decide) (by decide) (by decide) (helper_bank_ok 2) (by decide) lo hi (Helper5.helper_width 2 lo (by omega)) (Oct86.cert_margin _ covF_2_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_3_7 (x:=23533) (y:=23533) (by decide) (by decide) (by decide) (helper_bank_ok 3) (by decide) lo hi (Helper5.helper_width 3 lo (by omega)) (Oct86.cert_margin _ covF_3_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact Oct86.avoid_aux reqF_4_7 (x:=57000) (y:=57000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) lo hi (Helper5.helper_width 4 lo (by omega)) (Oct86.cert_margin _ covF_4_7 (by decide) (by decide) lo hi) Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) com.2.1 (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
  obtain ⟨Q, hQ, hnd⟩ := hex
  exact hnd (com.2.2.2 Q hQ)

-- Shrunk helper covers (77 virt_tri certs across na, hvy, dp, aux1_hvy, aux1_dp)
private theorem shrink_bank_rect (big small : P1_7.Bank) (r deg wt sd : ℕ) (ends : List ℕ)
    {x y : ℕ} (xy : x ≤ y) (yu : y ≤ small.shape.U) (hc : y ≤ Oct86.side small.shape.U) (hsmallOk : P3_7_1.BankOK small)
    (hm : small.shape.m = big.shape.m) (hB : small.shape.B = big.shape.B)
    (hJeq : small.shape.J = big.shape.J) (hu : small.shape.U ≤ big.shape.U)
    (hJ : small.shape.J < 131071 - 2539) (hU : small.shape.U < K1.p)
    (hres : 2 * r ≤ small.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard small 179574 2416 r)
    (hcov : Cover (Oct86.Check ⟨small, r, deg + 1, 2, wt + 128531, sd + 1⟩ x y) 2539 2416 ends)
    {h : ℕ} (lo : 2416 ≤ h) (hi : h ≤ 2539)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (KoalaRect.rectEvaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179574 h r - 1) (Oct86.auxBox big.shape.U)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179574 h r - 1) (Oct86.auxBox small.shape.U)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179574 h r - 1) (Oct86.auxBox small.shape.U), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179574 h r - 1) (Oct86.auxBox small.shape.U)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179574 h r - 1) (Oct86.auxBox small.shape.U)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hcut : Lower6960.HelperSource.cutoffCount small.shape 179574 h r - 1 =
      Lower6960.HelperSource.cutoffCount big.shape 179574 h r - 1 := by
    simp only [Lower6960.HelperSource.cutoffCount, hm]
  have hsub : KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179574 h r - 1) (Oct86.auxBox small.shape.U) ≤
      KoalaRect.rectEvaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179574 h r - 1) (Oct86.auxBox big.shape.U) := by
    cases hs : small.shape; cases hb : big.shape
    simp only [hs, hb] at hm hB hJeq hu ⊢
    subst hm hB hJeq
    exact Oct86.aux_mono Crt word hu
  have hcom : PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179574 h r - 1) (Oct86.auxBox small.shape.U)) G :=
    ⟨common.1, common.2.1, common.2.2.1, fun Q hQ => common.2.2.2 Q (hsub hQ)⟩
  have hres2 := Oct86.shrunk small r deg wt sd 128531 2416 2539 ends xy yu hc hsmallOk hJ hU (by decide) (by decide) hres hw hcov lo hi Crt word phys (by simpa only [hcut] using hcom) jd wd ud (by omega)
  refine ⟨hcom, ?_, ?_⟩
  · simpa only [hcut] using hres2.1
  · intro Q₁ Q₂ hQ₁ hQ₂ hcop
    exact hres2.2 Q₁ Q₂ (by simpa only [hcut] using hQ₁) (by simpa only [hcut] using hQ₂) hcop

private theorem cov_na_0 : Cover (Oct86.Check ⟨bankAt 0 (naU 0), helperReserve 0, 3, 2, 385594, 2⟩ 6228 6228) 2539 2416 [2460, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_na_1 : Cover (Oct86.Check ⟨bankAt 1 (naU 1), helperReserve 1, 3, 2, 385594, 2⟩ 8758 8758) 2539 2416 [2450, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_na_2 : Cover (Oct86.Check ⟨bankAt 2 (naU 2), helperReserve 2, 3, 2, 385594, 2⟩ 10299 10299) 2539 2416 [2443, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_na_3 : Cover (Oct86.Check ⟨bankAt 3 (naU 3), helperReserve 3, 3, 2, 385594, 2⟩ 18840 18840) 2539 2416 [2436, 2511, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_na_4 : Cover (Oct86.Check ⟨bankAt 4 (naU 4), helperReserve 4, 3, 2, 385594, 2⟩ 51000 51000) 2539 2416 [2434, 2499, 2539] := Oct86.cover (by decide +kernel)
theorem shr_na (k : Fin 5) {h : ℕ} (lo : 2416 ≤ h) (hi : h ≤ 2539)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (jd : 2 ≤ jetDegree G) (ud : 1 ≤ seedDegree G)
    (wd : 2 * 128532 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (Oct86.auxBox (naU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (naU 0)) (helperReserve 0) 2 257063 1 _ (x:=6228) (y:=6228) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_0 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (naU 1)) (helperReserve 1) 2 257063 1 _ (x:=8758) (y:=8758) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_1 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (naU 2)) (helperReserve 2) 2 257063 1 _ (x:=10299) (y:=10299) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_2 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (naU 3)) (helperReserve 3) 2 257063 1 _ (x:=18840) (y:=18840) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_3 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (naU 4)) (helperReserve 4) 2 257063 1 _ (x:=51000) (y:=51000) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_4 lo hi Crt word phys common jd wd ud
private theorem cov_hvy_0_2 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 3, 2, 385594, 16⟩ 5161 5161) 2539 2416 [2461, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_3 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 4, 2, 514126, 12⟩ 5161 5161) 2539 2416 [2511, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_4 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 5, 2, 642658, 11⟩ 5161 5161) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_5 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 6, 2, 771190, 9⟩ 5161 5161) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_6 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 7, 2, 899722, 8⟩ 5161 5161) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_0_7 : Cover (Oct86.Check ⟨bankAt 0 (hvyU 0), helperReserve 0, 8, 2, 1028254, 2⟩ 5161 5161) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_2 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 3, 2, 385594, 16⟩ 7286 7286) 2539 2416 [2451, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_3 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 4, 2, 514126, 12⟩ 7286 7286) 2539 2416 [2497, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_4 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 5, 2, 642658, 11⟩ 7286 7286) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_5 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 6, 2, 771190, 9⟩ 7286 7286) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_6 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 7, 2, 899722, 8⟩ 7286 7286) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_1_7 : Cover (Oct86.Check ⟨bankAt 1 (hvyU 1), helperReserve 1, 8, 2, 1028254, 2⟩ 7286 7286) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_2 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 3, 2, 385594, 16⟩ 8592 8592) 2539 2416 [2444, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_3 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 4, 2, 514126, 12⟩ 8592 8592) 2539 2416 [2491, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_4 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 5, 2, 642658, 11⟩ 8592 8592) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_5 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 6, 2, 771190, 9⟩ 8592 8592) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_6 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 7, 2, 899722, 8⟩ 8592 8592) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_2_7 : Cover (Oct86.Check ⟨bankAt 2 (hvyU 2), helperReserve 2, 8, 2, 1028254, 2⟩ 8592 8592) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_2 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 3, 2, 385594, 16⟩ 15611 15611) 2539 2416 [2437, 2516, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_3 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 4, 2, 514126, 12⟩ 15611 15611) 2539 2416 [2481, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_4 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 5, 2, 642658, 11⟩ 15611 15611) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_5 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 6, 2, 771190, 9⟩ 15611 15611) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_6 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 7, 2, 899722, 8⟩ 15611 15611) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_3_7 : Cover (Oct86.Check ⟨bankAt 3 (hvyU 3), helperReserve 3, 8, 2, 1028254, 2⟩ 15611 15611) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_2 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 3, 2, 385594, 16⟩ 44300 44300) 2539 2416 [2442, 2534, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_3 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 4, 2, 514126, 12⟩ 44300 44300) 2539 2416 [2485, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_4 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 5, 2, 642658, 11⟩ 44300 44300) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_5 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 6, 2, 771190, 9⟩ 44300 44300) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_6 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 7, 2, 899722, 8⟩ 44300 44300) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_hvy_4_7 : Cover (Oct86.Check ⟨bankAt 4 (hvyU 4), helperReserve 4, 8, 2, 1028254, 2⟩ 44300 44300) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
theorem shr_heavy (k : Fin 5) {h : ℕ} (lo : 2416 ≤ h) (hi : h ≤ 2539)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128532 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsHeavy (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (Oct86.auxBox (hvyU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128532 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128532 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha <;> fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 2 257063 15 _ (x:=5161) (y:=5161) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 2 257063 15 _ (x:=7286) (y:=7286) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 2 257063 15 _ (x:=8592) (y:=8592) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 2 257063 15 _ (x:=15611) (y:=15611) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 2 257063 15 _ (x:=44300) (y:=44300) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 3 385595 11 _ (x:=5161) (y:=5161) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 3 385595 11 _ (x:=7286) (y:=7286) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 3 385595 11 _ (x:=8592) (y:=8592) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 3 385595 11 _ (x:=15611) (y:=15611) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 3 385595 11 _ (x:=44300) (y:=44300) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 4 514127 10 _ (x:=5161) (y:=5161) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 4 514127 10 _ (x:=7286) (y:=7286) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 4 514127 10 _ (x:=8592) (y:=8592) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 4 514127 10 _ (x:=15611) (y:=15611) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 4 514127 10 _ (x:=44300) (y:=44300) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 5 642659 8 _ (x:=5161) (y:=5161) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 5 642659 8 _ (x:=7286) (y:=7286) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 5 642659 8 _ (x:=8592) (y:=8592) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 5 642659 8 _ (x:=15611) (y:=15611) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 5 642659 8 _ (x:=44300) (y:=44300) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 6 771191 7 _ (x:=5161) (y:=5161) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 6 771191 7 _ (x:=7286) (y:=7286) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 6 771191 7 _ (x:=8592) (y:=8592) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 6 771191 7 _ (x:=15611) (y:=15611) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 6 771191 7 _ (x:=44300) (y:=44300) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 7 899723 1 _ (x:=5161) (y:=5161) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 7 899723 1 _ (x:=7286) (y:=7286) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 7 899723 1 _ (x:=8592) (y:=8592) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 7 899723 1 _ (x:=15611) (y:=15611) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 7 899723 1 _ (x:=44300) (y:=44300) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_7 lo hi Crt word phys common ha (wstep 7 ha) us
private theorem cov_dp_0_2 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 3, 2, 385594, 34⟩ 4029 4029) 2539 2416 [2482, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_3 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 4, 2, 514126, 26⟩ 4029 4029) 2539 2416 [2477, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_4 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 5, 2, 642658, 20⟩ 4029 4029) 2539 2416 [2497, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_5 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 6, 2, 771190, 15⟩ 4029 4029) 2539 2416 [2534, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_6 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 7, 2, 899722, 10⟩ 4029 4029) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_0_7 : Cover (Oct86.Check ⟨bankAt 0 (dpU 0), helperReserve 0, 8, 2, 1028254, 2⟩ 4029 4029) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_2 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 3, 2, 385594, 34⟩ 5691 5691) 2539 2416 [2468, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_3 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 4, 2, 514126, 26⟩ 5691 5691) 2539 2416 [2466, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_4 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 5, 2, 642658, 20⟩ 5691 5691) 2539 2416 [2486, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_5 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 6, 2, 771190, 15⟩ 5691 5691) 2539 2416 [2520, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_6 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 7, 2, 899722, 10⟩ 5691 5691) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_1_7 : Cover (Oct86.Check ⟨bankAt 1 (dpU 1), helperReserve 1, 8, 2, 1028254, 2⟩ 5691 5691) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_2 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 3, 2, 385594, 34⟩ 6674 6674) 2539 2416 [2455, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_3 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 4, 2, 514126, 26⟩ 6674 6674) 2539 2416 [2458, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_4 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 5, 2, 642658, 20⟩ 6674 6674) 2539 2416 [2481, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_5 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 6, 2, 771190, 15⟩ 6674 6674) 2539 2416 [2516, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_6 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 7, 2, 899722, 10⟩ 6674 6674) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_2_7 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 8, 2, 1028254, 2⟩ 6674 6674) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_2 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 3, 2, 385594, 34⟩ 12037 12037) 2539 2416 [2449, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_3 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 4, 2, 514126, 26⟩ 12037 12037) 2539 2416 [2450, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_4 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 5, 2, 642658, 20⟩ 12037 12037) 2539 2416 [2470, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_5 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 6, 2, 771190, 15⟩ 12037 12037) 2539 2416 [2503, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_6 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 7, 2, 899722, 10⟩ 12037 12037) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_3_7 : Cover (Oct86.Check ⟨bankAt 3 (dpU 3), helperReserve 3, 8, 2, 1028254, 2⟩ 12037 12037) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_2 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 3, 2, 385594, 34⟩ 36000 36000) 2539 2416 [2460, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_3 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 4, 2, 514126, 26⟩ 36000 36000) 2539 2416 [2465, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_4 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 5, 2, 642658, 20⟩ 36000 36000) 2539 2416 [2488, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_5 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 6, 2, 771190, 15⟩ 36000 36000) 2539 2416 [2521, 2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_6 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 7, 2, 899722, 10⟩ 36000 36000) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
private theorem cov_dp_4_7 : Cover (Oct86.Check ⟨bankAt 4 (dpU 4), helperReserve 4, 8, 2, 1028254, 2⟩ 36000 36000) 2539 2416 [2539] := Oct86.cover (by decide +kernel)
theorem shr_deep (k : Fin 5) {h : ℕ} (lo : 2416 ≤ h) (hi : h ≤ 2539)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128532 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsDeep (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (Oct86.auxBox (dpU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128532 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128532 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha <;> fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 2 257063 33 _ (x:=4029) (y:=4029) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 2 257063 33 _ (x:=5691) (y:=5691) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 2 257063 33 _ (x:=6674) (y:=6674) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 2 257063 33 _ (x:=12037) (y:=12037) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 2 257063 33 _ (x:=36000) (y:=36000) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 3 385595 25 _ (x:=4029) (y:=4029) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 3 385595 25 _ (x:=5691) (y:=5691) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 3 385595 25 _ (x:=6674) (y:=6674) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 3 385595 25 _ (x:=12037) (y:=12037) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 3 385595 25 _ (x:=36000) (y:=36000) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 4 514127 19 _ (x:=4029) (y:=4029) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 4 514127 19 _ (x:=5691) (y:=5691) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 4 514127 19 _ (x:=6674) (y:=6674) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 4 514127 19 _ (x:=12037) (y:=12037) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 4 514127 19 _ (x:=36000) (y:=36000) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 5 642659 14 _ (x:=4029) (y:=4029) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 5 642659 14 _ (x:=5691) (y:=5691) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 5 642659 14 _ (x:=6674) (y:=6674) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 5 642659 14 _ (x:=12037) (y:=12037) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 5 642659 14 _ (x:=36000) (y:=36000) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 6 771191 9 _ (x:=4029) (y:=4029) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 6 771191 9 _ (x:=5691) (y:=5691) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 6 771191 9 _ (x:=6674) (y:=6674) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 6 771191 9 _ (x:=12037) (y:=12037) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 6 771191 9 _ (x:=36000) (y:=36000) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 7 899723 1 _ (x:=4029) (y:=4029) (by decide) (by decide) (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 7 899723 1 _ (x:=5691) (y:=5691) (by decide) (by decide) (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 7 899723 1 _ (x:=6674) (y:=6674) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 7 899723 1 _ (x:=12037) (y:=12037) (by decide) (by decide) (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 7 899723 1 _ (x:=36000) (y:=36000) (by decide) (by decide) (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_7 lo hi Crt word phys common ha (wstep 7 ha) us
end
end Koala6978.Band78A1.HelperForbid
