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

private def reqF_0_1 : Request := ⟨helperBank 0, helperReserve 0, 1, 1, 128555, 71⟩
private theorem covF_0_1 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_0_1 1182) 1182) 2500 2399 [2417, 2497, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_0_2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 257111, 71⟩
private theorem covF_0_2 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_0_2 1182) 1182) 2500 2399 [2442, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_0_3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 385667, 69⟩
private theorem covF_0_3 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_0_3 1182) 1182) 2500 2399 [2443, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_0_4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 514223, 65⟩
private theorem covF_0_4 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_0_4 1182) 1182) 2500 2399 [2420, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_0_5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 642779, 61⟩
private theorem covF_0_5 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq reqF_0_5)) 2500 2399 [2483, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private def reqF_0_6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 771335, 39⟩
private theorem covF_0_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq reqF_0_6)) 2500 2399 [2461, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private def reqF_0_7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 899891, 10⟩
private theorem covF_0_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq reqF_0_7)) 2500 2399 [2434, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private def reqF_1_1 : Request := ⟨helperBank 1, helperReserve 1, 1, 1, 128555, 73⟩
private theorem covF_1_1 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_1_1 1672) 1672) 2500 2399 [2420, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_1_2 : Request := ⟨helperBank 1, helperReserve 1, 2, 1, 257111, 73⟩
private theorem covF_1_2 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_1_2 1505) 1505) 2500 2399 [2416, 2487, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_1_3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 385667, 69⟩
private theorem covF_1_3 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_1_3 1672) 1672) 2500 2399 [2422, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_1_4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 514223, 67⟩
private theorem covF_1_4 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_1_4 1672) 1672) 2500 2399 [2426, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_1_5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 642779, 63⟩
private theorem covF_1_5 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq reqF_1_5)) 2500 2399 [2462, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private def reqF_1_6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 771335, 40⟩
private theorem covF_1_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq reqF_1_6)) 2500 2399 [2439, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private def reqF_1_7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 899891, 10⟩
private theorem covF_1_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq reqF_1_7)) 2500 2399 [2413, 2472, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private def reqF_2_1 : Request := ⟨helperBank 2, helperReserve 2, 1, 1, 128555, 75⟩
private theorem covF_2_1 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_2_1 1801) 1801) 2500 2399 [2410, 2456, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_2_2 : Request := ⟨helperBank 2, helperReserve 2, 2, 1, 257111, 75⟩
private theorem covF_2_2 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_2_2 1801) 1801) 2500 2399 [2431, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_2_3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 385667, 73⟩
private theorem covF_2_3 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_2_3 1801) 1801) 2500 2399 [2432, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_2_4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 514223, 69⟩
private theorem covF_2_4 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_2_4 1801) 1801) 2500 2399 [2413, 2471, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_2_5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 642779, 67⟩
private theorem covF_2_5 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_2_5 1801) 1801) 2500 2399 [2417, 2490, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_2_6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 771335, 48⟩
private theorem covF_2_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq reqF_2_6)) 2500 2399 [2460, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private def reqF_2_7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 899891, 15⟩
private theorem covF_2_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq reqF_2_7)) 2500 2399 [2429, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private def reqF_3_1 : Request := ⟨helperBank 3, helperReserve 3, 1, 1, 128555, 73⟩
private theorem covF_3_1 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_3_1 3314) 3314) 2500 2399 [2411, 2456, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_3_2 : Request := ⟨helperBank 3, helperReserve 3, 2, 1, 257111, 73⟩
private theorem covF_3_2 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_3_2 3314) 3314) 2500 2399 [2431, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_3_3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 385667, 71⟩
private theorem covF_3_3 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_3_3 3314) 3314) 2500 2399 [2432, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_3_4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 514223, 67⟩
private theorem covF_3_4 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_3_4 3314) 3314) 2500 2399 [2414, 2470, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_3_5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 642779, 65⟩
private theorem covF_3_5 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_3_5 3314) 3314) 2500 2399 [2418, 2488, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_3_6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 771335, 43⟩
private theorem covF_3_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq reqF_3_6)) 2500 2399 [2441, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private def reqF_3_7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 899891, 11⟩
private theorem covF_3_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq reqF_3_7)) 2500 2399 [2422, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private def reqF_4_1 : Request := ⟨helperBank 4, helperReserve 4, 1, 1, 128555, 75⟩
private theorem covF_4_1 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_4_1 11036) 11036) 2500 2399 [2401, 2411, 2444, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_4_2 : Request := ⟨helperBank 4, helperReserve 4, 2, 1, 257111, 75⟩
private theorem covF_4_2 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_4_2 9933) 9933) 2500 2399 [2409, 2446, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_4_3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 385667, 73⟩
private theorem covF_4_3 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_4_3 9933) 9933) 2500 2399 [2410, 2450, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_4_4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 514223, 71⟩
private theorem covF_4_4 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_4_4 9933) 9933) 2500 2399 [2411, 2455, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_4_5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 642779, 67⟩
private theorem covF_4_5 : Cover (Research6969.PhysicalWindowA.Rectangle 179594 (subRectReq reqF_4_5 11036) 11036) 2500 2399 [2418, 2485, 2500] := Research6969.PhysicalWindowA.Compact.rectangleCover (by decide +kernel)
private def reqF_4_6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 771335, 47⟩
private theorem covF_4_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq reqF_4_6)) 2500 2399 [2431, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private def reqF_4_7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 899891, 16⟩
private theorem covF_4_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq reqF_4_7)) 2500 2399 [2413, 2463, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)

theorem forbid_a1_k {h : ℕ} (lo : 2399 ≤ h) (hi : h ≤ 2500)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (helperSub Crt word k) G)
    (hjd : 1 ≤ jetDegree G)
    (hwt : 128555 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G ≤ affineCap k := by
  by_contra! hgt
  have hsd : affineCap k + 1 ≤ seedDegree G := hgt
  have hex : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q := by
    fin_cases k
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_0_1 1182 2399 2500 _ (by decide) (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_0_1 lo hi Crt word M com.1 com.2.1 com.2.2.1 hjd hwt hsd
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_1_1 1672 2399 2500 _ (by decide) (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_1_1 lo hi Crt word M com.1 com.2.1 com.2.2.1 hjd hwt hsd
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_2_1 1801 2399 2500 _ (by decide) (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_2_1 lo hi Crt word M com.1 com.2.1 com.2.2.1 hjd hwt hsd
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_3_1 3314 2399 2500 _ (by decide) (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_3_1 lo hi Crt word M com.1 com.2.1 com.2.2.1 hjd hwt hsd
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_4_1 11036 2399 2500 _ (by decide) (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_4_1 lo hi Crt word M com.1 com.2.1 com.2.2.1 hjd hwt hsd
  obtain ⟨Q, hQ, hnd⟩ := hex
  exact hnd (com.2.2.2 Q hQ)

theorem forbid_helper {h : ℕ} (lo : 2399 ≤ h) (hi : h ≤ 2500)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (helperSub Crt word k) G)
    (ha2 : 2 ≤ jetDegree G) (ha7 : jetDegree G ≤ 7)
    (hwt : jetDegree G * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < forbidCutoff k (jetDegree G) := by
  by_contra! hge
  have hex : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q := by
    have hcases : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨ jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases hcases with ha | ha | ha | ha | ha | ha <;> fin_cases k
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_0_2 1182 2399 2500 _ (by decide) (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_0_2 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_1_2 1505 2399 2500 _ (by decide) (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_1_2 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_2_2 1801 2399 2500 _ (by decide) (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_2_2 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_3_2 3314 2399 2500 _ (by decide) (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_3_2 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_4_2 9933 2399 2500 _ (by decide) (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_4_2 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_0_3 1182 2399 2500 _ (by decide) (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_0_3 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_1_3 1672 2399 2500 _ (by decide) (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_1_3 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_2_3 1801 2399 2500 _ (by decide) (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_2_3 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_3_3 3314 2399 2500 _ (by decide) (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_3_3 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_4_3 9933 2399 2500 _ (by decide) (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_4_3 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_0_4 1182 2399 2500 _ (by decide) (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_0_4 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_1_4 1672 2399 2500 _ (by decide) (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_1_4 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_2_4 1801 2399 2500 _ (by decide) (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_2_4 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_3_4 3314 2399 2500 _ (by decide) (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_3_4 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_4_4 9933 2399 2500 _ (by decide) (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_4_4 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover (A := 179594) reqF_0_5 2399 2500 _ (by decide) (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_0_5 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover (A := 179594) reqF_1_5 2399 2500 _ (by decide) (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_1_5 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_2_5 1801 2399 2500 _ (by decide) (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_2_5 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_3_5 3314 2399 2500 _ (by decide) (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_3_5 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_subrect_cover (A := 179594) reqF_4_5 11036 2399 2500 _ (by decide) (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_4_5 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover (A := 179594) reqF_0_6 2399 2500 _ (by decide) (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_0_6 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover (A := 179594) reqF_1_6 2399 2500 _ (by decide) (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_1_6 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover (A := 179594) reqF_2_6 2399 2500 _ (by decide) (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_2_6 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover (A := 179594) reqF_3_6 2399 2500 _ (by decide) (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_3_6 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover (A := 179594) reqF_4_6 2399 2500 _ (by decide) (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_4_6 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover (A := 179594) reqF_0_7 2399 2500 _ (by decide) (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_0_7 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover (A := 179594) reqF_1_7 2399 2500 _ (by decide) (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_1_7 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover (A := 179594) reqF_2_7 2399 2500 _ (by decide) (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_2_7 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover (A := 179594) reqF_3_7 2399 2500 _ (by decide) (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_3_7 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
    · exact rect_avoiding_of_virt_tri_cover (A := 179594) reqF_4_7 2399 2500 _ (by decide) (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covF_4_7 lo hi Crt word M com.1 com.2.1 com.2.2.1 (by rw [ha]; decide) (by rw [ha] at hwt; exact hwt) (by rw [ha] at hge; exact hge)
  obtain ⟨Q, hQ, hnd⟩ := hex
  exact hnd (com.2.2.2 Q hQ)

-- Shrunk helper covers (77 virt_tri certs across na, hvy, dp, aux1_hvy, aux1_dp)
private theorem shrink_bank_rect (big small : P1_7.Bank) (r deg wt sd : ℕ) (ends : List ℕ)
    (hUeven : small.shape.U % 2 = 0) (hsmallOk : P3_7_1.BankOK small)
    (hm : small.shape.m = big.shape.m) (hB : small.shape.B = big.shape.B)
    (hJeq : small.shape.J = big.shape.J) (hu : small.shape.U ≤ big.shape.U)
    (hJ : small.shape.J < 131071 - 2500) (hU : small.shape.U < K1.p)
    (hres : 2 * r ≤ small.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard small 179594 2399 r)
    (hcov : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨small, r, deg + 1, 2, wt + 128555, sd + 1⟩)) 2500 2399 ends)
    {h : ℕ} (lo : 2399 ≤ h) (hi : h ≤ 2500)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (KoalaRect.rectEvaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179594 h r - 1) (squareBox big.shape.U)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179594 h r - 1) (squareBox small.shape.U)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179594 h r - 1) (squareBox small.shape.U), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179594 h r - 1) (squareBox small.shape.U)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179594 h r - 1) (squareBox small.shape.U)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hcut : Lower6960.HelperSource.cutoffCount small.shape 179594 h r - 1 =
      Lower6960.HelperSource.cutoffCount big.shape 179594 h r - 1 := by
    simp only [Lower6960.HelperSource.cutoffCount, hm]
  have hsub : KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179594 h r - 1) (squareBox small.shape.U) ≤
      KoalaRect.rectEvaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179594 h r - 1) (squareBox big.shape.U) := by
    cases hs : small.shape; cases hb : big.shape
    simp only [hs, hb] at hm hB hJeq hu ⊢
    subst hm hB hJeq
    exact rectEvaluated_square_mono Crt word hu
  have hcom : PrefixRows.Common (KoalaRect.rectEvaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179594 h r - 1) (squareBox small.shape.U)) G :=
    ⟨common.1, common.2.1, common.2.2.1, fun Q hQ => common.2.2.2 Q (hsub hQ)⟩
  have hres2 := rect_shrunk_of_virt_tri_cover (A := 179594) small r deg wt sd 128555 2399 2500 ends hUeven hsmallOk hJ hU (by decide) (by decide) hres hw hcov lo hi Crt word phys (by simpa only [hcut] using hcom) jd wd ud (by omega)
  refine ⟨hcom, ?_, ?_⟩
  · simpa only [hcut] using hres2.1
  · intro Q₁ Q₂ hQ₁ hQ₂ hcop
    exact hres2.2 Q₁ Q₂ (by simpa only [hcut] using hQ₁) (by simpa only [hcut] using hQ₂) hcop

private theorem cov_na_0 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 0 (naU 0), helperReserve 0, 3, 2, 385666, 2⟩)) 2500 2399 [2410, 2460, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_na_1 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 1 (naU 1), helperReserve 1, 3, 2, 385666, 2⟩)) 2500 2399 [2406, 2437, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_na_2 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 2 (naU 2), helperReserve 2, 3, 2, 385666, 2⟩)) 2500 2399 [2406, 2436, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_na_3 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 3 (naU 3), helperReserve 3, 3, 2, 385666, 2⟩)) 2500 2399 [2402, 2416, 2465, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_na_4 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 4 (naU 4), helperReserve 4, 3, 2, 385666, 2⟩)) 2500 2399 [2400, 2407, 2430, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
theorem shr_na (k : Fin 5) {h : ℕ} (lo : 2399 ≤ h) (hi : h ≤ 2500)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (jd : 2 ≤ jetDegree G) (ud : 1 ≤ seedDegree G)
    (wd : 2 * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (squareBox (naU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (squareBox (naU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (squareBox (naU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h) (squareBox (naU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (naU 0)) (helperReserve 0) 2 257111 1 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_0 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (naU 1)) (helperReserve 1) 2 257111 1 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_1 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (naU 2)) (helperReserve 2) 2 257111 1 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_2 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (naU 3)) (helperReserve 3) 2 257111 1 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_3 lo hi Crt word phys common jd wd ud
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (naU 4)) (helperReserve 4) 2 257111 1 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_na_4 lo hi Crt word phys common jd wd ud
private theorem cov_hvy_0_2 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 0 (hvyU 0), helperReserve 0, 3, 2, 385666, 16⟩)) 2500 2399 [2410, 2460, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_0_3 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 0 (hvyU 0), helperReserve 0, 4, 2, 514222, 12⟩)) 2500 2399 [2451, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_0_4 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 0 (hvyU 0), helperReserve 0, 5, 2, 642778, 11⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_0_5 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 0 (hvyU 0), helperReserve 0, 6, 2, 771334, 9⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_0_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 0 (hvyU 0), helperReserve 0, 7, 2, 899890, 8⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_0_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 0 (hvyU 0), helperReserve 0, 8, 2, 1028446, 2⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_1_2 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 1 (hvyU 1), helperReserve 1, 3, 2, 385666, 16⟩)) 2500 2399 [2407, 2441, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_1_3 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 1 (hvyU 1), helperReserve 1, 4, 2, 514222, 12⟩)) 2500 2399 [2445, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_1_4 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 1 (hvyU 1), helperReserve 1, 5, 2, 642778, 11⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_1_5 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 1 (hvyU 1), helperReserve 1, 6, 2, 771334, 9⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_1_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 1 (hvyU 1), helperReserve 1, 7, 2, 899890, 8⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_1_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 1 (hvyU 1), helperReserve 1, 8, 2, 1028446, 2⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_2_2 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 2 (hvyU 2), helperReserve 2, 3, 2, 385666, 16⟩)) 2500 2399 [2406, 2436, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_2_3 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 2 (hvyU 2), helperReserve 2, 4, 2, 514222, 12⟩)) 2500 2399 [2446, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_2_4 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 2 (hvyU 2), helperReserve 2, 5, 2, 642778, 11⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_2_5 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 2 (hvyU 2), helperReserve 2, 6, 2, 771334, 9⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_2_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 2 (hvyU 2), helperReserve 2, 7, 2, 899890, 8⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_2_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 2 (hvyU 2), helperReserve 2, 8, 2, 1028446, 2⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_3_2 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 3 (hvyU 3), helperReserve 3, 3, 2, 385666, 16⟩)) 2500 2399 [2402, 2416, 2465, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_3_3 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 3 (hvyU 3), helperReserve 3, 4, 2, 514222, 12⟩)) 2500 2399 [2439, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_3_4 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 3 (hvyU 3), helperReserve 3, 5, 2, 642778, 11⟩)) 2500 2399 [2499, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_3_5 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 3 (hvyU 3), helperReserve 3, 6, 2, 771334, 9⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_3_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 3 (hvyU 3), helperReserve 3, 7, 2, 899890, 8⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_3_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 3 (hvyU 3), helperReserve 3, 8, 2, 1028446, 2⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_4_2 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 4 (hvyU 4), helperReserve 4, 3, 2, 385666, 16⟩)) 2500 2399 [2400, 2407, 2430, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_4_3 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 4 (hvyU 4), helperReserve 4, 4, 2, 514222, 12⟩)) 2500 2399 [2435, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_4_4 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 4 (hvyU 4), helperReserve 4, 5, 2, 642778, 11⟩)) 2500 2399 [2489, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_4_5 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 4 (hvyU 4), helperReserve 4, 6, 2, 771334, 9⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_4_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 4 (hvyU 4), helperReserve 4, 7, 2, 899890, 8⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_hvy_4_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 4 (hvyU 4), helperReserve 4, 8, 2, 1028446, 2⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
theorem shr_heavy (k : Fin 5) {h : ℕ} (lo : 2399 ≤ h) (hi : h ≤ 2500)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsHeavy (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (squareBox (hvyU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (squareBox (hvyU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (squareBox (hvyU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (hvyU k)).shape (helperCutoff k h) (squareBox (hvyU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128556 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha <;> fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 2 257111 15 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 2 257111 15 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 2 257111 15 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 2 257111 15 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 2 257111 15 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 3 385667 11 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 3 385667 11 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 3 385667 11 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 3 385667 11 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 3 385667 11 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 4 514223 10 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 4 514223 10 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 4 514223 10 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 4 514223 10 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 4 514223 10 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 5 642779 8 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 5 642779 8 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 5 642779 8 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 5 642779 8 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 5 642779 8 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 6 771335 7 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 6 771335 7 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 6 771335 7 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 6 771335 7 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 6 771335 7 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (hvyU 0)) (helperReserve 0) 7 899891 1 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_0_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (hvyU 1)) (helperReserve 1) 7 899891 1 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_1_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (hvyU 2)) (helperReserve 2) 7 899891 1 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_2_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (hvyU 3)) (helperReserve 3) 7 899891 1 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_3_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (hvyU 4)) (helperReserve 4) 7 899891 1 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_hvy_4_7 lo hi Crt word phys common ha (wstep 7 ha) us
private theorem cov_dp_0_2 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 0 (dpU 0), helperReserve 0, 3, 2, 385666, 34⟩)) 2500 2399 [2426, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_0_3 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 0 (dpU 0), helperReserve 0, 4, 2, 514222, 26⟩)) 2500 2399 [2410, 2460, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_0_4 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 0 (dpU 0), helperReserve 0, 5, 2, 642778, 20⟩)) 2500 2399 [2420, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_0_5 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 0 (dpU 0), helperReserve 0, 6, 2, 771334, 15⟩)) 2500 2399 [2446, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_0_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 0 (dpU 0), helperReserve 0, 7, 2, 899890, 10⟩)) 2500 2399 [2479, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_0_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 0 (dpU 0), helperReserve 0, 8, 2, 1028446, 2⟩)) 2500 2399 [2497, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_1_2 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 1 (dpU 1), helperReserve 1, 3, 2, 385666, 34⟩)) 2500 2399 [2418, 2496, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_1_3 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 1 (dpU 1), helperReserve 1, 4, 2, 514222, 26⟩)) 2500 2399 [2407, 2441, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_1_4 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 1 (dpU 1), helperReserve 1, 5, 2, 642778, 20⟩)) 2500 2399 [2418, 2496, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_1_5 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 1 (dpU 1), helperReserve 1, 6, 2, 771334, 15⟩)) 2500 2399 [2443, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_1_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 1 (dpU 1), helperReserve 1, 7, 2, 899890, 10⟩)) 2500 2399 [2474, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_1_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 1 (dpU 1), helperReserve 1, 8, 2, 1028446, 2⟩)) 2500 2399 [2492, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_2_2 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 2 (dpU 2), helperReserve 2, 3, 2, 385666, 34⟩)) 2500 2399 [2413, 2470, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_2_3 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 2 (dpU 2), helperReserve 2, 4, 2, 514222, 26⟩)) 2500 2399 [2406, 2436, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_2_4 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 2 (dpU 2), helperReserve 2, 5, 2, 642778, 20⟩)) 2500 2399 [2420, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_2_5 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 2 (dpU 2), helperReserve 2, 6, 2, 771334, 15⟩)) 2500 2399 [2447, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_2_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 2 (dpU 2), helperReserve 2, 7, 2, 899890, 10⟩)) 2500 2399 [2481, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_2_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 2 (dpU 2), helperReserve 2, 8, 2, 1028446, 2⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_3_2 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 3 (dpU 3), helperReserve 3, 3, 2, 385666, 34⟩)) 2500 2399 [2410, 2452, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_3_3 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 3 (dpU 3), helperReserve 3, 4, 2, 514222, 26⟩)) 2500 2399 [2402, 2416, 2465, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_3_4 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 3 (dpU 3), helperReserve 3, 5, 2, 642778, 20⟩)) 2500 2399 [2414, 2470, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_3_5 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 3 (dpU 3), helperReserve 3, 6, 2, 771334, 15⟩)) 2500 2399 [2439, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_3_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 3 (dpU 3), helperReserve 3, 7, 2, 899890, 10⟩)) 2500 2399 [2470, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_3_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 3 (dpU 3), helperReserve 3, 8, 2, 1028446, 2⟩)) 2500 2399 [2489, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_4_2 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 4 (dpU 4), helperReserve 4, 3, 2, 385666, 34⟩)) 2500 2399 [2405, 2428, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_4_3 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 4 (dpU 4), helperReserve 4, 4, 2, 514222, 26⟩)) 2500 2399 [2400, 2407, 2430, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_4_4 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 4 (dpU 4), helperReserve 4, 5, 2, 642778, 20⟩)) 2500 2399 [2413, 2463, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_4_5 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 4 (dpU 4), helperReserve 4, 6, 2, 771334, 15⟩)) 2500 2399 [2437, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_4_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 4 (dpU 4), helperReserve 4, 7, 2, 899890, 10⟩)) 2500 2399 [2465, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_dp_4_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨bankAt 4 (dpU 4), helperReserve 4, 8, 2, 1028446, 2⟩)) 2500 2399 [2483, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
theorem shr_deep (k : Fin 5) {h : ℕ} (lo : 2399 ≤ h) (hi : h ≤ 2500)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word k) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsDeep (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (squareBox (dpU k))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (squareBox (dpU k)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (squareBox (dpU k))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt k (dpU k)).shape (helperCutoff k h) (squareBox (dpU k))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128556 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha <;> fin_cases k
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 2 257111 33 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 2 257111 33 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 2 257111 33 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 2 257111 33 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 2 257111 33 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 3 385667 25 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 3 385667 25 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 3 385667 25 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 3 385667 25 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 3 385667 25 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 4 514223 19 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 4 514223 19 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 4 514223 19 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 4 514223 19 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 4 514223 19 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 5 642779 14 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 5 642779 14 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 5 642779 14 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 5 642779 14 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 5 642779 14 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 6 771335 9 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 6 771335 9 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 6 771335 9 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 6 771335 9 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 6 771335 9 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect (helperBank 0) (bankAt 0 (dpU 0)) (helperReserve 0) 7 899891 1 _ (by decide) (bankAt_ok 0 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_0_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 1) (bankAt 1 (dpU 1)) (helperReserve 1) 7 899891 1 _ (by decide) (bankAt_ok 1 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_1_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 2) (bankAt 2 (dpU 2)) (helperReserve 2) 7 899891 1 _ (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_2_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 3) (bankAt 3 (dpU 3)) (helperReserve 3) 7 899891 1 _ (by decide) (bankAt_ok 3 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_3_7 lo hi Crt word phys common ha (wstep 7 ha) us
  · exact shrink_bank_rect (helperBank 4) (bankAt 4 (dpU 4)) (helperReserve 4) 7 899891 1 _ (by decide) (bankAt_ok 4 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_dp_4_7 lo hi Crt word phys common ha (wstep 7 ha) us
private theorem cov_aux1_hvy_2 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨auxBank1At aux1HvyU, aux1Reserve, 3, 2, 385666, 16⟩)) 2500 2399 [2410, 2460, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_aux1_hvy_3 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨auxBank1At aux1HvyU, aux1Reserve, 4, 2, 514222, 12⟩)) 2500 2399 [2451, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_aux1_hvy_4 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨auxBank1At aux1HvyU, aux1Reserve, 5, 2, 642778, 11⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_aux1_hvy_5 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨auxBank1At aux1HvyU, aux1Reserve, 6, 2, 771334, 9⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_aux1_hvy_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨auxBank1At aux1HvyU, aux1Reserve, 7, 2, 899890, 8⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_aux1_hvy_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨auxBank1At aux1HvyU, aux1Reserve, 8, 2, 1028446, 2⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
theorem shr_aux1_hvy {h : ℕ} (lo : 2399 ≤ h) (hi : h ≤ 2500)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (KoalaRect.rectEvaluated Crt word auxBank1.shape (aux1Cutoff h) (squareBox aux1U)) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsHeavy (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (auxBank1At aux1HvyU).shape (aux1Cutoff h) (squareBox aux1HvyU)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (auxBank1At aux1HvyU).shape (aux1Cutoff h) (squareBox aux1HvyU), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (auxBank1At aux1HvyU).shape (aux1Cutoff h) (squareBox aux1HvyU)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (auxBank1At aux1HvyU).shape (aux1Cutoff h) (squareBox aux1HvyU)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128556 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1HvyU) aux1Reserve 2 257111 15 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_hvy_2 lo hi Crt word phys common ha (wstep 2 ha) hs
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1HvyU) aux1Reserve 3 385667 11 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_hvy_3 lo hi Crt word phys common ha (wstep 3 ha) hs
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1HvyU) aux1Reserve 4 514223 10 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_hvy_4 lo hi Crt word phys common ha (wstep 4 ha) hs
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1HvyU) aux1Reserve 5 642779 8 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_hvy_5 lo hi Crt word phys common ha (wstep 5 ha) hs
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1HvyU) aux1Reserve 6 771335 7 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_hvy_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1HvyU) aux1Reserve 7 899891 1 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_hvy_7 lo hi Crt word phys common ha (wstep 7 ha) us
private theorem cov_aux1_dp_2 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨auxBank1At aux1DpU, aux1Reserve, 3, 2, 385666, 26⟩)) 2500 2399 [2410, 2460, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_aux1_dp_3 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨auxBank1At aux1DpU, aux1Reserve, 4, 2, 514222, 21⟩)) 2500 2399 [2431, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_aux1_dp_4 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨auxBank1At aux1DpU, aux1Reserve, 5, 2, 642778, 17⟩)) 2500 2399 [2467, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_aux1_dp_5 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨auxBank1At aux1DpU, aux1Reserve, 6, 2, 771334, 11⟩)) 2500 2399 [2493, 2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_aux1_dp_6 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨auxBank1At aux1DpU, aux1Reserve, 7, 2, 899890, 10⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
private theorem cov_aux1_dp_7 : Cover (Research6969.PhysicalWindowA.Triangular 179594 (virtReq ⟨auxBank1At aux1DpU, aux1Reserve, 8, 2, 1028446, 2⟩)) 2500 2399 [2500] := Opt6972FastCover.triangleCoverA (by decide +kernel)
theorem shr_aux1_dp {h : ℕ} (lo : 2399 ≤ h) (hi : h ≤ 2500)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (KoalaRect.rectEvaluated Crt word auxBank1.shape (aux1Cutoff h) (squareBox aux1U)) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsDeep (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (auxBank1At aux1DpU).shape (aux1Cutoff h) (squareBox aux1DpU)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (auxBank1At aux1DpU).shape (aux1Cutoff h) (squareBox aux1DpU), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (auxBank1At aux1DpU).shape (aux1Cutoff h) (squareBox aux1DpU)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (auxBank1At aux1DpU).shape (aux1Cutoff h) (squareBox aux1DpU)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128556 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1DpU) aux1Reserve 2 257111 25 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_dp_2 lo hi Crt word phys common ha (wstep 2 ha) (by omega)
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1DpU) aux1Reserve 3 385667 20 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_dp_3 lo hi Crt word phys common ha (wstep 3 ha) (by omega)
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1DpU) aux1Reserve 4 514223 16 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_dp_4 lo hi Crt word phys common ha (wstep 4 ha) (by omega)
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1DpU) aux1Reserve 5 642779 10 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_dp_5 lo hi Crt word phys common ha (wstep 5 ha) (by omega)
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1DpU) aux1Reserve 6 771335 9 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_dp_6 lo hi Crt word phys common ha (wstep 6 ha) hs
  · exact shrink_bank_rect auxBank1 (auxBank1At aux1DpU) aux1Reserve 7 899891 1 _ (by decide) (auxBank1At_ok _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_aux1_dp_7 lo hi Crt word phys common ha (wstep 7 ha) us

end
end Koala6978.Band78A1.HelperForbid
