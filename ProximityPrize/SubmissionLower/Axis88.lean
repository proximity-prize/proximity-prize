import ProximityPrize.SubmissionLower.Axis88Aux
import ProximityPrize.SubmissionLower.Band78A1_HelperForbid

set_option Elab.async false
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Axis88
open Koala6978.Band78A1.HelperForbid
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

private theorem covAx4na3 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 3, 2, 513805, 2⟩ 69932 80000) 2619 2394 [2394, 2395, 2397, 2401, 2408, 2422, 2450, 2506, 2619] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy3 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 3, 2, 513805, 16⟩ 54491 80000) 2619 2394 [2394, 2395, 2397, 2401, 2408, 2422, 2450, 2506, 2619] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy4 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 4, 2, 642257, 12⟩ 54491 80000) 2619 2394 [2450, 2506, 2619] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy5 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 5, 2, 770709, 11⟩ 54491 80000) 2619 2394 [2506, 2619] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy6 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 6, 2, 899161, 9⟩ 54491 80000) 2619 2394 [2506, 2619] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy7 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 7, 2, 1027613, 8⟩ 54491 80000) 2619 2394 [2619] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy8 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 8, 2, 1156065, 2⟩ 54491 80000) 2619 2394 [2619] := Axis88.cover (by decide +kernel)
private theorem covAx4dp3 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 3, 2, 513805, 34⟩ 42442 80000) 2619 2394 [2394, 2395, 2397, 2401, 2408, 2422, 2450, 2506, 2619] := Axis88.cover (by decide +kernel)
private theorem covAx4dp4 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 4, 2, 642257, 26⟩ 42442 80000) 2619 2394 [2422, 2450, 2506, 2619] := Axis88.cover (by decide +kernel)
private theorem covAx4dp5 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 5, 2, 770709, 20⟩ 42442 80000) 2619 2394 [2450, 2506, 2619] := Axis88.cover (by decide +kernel)
private theorem covAx4dp6 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 6, 2, 899161, 15⟩ 42442 80000) 2619 2394 [2506, 2619] := Axis88.cover (by decide +kernel)
private theorem covAx4dp7 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 7, 2, 1027613, 10⟩ 42442 80000) 2619 2394 [2506, 2619] := Axis88.cover (by decide +kernel)
private theorem covAx4dp8 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 8, 2, 1156065, 2⟩ 42442 80000) 2619 2394 [2619] := Axis88.cover (by decide +kernel)

theorem shr_na (ax : Fin 2) {h : ℕ} (lo : 2394 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word 4) G)
    (jd : 2 ≤ jetDegree G) (ud : 1 ≤ seedDegree G)
    (wd : 2 * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 69932 80000)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 69932 80000), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 69932 80000)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 69932 80000)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 2 256903 1 256902 2394 2619 _ (x:=69932) (y:=80000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4na3 lo hi Crt word phys common jd wd ud (by omega)

theorem shr_heavy (ax : Fin 2) {h : ℕ} (lo : 2394 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word 4) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsHeavy (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 54491 80000)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 54491 80000), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 54491 80000)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 54491 80000)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128452 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 2 256903 15 256902 2394 2619 _ (x:=54491) (y:=80000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy3 lo hi Crt word phys common ha (wstep 2 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 3 385355 11 256902 2394 2619 _ (x:=54491) (y:=80000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy4 lo hi Crt word phys common ha (wstep 3 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 4 513807 10 256902 2394 2619 _ (x:=54491) (y:=80000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy5 lo hi Crt word phys common ha (wstep 4 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 5 642259 8 256902 2394 2619 _ (x:=54491) (y:=80000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy6 lo hi Crt word phys common ha (wstep 5 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 6 770711 7 256902 2394 2619 _ (x:=54491) (y:=80000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy7 lo hi Crt word phys common ha (wstep 6 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 7 899163 1 256902 2394 2619 _ (x:=54491) (y:=80000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy8 lo hi Crt word phys common ha (wstep 7 ha) us (by omega)

theorem shr_deep (ax : Fin 2) {h : ℕ} (lo : 2394 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word 4) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsDeep (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 42442 80000)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 42442 80000), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 42442 80000)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 42442 80000)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128452 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 2 256903 33 256902 2394 2619 _ (x:=42442) (y:=80000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp3 lo hi Crt word phys common ha (wstep 2 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 3 385355 25 256902 2394 2619 _ (x:=42442) (y:=80000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp4 lo hi Crt word phys common ha (wstep 3 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 4 513807 19 256902 2394 2619 _ (x:=42442) (y:=80000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp5 lo hi Crt word phys common ha (wstep 4 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 5 642259 14 256902 2394 2619 _ (x:=42442) (y:=80000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp6 lo hi Crt word phys common ha (wstep 5 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 6 770711 9 256902 2394 2619 _ (x:=42442) (y:=80000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp7 lo hi Crt word phys common ha (wstep 6 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 7 899163 1 256902 2394 2619 _ (x:=42442) (y:=80000) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp8 lo hi Crt word phys common ha (wstep 7 ha) us (by omega)

end
end Axis88
