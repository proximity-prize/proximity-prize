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

private theorem covAx4na3 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 3, 2, 385414, 2⟩ 49945 77174) 2599 2404 [2404, 2408, 2422, 2472, 2599] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy3 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 3, 2, 385414, 16⟩ 40745 77174) 2599 2404 [2404, 2408, 2422, 2472, 2599] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy4 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 4, 2, 513886, 12⟩ 40745 77174) 2599 2404 [2458, 2599] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy5 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 5, 2, 642358, 11⟩ 40745 77174) 2599 2404 [2527, 2599] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy6 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 6, 2, 770830, 9⟩ 40745 77174) 2599 2404 [2596, 2599] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy7 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 7, 2, 899302, 8⟩ 40745 77174) 2599 2404 [2599] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy8 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 8, 2, 1027774, 2⟩ 40745 77174) 2599 2404 [2599] := Axis88.cover (by decide +kernel)
private theorem covAx4dp3 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 3, 2, 385414, 34⟩ 32945 77174) 2599 2404 [2404, 2408, 2422, 2472, 2599] := Axis88.cover (by decide +kernel)
private theorem covAx4dp4 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 4, 2, 513886, 26⟩ 32945 77174) 2599 2404 [2439, 2569, 2599] := Axis88.cover (by decide +kernel)
private theorem covAx4dp5 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 5, 2, 642358, 20⟩ 32945 77174) 2599 2404 [2487, 2599] := Axis88.cover (by decide +kernel)
private theorem covAx4dp6 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 6, 2, 770830, 15⟩ 32945 77174) 2599 2404 [2542, 2599] := Axis88.cover (by decide +kernel)
private theorem covAx4dp7 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 7, 2, 899302, 10⟩ 32945 77174) 2599 2404 [2599] := Axis88.cover (by decide +kernel)
private theorem covAx4dp8 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 8, 2, 1027774, 2⟩ 32945 77174) 2599 2404 [2599] := Axis88.cover (by decide +kernel)

theorem shr_na (ax : Fin 2) {h : ℕ} (lo : 2404 ≤ h) (hi : h ≤ 2599)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word 4) G)
    (jd : 2 ≤ jetDegree G) (ud : 1 ≤ seedDegree G)
    (wd : 2 * 128472 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 49945 77174)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 49945 77174), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 49945 77174)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 49945 77174)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 2 256943 1 128471 2404 2599 _ (x:=49945) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4na3 lo hi Crt word phys common jd wd ud (by omega)

theorem shr_heavy (ax : Fin 2) {h : ℕ} (lo : 2404 ≤ h) (hi : h ≤ 2599)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word 4) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128472 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsHeavy (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 40745 77174)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 40745 77174), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 40745 77174)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 40745 77174)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128472 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128472 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 2 256943 15 128471 2404 2599 _ (x:=40745) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy3 lo hi Crt word phys common ha (wstep 2 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 3 385415 11 128471 2404 2599 _ (x:=40745) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy4 lo hi Crt word phys common ha (wstep 3 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 4 513887 10 128471 2404 2599 _ (x:=40745) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy5 lo hi Crt word phys common ha (wstep 4 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 5 642359 8 128471 2404 2599 _ (x:=40745) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy6 lo hi Crt word phys common ha (wstep 5 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 6 770831 7 128471 2404 2599 _ (x:=40745) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy7 lo hi Crt word phys common ha (wstep 6 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 7 899303 1 128471 2404 2599 _ (x:=40745) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy8 lo hi Crt word phys common ha (wstep 7 ha) us (by omega)

theorem shr_deep (ax : Fin 2) {h : ℕ} (lo : 2404 ≤ h) (hi : h ≤ 2599)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word 4) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128472 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsDeep (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 32945 77174)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 32945 77174), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 32945 77174)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 32945 77174)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128472 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128472 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 2 256943 33 128471 2404 2599 _ (x:=32945) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp3 lo hi Crt word phys common ha (wstep 2 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 3 385415 25 128471 2404 2599 _ (x:=32945) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp4 lo hi Crt word phys common ha (wstep 3 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 4 513887 19 128471 2404 2599 _ (x:=32945) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp5 lo hi Crt word phys common ha (wstep 4 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 5 642359 14 128471 2404 2599 _ (x:=32945) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp6 lo hi Crt word phys common ha (wstep 5 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 6 770831 9 128471 2404 2599 _ (x:=32945) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp7 lo hi Crt word phys common ha (wstep 6 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 7 899303 1 128471 2404 2599 _ (x:=32945) (y:=77174) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp8 lo hi Crt word phys common ha (wstep 7 ha) us (by omega)

end
end Axis88
