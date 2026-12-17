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

private theorem covAx4na3 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 3, 2, 385234, 2⟩ 63570 95824) 2659 2415 [2415, 2430, 2485, 2659] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy3 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 3, 2, 385234, 16⟩ 51622 95824) 2659 2415 [2415, 2430, 2485, 2659] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy4 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 4, 2, 513646, 12⟩ 51622 95824) 2659 2415 [2466, 2659] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy5 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 5, 2, 642058, 11⟩ 51622 95824) 2659 2415 [2538, 2659] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy6 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 6, 2, 770470, 9⟩ 51622 95824) 2659 2415 [2611, 2659] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy7 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 7, 2, 898882, 8⟩ 51622 95824) 2659 2415 [2659] := Axis88.cover (by decide +kernel)
private theorem covAx4hvy8 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 8, 2, 1027294, 2⟩ 51622 95824) 2659 2415 [2659] := Axis88.cover (by decide +kernel)
private theorem covAx4dp3 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 3, 2, 385234, 34⟩ 41575 95824) 2659 2415 [2415, 2430, 2485, 2659] := Axis88.cover (by decide +kernel)
private theorem covAx4dp4 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 4, 2, 513646, 26⟩ 41575 95824) 2659 2415 [2446, 2581, 2659] := Axis88.cover (by decide +kernel)
private theorem covAx4dp5 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 5, 2, 642058, 20⟩ 41575 95824) 2659 2415 [2494, 2659] := Axis88.cover (by decide +kernel)
private theorem covAx4dp6 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 6, 2, 770470, 15⟩ 41575 95824) 2659 2415 [2551, 2659] := Axis88.cover (by decide +kernel)
private theorem covAx4dp7 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 7, 2, 898882, 10⟩ 41575 95824) 2659 2415 [2614, 2659] := Axis88.cover (by decide +kernel)
private theorem covAx4dp8 : Cover (Axis88.Check ⟨helperBank 4, helperReserve 4, 8, 2, 1027294, 2⟩ 41575 95824) 2659 2415 [2659] := Axis88.cover (by decide +kernel)

theorem shr_na (ax : Fin 2) {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 2659)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word 4) G)
    (jd : 2 ≤ jetDegree G) (ud : 1 ≤ seedDegree G)
    (wd : 2 * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 63570 95824)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 63570 95824), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 63570 95824)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 63570 95824)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 2 256823 1 128411 2415 2659 _ (x:=63570) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4na3 lo hi Crt word phys common jd wd ud (by omega)

theorem shr_heavy (ax : Fin 2) {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 2659)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word 4) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsHeavy (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 51622 95824)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 51622 95824), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 51622 95824)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 51622 95824)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128412 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 2 256823 15 128411 2415 2659 _ (x:=51622) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy3 lo hi Crt word phys common ha (wstep 2 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 3 385235 11 128411 2415 2659 _ (x:=51622) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy4 lo hi Crt word phys common ha (wstep 3 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 4 513647 10 128411 2415 2659 _ (x:=51622) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy5 lo hi Crt word phys common ha (wstep 4 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 5 642059 8 128411 2415 2659 _ (x:=51622) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy6 lo hi Crt word phys common ha (wstep 5 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 6 770471 7 128411 2415 2659 _ (x:=51622) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy7 lo hi Crt word phys common ha (wstep 6 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 7 898883 1 128411 2415 2659 _ (x:=51622) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4hvy8 lo hi Crt word phys common ha (wstep 7 ha) us (by omega)

theorem shr_deep (ax : Fin 2) {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 2659)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (helperSub Crt word 4) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsDeep (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 41575 95824)) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 41575 95824), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 41575 95824)) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (helperBank 4).shape (helperCutoff 4 h) (Oct86.byAxis ax 41575 95824)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128412 hd) 1).trans hwt
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 2 256823 33 128411 2415 2659 _ (x:=41575) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp3 lo hi Crt word phys common ha (wstep 2 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 3 385235 25 128411 2415 2659 _ (x:=41575) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp4 lo hi Crt word phys common ha (wstep 3 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 4 513647 19 128411 2415 2659 _ (x:=41575) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp5 lo hi Crt word phys common ha (wstep 4 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 5 642059 14 128411 2415 2659 _ (x:=41575) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp6 lo hi Crt word phys common ha (wstep 5 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 6 770471 9 128411 2415 2659 _ (x:=41575) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp7 lo hi Crt word phys common ha (wstep 6 ha) hs (by omega)
  · exact Axis88.shrunk ax (helperBank 4) (helperReserve 4) 7 898883 1 128411 2415 2659 _ (x:=41575) (y:=95824) (by decide) (by decide) (by decide) (helper_bank_ok 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) covAx4dp8 lo hi Crt word phys common ha (wstep 7 ha) us (by omega)

end
end Axis88
