import ProximityPrize.SubmissionLower.Band78A1_HelperForbid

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

private theorem small136 (big small : P1_7.Bank) (r deg wt sd : ℕ) (ends : List ℕ)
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

private theorem cv136_2 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 3, 2, 502535, 34⟩ 10590 10590) 2703 2401 [2401, 2406, 2427, 2519, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cv136_3 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 4, 2, 630903, 26⟩ 10590 10590) 2703 2401 [2419, 2503, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cv136_4 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 5, 2, 759271, 20⟩ 10590 10590) 2703 2401 [2457, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cv136_5 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 6, 2, 887639, 15⟩ 10590 10590) 2703 2401 [2509, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cv136_6 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 7, 2, 1016007, 10⟩ 10590 10590) 2703 2401 [2568, 2695, 2703] := Oct86.cover (by decide +kernel)
private theorem cv136_7 : Cover (Oct86.Check ⟨bankAt 2 (dpU 2), helperReserve 2, 8, 2, 1144375, 2⟩ 10590 10590) 2703 2401 [2620, 2695, 2703] := Oct86.cover (by decide +kernel)
theorem shr_deep135 {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 2703)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (K1_14_1.evaluated Crt word (bankAt 2 (dpU 2)).shape (helperCutoff 2 h)) G)
    (us : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hpred : IsDeep (jetDegree G) (seedDegree G)) :
    PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt 2 (dpU 2)).shape (helperCutoff 2 h) (Oct86.auxBox (dpU 2))) G ∧
    (∃ H ∈ KoalaRect.rectEvaluated Crt word (bankAt 2 (dpU 2)).shape (helperCutoff 2 h) (Oct86.auxBox (dpU 2)), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt 2 (dpU 2)).shape (helperCutoff 2 h) (Oct86.auxBox (dpU 2))) Q₁ →
      PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt 2 (dpU 2)).shape (helperCutoff 2 h) (Oct86.auxBox (dpU 2))) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have wstep (d : ℕ) (hd : d ≤ jetDegree G) :
      d * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128368 hd) 1).trans hwt
  have small : PrefixRows.Common (KoalaRect.rectEvaluated Crt word (bankAt 2 (dpU 2)).shape (helperCutoff 2 h) (Oct86.auxBox (dpU 2))) G :=
    ⟨common.1,common.2.1,common.2.2.1,fun Q hQ=>common.2.2.2 Q (KoalaRect.rectEvaluated_le Crt word _ _ _ hQ)⟩
  rcases hpred with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · exact small136 (bankAt 2 (dpU 2)) (bankAt 2 (dpU 2)) (helperReserve 2) 2 256735 33 _ (x:=10590) (y:=10590) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cv136_2 lo hi Crt word phys small ha (wstep 2 ha) hs
  · exact small136 (bankAt 2 (dpU 2)) (bankAt 2 (dpU 2)) (helperReserve 2) 3 385103 25 _ (x:=10590) (y:=10590) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cv136_3 lo hi Crt word phys small ha (wstep 3 ha) hs
  · exact small136 (bankAt 2 (dpU 2)) (bankAt 2 (dpU 2)) (helperReserve 2) 4 513471 19 _ (x:=10590) (y:=10590) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cv136_4 lo hi Crt word phys small ha (wstep 4 ha) hs
  · exact small136 (bankAt 2 (dpU 2)) (bankAt 2 (dpU 2)) (helperReserve 2) 5 641839 14 _ (x:=10590) (y:=10590) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cv136_5 lo hi Crt word phys small ha (wstep 5 ha) hs
  · exact small136 (bankAt 2 (dpU 2)) (bankAt 2 (dpU 2)) (helperReserve 2) 6 770207 9 _ (x:=10590) (y:=10590) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cv136_6 lo hi Crt word phys small ha (wstep 6 ha) hs
  · exact small136 (bankAt 2 (dpU 2)) (bankAt 2 (dpU 2)) (helperReserve 2) 7 898575 1 _ (x:=10590) (y:=10590) (by decide) (by decide) (by decide) (bankAt_ok 2 _) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cv136_7 lo hi Crt word phys small ha (wstep 7 ha) us
end
end Koala6978.Band78A1.HelperForbid
