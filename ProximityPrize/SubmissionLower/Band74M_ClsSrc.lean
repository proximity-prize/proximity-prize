import ProximityPrize.SubmissionLower.Band74M_RescueSrc

namespace Band74M

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Koala6974.Band74M.RescueSrc
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_mul seedDegree_mul)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open Koala6974.Band74M.Helper5 (helperBank helperCutoff helperReserve helperU bankAt)
open Koala6974.Band74M.HelperForbid (avoiding_of_tri_cover)
open Koala6974.Band74M.HelperForbid2 (IsHeavy IsDeep)
open scoped Classical

private def req_av_cls_0 : Request := ⟨bankR_2750_3823_838 71844, 6, 3, 1, 386342, 27⟩
theorem av_cls_0 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 27 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_2750_3823_838 71844).shape (Lower6960.HelperSource.cutoffCount (bankR_2750_3823_838 71844).shape 179691 h 6 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_cls_0 [2278, 2284, 2290] (bankR_2750_3823_838_ok 71844) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_cls_1 : Request := ⟨bankR_4544_6319_1386 134680, 18, 3, 1, 386342, 27⟩
theorem av_cls_1 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 27 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_4544_6319_1386 134680).shape (Lower6960.HelperSource.cutoffCount (bankR_4544_6319_1386 134680).shape 179691 h 18 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_cls_1 [2278, 2284, 2290] (bankR_4544_6319_1386_ok 134680) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_cls_2 : Request := ⟨bankR_8263_11490_2521 292982, 43, 3, 1, 386342, 27⟩
theorem av_cls_2 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 27 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_8263_11490_2521 292982).shape (Lower6960.HelperSource.cutoffCount (bankR_8263_11490_2521 292982).shape 179691 h 43 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_cls_2 [2278, 2284, 2290] (bankR_8263_11490_2521_ok 292982) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_cls_3 : Request := ⟨bankR_14872_20676_4537 378182, 80, 3, 1, 386342, 27⟩
theorem av_cls_3 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 27 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_14872_20676_4537 378182).shape (Lower6960.HelperSource.cutoffCount (bankR_14872_20676_4537 378182).shape 179691 h 80 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_cls_3 [2277, 2280, 2289, 2290] (bankR_14872_20676_4537_ok 378182) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_cls_4 : Request := ⟨bankR_2750_3823_838 71844, 8, 3, 1, 386342, 28⟩
theorem av_cls_4 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 28 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_2750_3823_838 71844).shape (Lower6960.HelperSource.cutoffCount (bankR_2750_3823_838 71844).shape 179691 h 8 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_cls_4 [2278, 2284, 2290] (bankR_2750_3823_838_ok 71844) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_cls_5 : Request := ⟨bankR_4544_6319_1386 134680, 21, 3, 1, 386342, 28⟩
theorem av_cls_5 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 28 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_4544_6319_1386 134680).shape (Lower6960.HelperSource.cutoffCount (bankR_4544_6319_1386 134680).shape 179691 h 21 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_cls_5 [2277, 2280, 2289, 2290] (bankR_4544_6319_1386_ok 134680) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_cls_6 : Request := ⟨bankR_8263_11490_2521 292982, 48, 3, 1, 386342, 28⟩
theorem av_cls_6 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 28 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_8263_11490_2521 292982).shape (Lower6960.HelperSource.cutoffCount (bankR_8263_11490_2521 292982).shape 179691 h 48 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_cls_6 [2277, 2280, 2289, 2290] (bankR_8263_11490_2521_ok 292982) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_cls_7 : Request := ⟨bankR_14872_20682_4537 378182, 90, 3, 1, 386342, 28⟩
theorem av_cls_7 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 28 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_14872_20682_4537 378182).shape (Lower6960.HelperSource.cutoffCount (bankR_14872_20682_4537 378182).shape 179691 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_cls_7 [2277, 2280, 2289, 2290] (bankR_14872_20682_4537_ok 378182) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs


end
end Koala6974.Band74M.RescueSrc

end Band74M
