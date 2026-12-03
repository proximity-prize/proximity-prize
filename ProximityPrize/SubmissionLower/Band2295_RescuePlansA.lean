import ProximityPrize.SubmissionLower.Band2295_RescueSpecs

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

/-!
# Unconditional Helper Forbidding, Stage Catalogue & Certified Early Rescue Specs (`Band2295_RescuePlansA`)

1. Unconditional (`W ≥ 257,491`) quadratic self-forbidding of `H_0..H_4` (`s ≥ 53, 51, 51, 47, 47`)
   plus unified `forbid_helper` for all `k : Fin 5` and `2 ≤ jetDegree G ≤ 7`.
2. Unconditional `avoid_K3_a2_uncond` (`s ≥ 41`), `av_a2_30_s0..s5` (`s ≥ 30, W ≥ 303,640`),
   and `av_a2_41_s0..s5` (`s ≥ 41, W ≥ 257,491`).
3. Compact `StageId` catalogue + generic avoidance bridge `avoids_stageOfId`.
4. All 1,278 kernel-verified `EarlyEntry` certificates (`decide +kernel` in batches of 50).
-/

namespace Koala6971.Band2295.RescuePlansA

open Polynomial Finset
open K1 (I K p)
open K1_14 (Jet L Shape jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966 PhysicalWindow
open Koala6971.Band2295.Helper5 (helperBank helperReserve helperCutoff helper_bank_ok)
open Koala6971.Band2295.HelperForbid (avoiding_of_tri_cover avoiding_of_rect_cover bankK3 bankK3_ok)
open Koala6971.Band2295.RescueSpecs (NormalSpec EarlySpec early_card_of_spec normal_piece_of_spec)
open Far6969RescueGeometry (Model Family word)
open scoped Classical

/-! ### 1. Unconditional `a = 2` Self-Forbidding (`W ≥ 257,491`) & Unified `forbid_helper` -/

private def req_fh0_a2u : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 257491, 27⟩
theorem forbid_h0_a2_uncond {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 53 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh0_a2u 1000 [2325] (helper_bank_ok 0) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh0_a2u]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh1_a2u : Request := ⟨helperBank 1, helperReserve 1, 2, 1, 257491, 26⟩
theorem forbid_h1_a2_uncond {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh1_a2u 1000 [2306, 2325] (helper_bank_ok 1) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh1_a2u]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh2_a2u : Request := ⟨helperBank 2, helperReserve 2, 2, 1, 257491, 26⟩
theorem forbid_h2_a2_uncond {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh2_a2u 2000 [2297, 2307, 2325] (helper_bank_ok 2) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh2_a2u]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh3_a2u : Request := ⟨helperBank 3, helperReserve 3, 2, 1, 257491, 24⟩
theorem forbid_h3_a2_uncond {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 47 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh3_a2u 4000 [2319, 2325] (helper_bank_ok 3) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh3_a2u]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh4_a2u : Request := ⟨helperBank 4, helperReserve 4, 2, 1, 257491, 24⟩
theorem forbid_h4_a2_uncond {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 47 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh4_a2u 7000 [2297, 2305, 2325] (helper_bank_ok 4) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh4_a2u]; omega)
  exact hnd (com.2.2.2 Q hQ)

def forbidCutoff (k : Fin 5) (a : ℕ) : ℕ :=
  match k.val, a with
  | 0, 2 => 53 | 0, 3 => 51 | 0, 4 => 44 | 0, 5 => 35 | 0, 6 => 23 | 0, 7 => 7
  | 1, 2 => 51 | 1, 3 => 49 | 1, 4 => 43 | 1, 5 => 33 | 1, 6 => 19 | 1, 7 => 2
  | 2, 2 => 51 | 2, 3 => 49 | 2, 4 => 43 | 2, 5 => 33 | 2, 6 => 20 | 2, 7 => 3
  | 3, 2 => 47 | 3, 3 => 41 | 3, 4 => 35 | 3, 5 => 28 | 3, 6 => 18 | 3, 7 => 5
  | 4, 2 => 47 | 4, 3 => 45 | 4, 4 => 39 | 4, 5 => 30 | 4, 6 => 18 | 4, 7 => 3
  | _, _ => 57

theorem forbid_helper {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (ha2 : 2 ≤ jetDegree G) (ha7 : jetDegree G ≤ 7)
    (hw : jetDegree G * 128746 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < forbidCutoff k (jetDegree G) := by
  by_contra hge
  push Not at hge
  have hdeg : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨
      jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
  fin_cases k <;> rcases hdeg with ha | ha | ha | ha | ha | ha
  · exact forbid_h0_a2_uncond lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h0_a3 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h0_a4 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h0_a5 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h0_a6 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h0_a7 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact forbid_h1_a2_uncond lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h1_a3 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h1_a4 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h1_a5 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h1_a6 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h1_a7 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact forbid_h2_a2_uncond lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h2_a3 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h2_a4 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h2_a5 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h2_a6 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h2_a7 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact forbid_h3_a2_uncond lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h3_a3 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h3_a4 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h3_a5 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h3_a6 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h3_a7 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact forbid_h4_a2_uncond lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h4_a3 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h4_a4 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h4_a5 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h4_a6 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)
  · exact HelperForbid.forbid_h4_a7 lo hi Crt word M com (by omega) (by rw [ha] at hw; exact hw) (by simpa [forbidCutoff, ha] using hge)

/-! ### 2. Unconditional `K3` (`a = 2, s ≥ 41`), `a2_30` (`s ≥ 30, W ≥ 303,640`), `a2_41` (`s ≥ 41, W ≥ 257,491`) -/

private def req_K3_a2u : Request := ⟨bankK3, 20, 2, 1, 257491, 21⟩
theorem avoid_K3_a2_uncond {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 41 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179720 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_rect_cover req_K3_a2u 4000 [2325] bankK3_ok rfl (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (Compact.rectangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw (by dsimp only [req_K3_a2u]; omega)

private def req_a2_30_s0 : Request := ⟨RescueSrc.bankS2_0 15100, 0, 2, 1, 303640, 30⟩
theorem av_a2_30_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 303640 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 30 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (RescueSrc.bankS2_0 15100).shape (Lower6960.HelperSource.cutoffCount (RescueSrc.bankS2_0 15100).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s0 [2319, 2325] (RescueSrc.bankS2_0_ok 15100) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_41_s0 : Request := ⟨RescueSrc.bankS2_0 15100, 0, 2, 1, 257491, 41⟩
theorem av_a2_41_s0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 41 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (RescueSrc.bankS2_0 15100).shape (Lower6960.HelperSource.cutoffCount (RescueSrc.bankS2_0 15100).shape 179720 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_41_s0 [2325] (RescueSrc.bankS2_0_ok 15100) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_30_s1 : Request := ⟨RescueSrc.bankS2_1 32259, 10, 2, 1, 303640, 30⟩
theorem av_a2_30_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 303640 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 30 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (RescueSrc.bankS2_1 32259).shape (Lower6960.HelperSource.cutoffCount (RescueSrc.bankS2_1 32259).shape 179720 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s1 [2318, 2325] (RescueSrc.bankS2_1_ok 32259) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_41_s1 : Request := ⟨RescueSrc.bankS2_1 32259, 10, 2, 1, 257491, 41⟩
theorem av_a2_41_s1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 41 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (RescueSrc.bankS2_1 32259).shape (Lower6960.HelperSource.cutoffCount (RescueSrc.bankS2_1 32259).shape 179720 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_41_s1 [2325] (RescueSrc.bankS2_1_ok 32259) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_30_s2 : Request := ⟨RescueSrc.bankS2_2 48773, 25, 2, 1, 303640, 30⟩
theorem av_a2_30_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 303640 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 30 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (RescueSrc.bankS2_2 48773).shape (Lower6960.HelperSource.cutoffCount (RescueSrc.bankS2_2 48773).shape 179720 h 25 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s2 [2317, 2325] (RescueSrc.bankS2_2_ok 48773) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_41_s2 : Request := ⟨RescueSrc.bankS2_2 48773, 25, 2, 1, 257491, 41⟩
theorem av_a2_41_s2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 41 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (RescueSrc.bankS2_2 48773).shape (Lower6960.HelperSource.cutoffCount (RescueSrc.bankS2_2 48773).shape 179720 h 25 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_41_s2 [2325] (RescueSrc.bankS2_2_ok 48773) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_30_s3 : Request := ⟨RescueSrc.bankS2_3 100756, 65, 2, 1, 303640, 30⟩
theorem av_a2_30_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 303640 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 30 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (RescueSrc.bankS2_3 100756).shape (Lower6960.HelperSource.cutoffCount (RescueSrc.bankS2_3 100756).shape 179720 h 65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s3 [2317, 2325] (RescueSrc.bankS2_3_ok 100756) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_41_s3 : Request := ⟨RescueSrc.bankS2_3 100756, 65, 2, 1, 257491, 41⟩
theorem av_a2_41_s3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 41 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (RescueSrc.bankS2_3 100756).shape (Lower6960.HelperSource.cutoffCount (RescueSrc.bankS2_3 100756).shape 179720 h 65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_41_s3 [2325] (RescueSrc.bankS2_3_ok 100756) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_30_s4 : Request := ⟨RescueSrc.bankS2_4 157255, 110, 2, 1, 303640, 30⟩
theorem av_a2_30_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 303640 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 30 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (RescueSrc.bankS2_4 157255).shape (Lower6960.HelperSource.cutoffCount (RescueSrc.bankS2_4 157255).shape 179720 h 110 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s4 [2317, 2325] (RescueSrc.bankS2_4_ok 157255) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_41_s4 : Request := ⟨RescueSrc.bankS2_4 157255, 110, 2, 1, 257491, 41⟩
theorem av_a2_41_s4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 41 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (RescueSrc.bankS2_4 157255).shape (Lower6960.HelperSource.cutoffCount (RescueSrc.bankS2_4 157255).shape 179720 h 110 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_41_s4 [2325] (RescueSrc.bankS2_4_ok 157255) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_30_s5 : Request := ⟨RescueSrc.bankS2_5 239438, 175, 2, 1, 303640, 30⟩
theorem av_a2_30_s5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 303640 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 30 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (RescueSrc.bankS2_5 239438).shape (Lower6960.HelperSource.cutoffCount (RescueSrc.bankS2_5 239438).shape 179720 h 175 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s5 [2316, 2325] (RescueSrc.bankS2_5_ok 239438) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_41_s5 : Request := ⟨RescueSrc.bankS2_5 239438, 175, 2, 1, 257491, 41⟩
theorem av_a2_41_s5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 41 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (RescueSrc.bankS2_5 239438).shape (Lower6960.HelperSource.cutoffCount (RescueSrc.bankS2_5 239438).shape 179720 h 175 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_41_s5 [2325] (RescueSrc.bankS2_5_ok 239438) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

/-! ### 3. Compact `StageId` Catalogue & Generic Avoidance Bridge -/

inductive StageId where
  | h0 (k : Fin 5)
  | hR (k : Fin 5)
  | p4 | w4 | d4 | w5 | d5 | k3
  | solo (idx : Fin 74)
  | fin (idx : Fin 5)
  deriving DecidableEq

def soloStage (idx : Fin 74) : P1_7.Bank × ℕ :=
  match idx.val with
  | 0 => ((RescueSrc.bankS2_0 15100), 0)
  | 1 => ((RescueSrc.bankS2_1 32259), 10)
  | 2 => ((RescueSrc.bankS2_2 48773), 25)
  | 3 => ((RescueSrc.bankS2_3 100756), 65)
  | 4 => ((RescueSrc.bankS2_4 157255), 110)
  | 5 => ((RescueSrc.bankS2_5 239438), 175)
  | 6 => ((RescueSrc.bankS3_0 104631), 0)
  | 7 => ((RescueSrc.bankS3_1 198072), 10)
  | 8 => ((RescueSrc.bankS3_2 456905), 35)
  | 9 => ((RescueSrc.bankS3_3 988596), 85)
  | 10 => ((RescueSrc.bankS3_4 1589160), 150)
  | 11 => ((RescueSrc.bankS3_0 83446), 0)
  | 12 => ((RescueSrc.bankS3_1 158067), 10)
  | 13 => ((RescueSrc.bankS3_2 364496), 35)
  | 14 => ((RescueSrc.bankS3_3 788661), 85)
  | 15 => ((RescueSrc.bankS3_4 1557297), 170)
  | 16 => ((RescueSrc.bankS3_0 70898), 0)
  | 17 => ((RescueSrc.bankS3_1 134402), 10)
  | 18 => ((RescueSrc.bankS3_2 309728), 35)
  | 19 => ((RescueSrc.bankS3_3 738999), 90)
  | 20 => ((RescueSrc.bankS3_4 1595079), 185)
  | 21 => ((RescueSrc.bankS3_0 58565), 0)
  | 22 => ((RescueSrc.bankS3_1 111181), 10)
  | 23 => ((RescueSrc.bankS3_2 255854), 35)
  | 24 => ((RescueSrc.bankS3_3 609710), 90)
  | 25 => ((RescueSrc.bankS3_4 1314495), 185)
  | 26 => ((RescueSrc.bankS3_0 50537), 0)
  | 27 => ((RescueSrc.bankS3_1 96097), 10)
  | 28 => ((RescueSrc.bankS3_2 220741), 35)
  | 29 => ((RescueSrc.bankS3_3 525141), 90)
  | 30 => ((RescueSrc.bankS3_4 1130394), 185)
  | 31 => ((RescueSrc.bankS3_0 46608), 0)
  | 32 => ((RescueSrc.bankS3_1 88728), 10)
  | 33 => ((RescueSrc.bankS3_2 203539), 35)
  | 34 => ((RescueSrc.bankS3_3 483581), 90)
  | 35 => ((RescueSrc.bankS3_4 1039673), 185)
  | 36 => ((RescueSrc.bankS3_0 38994), 0)
  | 37 => ((RescueSrc.bankS3_1 74483), 10)
  | 38 => ((RescueSrc.bankS3_2 170157), 35)
  | 39 => ((RescueSrc.bankS3_3 402573), 90)
  | 40 => ((RescueSrc.bankS3_4 862153), 185)
  | 41 => ((RescueSrc.bankS3_0 35351), 0)
  | 42 => ((RescueSrc.bankS3_1 67688), 10)
  | 43 => ((RescueSrc.bankS3_2 154155), 35)
  | 44 => ((RescueSrc.bankS3_3 363520), 90)
  | 45 => ((RescueSrc.bankS3_4 776130), 185)
  | 46 => ((RescueSrc.bankS3_0 28544), 0)
  | 47 => ((RescueSrc.bankS3_1 55035), 10)
  | 48 => ((RescueSrc.bankS3_2 124174), 35)
  | 49 => ((RescueSrc.bankS3_3 289796), 90)
  | 50 => ((RescueSrc.bankS3_4 612590), 185)
  | 51 => ((RescueSrc.bankS3_0 22634), 0)
  | 52 => ((RescueSrc.bankS3_1 44098), 10)
  | 53 => ((RescueSrc.bankS3_2 136347), 45)
  | 54 => ((RescueSrc.bankS3_3 496775), 120)
  | 55 => ((RescueSrc.bankS3_4 802052), 220)
  | 56 => ((RescueSrc.bankS3_5 866840), 300)
  | 57 => ((RescueSrc.bankS3_0 34237), 0)
  | 58 => ((RescueSrc.bankS3_1 87358), 20)
  | 59 => ((RescueSrc.bankS3_2 199342), 60)
  | 60 => ((RescueSrc.bankS3_3 447149), 145)
  | 61 => ((RescueSrc.bankS3_4 737768), 250)
  | 62 => ((RescueSrc.bankS3_0 24352), 0)
  | 63 => ((RescueSrc.bankS3_1 62002), 20)
  | 64 => ((RescueSrc.bankS3_2 141261), 60)
  | 65 => ((RescueSrc.bankS3_3 316566), 145)
  | 66 => ((RescueSrc.bankS3_4 584883), 275)
  | 67 => ((RescueSrc.bankS3_5 788006), 380)
  | 68 => ((RescueSrc.bankS3_0 20627), 0)
  | 69 => ((RescueSrc.bankS3_1 48312), 20)
  | 70 => ((RescueSrc.bankS3_2 107799), 65)
  | 71 => ((RescueSrc.bankS3_3 239229), 165)
  | 72 => ((RescueSrc.bankS3_4 424900), 300)
  | 73 => ((RescueSrc.bankS3_5 595547), 420)
  | _ => (bankK3, 20)

def finStage (idx : Fin 5) : P1_7.Bank × ℕ :=
  match idx.val with
  | 0 => ((RescueSrc.bankS2_5 309122), 155)
  | 1 => ((RescueSrc.bankS2_5 286981), 175)
  | 2 => ((RescueSrc.bankS3_5 791277), 340)
  | 3 => ((RescueSrc.bankS3_5 409079), 340)
  | 4 => ((RescueSrc.bankS3_4 240494), 270)
  | _ => (bankK3, 20)

def stageOfId : StageId → P1_7.Bank × ℕ
  | .h0 k => (helperBank k, 0)
  | .hR k => (helperBank k, helperReserve k)
  | .p4 => (HelperForbid.reqP4_20.bank, 20)
  | .w4 => (PairBanks.reqW4.bank, 401)
  | .d4 => (PairBanks.reqD4.bank, 555)
  | .w5 => (RescueSrc.bankPW5H, 450)
  | .d5 => (RescueSrc.bankPD5H, 600)
  | .k3 => (bankK3, 20)
  | .solo idx => soloStage idx
  | .fin idx => finStage idx

def stageAllowed (amask : ℕ) (p4 pw pd u5 : Bool) : StageId → Bool
  | .h0 k => ((amask >>> k.val) &&& 1) == 1
  | .hR k => ((amask >>> k.val) &&& 1) == 1
  | .p4 => p4
  | .w4 => pw && !u5
  | .d4 => pd && !u5
  | .w5 => pw && u5
  | .d5 => pd && u5
  | _ => false

theorem avoids_helper_res0 {h : ℕ} (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet}
    (hav : ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape
      (Lower6960.HelperSource.cutoffCount (helperBank k).shape 179720 h 0 - 1), ¬ G ∣ Q := by
  obtain ⟨Q, hQ, hnd⟩ := hav
  refine ⟨Q, K1_14_1.evaluated_mono Crt word rfl rfl rfl le_rfl ?_ hQ, hnd⟩
  fin_cases k <;> dsimp [helperCutoff, helperBank, Helper5.bankAt, helperReserve,
    Lower6960.HelperSource.cutoffCount] <;> omega

theorem avoids_helper_resR {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet}
    (hav : ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape
      (Lower6960.HelperSource.cutoffCount (helperBank k).shape 179720 h (helperReserve k) - 1), ¬ G ∣ Q := by
  have hcut : Lower6960.HelperSource.cutoffCount (helperBank k).shape 179720 h (helperReserve k) - 1 =
      helperCutoff k h := by fin_cases k <;> rfl
  rw [hcut]; exact hav

theorem avoids_stageAllowed {h : ℕ} (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (amask : ℕ) (p4 pw pd u5 : Bool)
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q)
    (hp4 : p4 = true → ∃ Q ∈ evaluated Crt word HelperForbid.reqP4_20.bank.shape
      (Lower6960.HelperSource.cutoffCount HelperForbid.reqP4_20.bank.shape 179720 h 20 - 1), ¬ G ∣ Q)
    (hw4 : (pw && !u5) = true → ∃ Q ∈ evaluated Crt word PairBanks.reqW4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179720 h 401 - 1), ¬ G ∣ Q)
    (hd4 : (pd && !u5) = true → ∃ Q ∈ evaluated Crt word PairBanks.reqD4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179720 h 555 - 1), ¬ G ∣ Q)
    (hw5 : (pw && u5) = true → ∃ Q ∈ evaluated Crt word RescueSrc.bankPW5H.shape
      (Lower6960.HelperSource.cutoffCount RescueSrc.bankPW5H.shape 179720 h 450 - 1), ¬ G ∣ Q)
    (hd5 : (pd && u5) = true → ∃ Q ∈ evaluated Crt word RescueSrc.bankPD5H.shape
      (Lower6960.HelperSource.cutoffCount RescueSrc.bankPD5H.shape 179720 h 600 - 1), ¬ G ∣ Q)
    {sid : StageId} (hal : stageAllowed amask p4 pw pd u5 sid = true) :
    ∃ Q ∈ evaluated Crt word (stageOfId sid).1.shape
      (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179720 h (stageOfId sid).2 - 1), ¬ G ∣ Q := by
  cases sid with
  | h0 k => exact avoids_helper_res0 hi Crt word k (hH k (by simpa [stageAllowed] using hal))
  | hR k => exact avoids_helper_resR Crt word k (hH k (by simpa [stageAllowed] using hal))
  | p4 => exact hp4 hal
  | w4 => exact hw4 hal
  | d4 => exact hd4 hal
  | w5 => exact hw5 hal
  | d5 => exact hd5 hal
  | k3 => simp [stageAllowed] at hal
  | solo _ => simp [stageAllowed] at hal
  | fin _ => simp [stageAllowed] at hal

theorem avoids_k3_of_ge {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (ha2 : 2 ≤ jetDegree G) (ha7 : jetDegree G ≤ 7)
    (hw : jetDegree G * 128746 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : (jetDegree G = 2 ∧ 41 ≤ seedDegree G) ∨ (jetDegree G = 3 ∧ 37 ≤ seedDegree G) ∨
          (jetDegree G = 4 ∧ 26 ≤ seedDegree G) ∨ (jetDegree G = 5 ∧ 12 ≤ seedDegree G) ∨
          (6 ≤ jetDegree G ∧ 1 ≤ seedDegree G)) :
    ∃ Q ∈ evaluated Crt word bankK3.shape
      (Lower6960.HelperSource.cutoffCount bankK3.shape 179720 h 20 - 1), ¬ G ∣ Q := by
  rcases hs with ⟨ha, hsd⟩ | ⟨ha, hsd⟩ | ⟨ha, hsd⟩ | ⟨ha, hsd⟩ | ⟨ha, hsd⟩
  · exact avoid_K3_a2_uncond lo hi Crt word M irr sl us (by omega) (by rw [ha] at hw; exact hw) hsd
  · exact HelperForbid.avoid_K3_a3 lo hi Crt word M irr sl us (by omega) (by rw [ha] at hw; exact hw) hsd
  · exact HelperForbid.avoid_K3_a4 lo hi Crt word M irr sl us (by omega) (by rw [ha] at hw; exact hw) hsd
  · exact HelperForbid.avoid_K3_a5 lo hi Crt word M irr sl us (by omega) (by rw [ha] at hw; exact hw) hsd
  · exact HelperForbid.avoid_K3_a6 lo hi Crt word M irr sl us ha (by
      have h6 : 772475 ≤ jetDegree G * 128746 - 1 := by omega
      exact h6.trans hw) hsd

/-! ### 4. Certified Entries (`EarlyEntry` & `NormalEntry`) -/

structure EarlyEntry where
  ids : List StageId
  a : ℕ
  s : ℕ
  stop : ℕ
  fee : ℕ
  lossCap : ℕ
  ptCap : ℕ
  c0 : ℕ
  c1 : ℕ
  eStop : ℕ
  vStop : ℕ
  totalCap : ℕ
  τNum : ℕ
  τDen : ℕ
  scaleNum : ℕ
  scaleDen : ℕ

def EarlyEntry.toSpec (e : EarlyEntry) : EarlySpec :=
  ⟨e.ids.map stageOfId, e.a, e.s, e.stop, e.fee, e.lossCap, e.ptCap, e.c0, e.c1,
   e.eStop, e.vStop, e.totalCap, e.τNum, e.τDen, e.scaleNum, e.scaleDen⟩

def EarlyEntry.ok (e : EarlyEntry) : Bool := e.toSpec.ok

structure NormalEntry where
  ids : List StageId
  a : ℕ
  s : ℕ
  fee : ℕ
  lossCap : ℕ
  ptCap : ℕ
  eStop : ℕ
  vStop : ℕ
  τNum : ℕ
  τDen : ℕ
  scaleNum : ℕ
  scaleDen : ℕ

def NormalEntry.toSpec (e : NormalEntry) : NormalSpec :=
  ⟨e.ids.map stageOfId, e.a, e.s, e.fee, e.lossCap, e.ptCap, e.eStop, e.vStop,
   e.τNum, e.τDen, e.scaleNum, e.scaleDen⟩

def NormalEntry.ok (e : NormalEntry) : Bool := e.toSpec.ok

/-! ### 5. All 1,278 Certified `EarlyEntry` Records (Batched `decide +kernel`) -/

private def eBatch_0 : List EarlyEntry := [
  ⟨[.solo 6, .solo 7, .solo 8, .solo 9, .solo 10], 3, 5, 4, 40852944909051535, 40165771879199262, 525181786575, 3092341676520, 1274965815723, 232, 10706, 59795170613939041, 10, 10, 1, 1⟩,
  ⟨[.solo 11, .solo 12, .solo 13, .solo 14, .solo 15], 3, 8, 4, 31291797978628896, 30729439417914705, 427352205402, 4848539870601, 1272977289495, 210, 9363, 65770637751612003, 9, 10, 1, 2⟩,
  ⟨[.solo 16, .solo 17, .solo 18, .solo 19, .solo 20], 3, 11, 4, 27596745031440793, 27103933660754993, 388067354649, 6828482156472, 1325197904508, 193, 8489, 75139559625863173, 9, 10, 1, 2⟩,
  ⟨[.solo 21, .solo 22, .solo 23, .solo 24, .solo 25], 3, 14, 4, 21663913834122723, 21239341944174973, 282186216585, 7162031265480, 1129613905836, 193, 7169, 78719177396268015, 9, 10, 1, 2⟩,
  ⟨[.solo 31, .solo 32, .solo 33, .solo 34, .solo 35], 3, 17, 4, 16580058784381852, 16221304542203402, 194701257325, 6878517115247, 938514820993, 193, 5883, 78770425197381051, 8, 10, 1, 2⟩,
  ⟨[.solo 41, .solo 42, .solo 43, .solo 44, .solo 45], 3, 21, 4, 12551677978401129, 12250679219931500, 128094299019, 6343119562020, 763799091726, 193, 4698, 80401854941202685, 8, 10, 1, 2⟩,
  ⟨[.solo 57, .solo 58, .solo 59, .solo 60, .solo 61], 4, 9, 4, 9809547628400410, 9485492237389573, 119830126049, 2584114312248, 929813380353, 157, 3136, 34063091324246119, 9, 10, 0, 1⟩,
  ⟨[.solo 68, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 7, 1, 5, 5010934535231433, 4699612385554470, 87730131657, 151463407489, 1401632609475, 192, 1429, 5605273802212750, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 3, .hR 4], 7, 1, 2, 654647558483543, 515622742468671, 2613304812, 15408144153, 93450219323, 127, 661, 1811553440158940, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 3, .hR 4], 7, 2, 2, 511015140961312, 402883995566002, 2055267238, 30816129942, 94452355248, 127, 673, 2966881109653018, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4], 7, 1, 2, 398575627405564, 310641850843714, 1652730234, 15408144153, 93450219323, 127, 661, 1555481509080961, 10, 10, 0, 1⟩,
  ⟨[.h0 3, .hR 4], 7, 1, 1, 2091032524714183, 1826542963015819, 4972024571, 15408144153, 93450219323, 127, 661, 3247938406389580, 10, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 2, .hR 4], 7, 4, 2, 538657344868249, 428203640188331, 2144524598, 61632061929, 96456624523, 127, 698, 5845816016354731, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 4], 7, 1, 2, 367726468556117, 279792691994267, 1652730234, 15408144153, 93450219323, 127, 661, 1524632350231514, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 4], 7, 1, 1, 1075626108967289, 936601292952417, 2613304812, 15408144153, 93450219323, 127, 661, 2232531990642686, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 4], 7, 2, 2, 467570592203576, 378643869138992, 1690028895, 30816129942, 94452355248, 127, 673, 2923436560895282, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 4], 7, 2, 1, 893703087538924, 785571942143614, 2055267238, 30816129942, 94452355248, 127, 673, 3349569056230630, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4], 7, 1, 1, 680046781106882, 592113004545032, 1652730234, 15408144153, 93450219323, 127, 661, 1836952662782279, 10, 10, 0, 1⟩,
  ⟨[.h0 4, .hR 4], 7, 1, 1, 8959668196735848, 8362053466558034, 11235173571, 15408144153, 165070772882, 127, 661, 10069232892508746, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3], 7, 2, 3, 306962243329872, 218036461216521, 749077662, 13615108104, 41860946786, 184, 868, 3534840148950280, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3], 7, 2, 2, 410177101705979, 302047100612159, 910965748, 13615108104, 41860946786, 184, 868, 3638055007326387, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3], 7, 1, 2, 293743921779501, 205811066546016, 731401869, 6807589036, 41353068191, 184, 850, 1830124008578303, 10, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 3], 7, 1, 1, 609388289948810, 470364930742235, 1156496515, 6807589036, 43478246716, 184, 850, 2143961975001362, 10, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 3], 7, 2, 2, 324958365804148, 236032583690797, 749077662, 13615108104, 41860946786, 184, 868, 3552836271424556, 10, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 3], 7, 2, 1, 458944372152097, 350814371058277, 910965748, 13615108104, 41860946786, 184, 868, 3686822277772505, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3], 7, 1, 1, 351068912943693, 263136057710208, 731401869, 6807589036, 41353068191, 184, 850, 1887448999742495, 10, 10, 0, 1⟩,
  ⟨[.h0 3, .hR 3], 7, 1, 1, 1907331250241926, 1642844460249453, 2200318680, 6807589036, 73045773986, 184, 850, 3416772537114978, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2], 7, 2, 2, 284930089972563, 196004664249345, 392687529, 7175719278, 27775671496, 234, 1361, 5334549518714143, 10, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2], 7, 2, 1, 390974863624723, 282845295944745, 477551906, 7175719278, 29823995921, 234, 1361, 5437806522823878, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2], 7, 1, 1, 273017644517241, 185085136260432, 384425193, 3587878077, 27499354742, 234, 1339, 2704492069291883, 10, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2], 7, 1, 1, 594198646601630, 455175836036805, 607854765, 3587878077, 43478246716, 234, 1339, 3004277335023086, 10, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .solo 7, .solo 8, .solo 9, .solo 10], 3, 5, 5, 4274124771353868, 4231953671620331, 32118558525, 3092341676520, 1274965815723, 232, 2564, 8933112394737768, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 12, .solo 13, .solo 14, .solo 15], 3, 8, 5, 4947487643816445, 4902387028734335, 34043249295, 4848539870601, 1272977289495, 210, 2684, 15556977075807561, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 17, .solo 18, .solo 19, .solo 20], 3, 10, 5, 5529998101747119, 5482943225014349, 36577794753, 6207712501410, 1317593755566, 193, 2764, 20358843315645545, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 22, .solo 23, .solo 24, .solo 25], 3, 13, 5, 5345102714583853, 5295124200730380, 32624257653, 6650457415875, 1122009737355, 193, 2884, 28480228346446183, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 27, .solo 28, .solo 29, .solo 30], 3, 14, 5, 4916950344822280, 4865999612998659, 28978675200, 6158956230576, 986316315072, 193, 2924, 31374615144670360, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 32, .solo 33, .solo 34, .solo 35], 3, 16, 5, 4987144156074873, 4934242625204939, 28050616311, 6473899256453, 930910672051, 193, 3004, 37543929665916425, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 37, .solo 38, .solo 39, .solo 40], 3, 17, 5, 4487196331167902, 4433322791253217, 24196108461, 5704037871967, 800339643713, 193, 3044, 40749365652206700, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 42, .solo 43, .solo 44, .solo 45], 3, 19, 5, 4485819001087688, 4429994905853263, 23024322999, 5739013343610, 748590774303, 193, 3124, 47552840097436907, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 47, .solo 48, .solo 49, .solo 50], 3, 20, 5, 3952373198337916, 3895577083566339, 19180307550, 4768140209250, 628901274685, 193, 3164, 51072898709696351, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 47, .solo 48, .solo 49, .solo 50], 3, 21, 5, 4104370997773768, 4046598596052279, 19603704861, 5006547372860, 636505443166, 193, 3204, 54753675132673560, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 58, .solo 59, .solo 60, .solo 61], 4, 9, 5, 3558868073053404, 3500345874423099, 21522725193, 2584114312248, 929813380353, 157, 2724, 24825788942871597, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 63, .solo 64, .solo 65, .solo 66, .solo 67], 4, 15, 6, 4654272927794196, 4589864613410049, 26888686221, 4600128442092, 1084787788344, 150, 2380, 38937183430542036, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 5, 7, 6, 2631411767750418, 2562400903234573, 20720847711, 1622421296938, 1003987142029, 156, 1539, 15044441870932407, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 5, 10, 6, 3068676400533543, 2996710935326803, 22162403595, 2317743859130, 1036938510557, 156, 1594, 22731287690961925, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 5, 11, 6, 3216811511310702, 3143861179206997, 22642922223, 2549517649496, 1047922281251, 156, 1612, 25474414677100330, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 6, 6, 6, 3023378512075629, 2942903586732194, 23711772546, 1390647506572, 1224777757248, 174, 1521, 15689581573755717, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 7, 1, 6, 2646366761104378, 2558409856649893, 24780622869, 151463407489, 1401632609475, 192, 1429, 3240706028085695, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 7, 2, 6, 2826396078377772, 2737445784200586, 25261141497, 463551154014, 1412616408392, 192, 1448, 6071832603395372, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 7, .solo 8, .solo 9, .solo 10], 3, 5, 5, 4318950300119020, 4267844723531750, 38935447350, 3092341676520, 1274965815723, 232, 2564, 8977937923502920, 5, 10, 1, 2⟩
]
private theorem eBatch_0_ok : eBatch_0.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_1 : List EarlyEntry := [
  ⟨[.h0 1, .hR 1, .solo 12, .solo 13, .solo 14, .solo 15], 3, 8, 5, 4998080172670534, 4943539772747564, 41190696594, 4848539870601, 1272977289495, 210, 2684, 15607569604661650, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 17, .solo 18, .solo 19, .solo 20], 3, 10, 5, 5584551172136116, 5527719376336618, 44207848818, 6207712501410, 1317593755566, 193, 2764, 20413396386034542, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 22, .solo 23, .solo 24, .solo 25], 3, 13, 5, 5405716661384602, 5345457130993018, 39374354448, 6650457415875, 1122009737355, 193, 2884, 28540842293246932, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 27, .solo 28, .solo 29, .solo 30], 3, 14, 5, 4979642803503730, 4918243496104658, 34961999784, 6158956230576, 986316315072, 193, 2924, 31437307603351810, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 32, .solo 33, .solo 34, .solo 35], 3, 16, 5, 5054063975663662, 4990377434631092, 33816908978, 6473899256453, 930910672051, 193, 3004, 37610849485505214, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 37, .solo 38, .solo 39, .solo 40], 3, 17, 5, 4556263651741128, 4491437574156164, 29164099220, 5704037871967, 800339643713, 193, 3044, 40818432972779926, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 42, .solo 43, .solo 44, .solo 45], 3, 19, 5, 4559251687450458, 4492138658960916, 27736279494, 5739013343610, 748590774303, 193, 3124, 47626272783799677, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 47, .solo 48, .solo 49, .solo 50], 3, 20, 5, 4028022419441480, 3959769831656780, 23106212500, 4768140209250, 628901274685, 193, 3164, 51148547930799915, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 47, .solo 48, .solo 49, .solo 50], 3, 21, 5, 4182260627767194, 4112863347166736, 23609666106, 5006547372860, 636505443166, 193, 3204, 54831564762666986, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 58, .solo 59, .solo 60, .solo 61], 4, 9, 5, 3627202738614026, 3556379690527284, 26065339486, 2584114312248, 929813380353, 157, 2724, 24894123608432219, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 63, .solo 64, .solo 65, .solo 66, .solo 67], 4, 15, 6, 4736631840979222, 4658911657794980, 32495786866, 4600128442092, 1084787788344, 150, 2380, 39019542343727062, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 5, 7, 6, 2710416837108093, 2626746557423093, 25137154792, 1622421296938, 1003987142029, 156, 1539, 15123446940290082, 7, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 5, 10, 6, 3155376319374191, 3068246183224369, 26857055950, 2317743859130, 1036938510557, 156, 1594, 22817987609802573, 6, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 5, 11, 6, 3306122826068202, 3217839404430106, 27430356336, 2549517649496, 1047922281251, 156, 1612, 25563725991857830, 6, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 6, 6, 6, 3114748024220874, 3017086005293606, 28788664824, 1390647506572, 1224777757248, 174, 1521, 15780951085900962, 8, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 7, 1, 6, 2737435434245104, 2630437432157344, 30146973312, 151463407489, 1401632609475, 192, 1429, 3331774701226421, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 7, 2, 6, 2920418519063850, 2812258708662080, 30720273698, 463551154014, 1412616408392, 192, 1448, 6165855044081450, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .solo 7, .solo 8, .solo 9, .solo 10], 3, 5, 4, 9472618250146499, 9430447150412962, 32118558525, 3092341676520, 1274965815723, 232, 6319, 20718876691025614, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 12, .solo 13, .solo 14, .solo 15], 3, 8, 4, 10558537394047629, 10513436778965519, 34043249295, 4848539870601, 1272977289495, 210, 6613, 35209451813275986, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 17, .solo 18, .solo 19, .solo 20], 3, 10, 4, 11584259899124366, 11537205022391596, 36577794753, 6207712501410, 1317593755566, 193, 6809, 45589902855078722, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 22, .solo 23, .solo 24, .solo 25], 3, 13, 4, 10955844477913398, 10905865964059925, 32624257653, 6650457415875, 1122009737355, 193, 7103, 62586025024878383, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 27, .solo 28, .solo 29, .solo 30], 3, 14, 4, 9341622441247276, 9290671709423655, 28978675200, 6158956230576, 986316315072, 193, 6240, 60654439585284796, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 32, .solo 33, .solo 34, .solo 35], 3, 16, 4, 8930991038498424, 8878089507628490, 28050616311, 6473899256453, 930910672051, 193, 5850, 66426187942002398, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 37, .solo 38, .solo 39, .solo 40], 3, 17, 4, 7315357920116679, 7261484380201994, 24196108461, 5704037871967, 800339643713, 193, 4993, 62091143565162848, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 42, .solo 43, .solo 44, .solo 45], 3, 19, 4, 6914365140973166, 6858541045738741, 23024322999, 5739013343610, 748590774303, 193, 4631, 66200434673942876, 1, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 47, .solo 48, .solo 49, .solo 50], 3, 20, 4, 5455063644930709, 5398267530159132, 19180307550, 4768140209250, 628901274685, 193, 3854, 60502314585150494, 1, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 47, .solo 48, .solo 49, .solo 50], 3, 21, 4, 5655978517065665, 5598206115344176, 19603704861, 5006547372860, 636505443166, 193, 3888, 64572277341255721, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 58, .solo 59, .solo 60, .solo 61], 4, 9, 4, 4895647738087167, 4837125539456862, 21522725193, 2584114312248, 929813380353, 157, 3136, 29149191433932876, 5, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 63, .solo 64, .solo 65, .solo 66, .solo 67], 4, 15, 5, 5280437580549896, 5216029266165749, 26888686221, 4600128442092, 1084787788344, 150, 2380, 39563348083297736, 3, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 5, 7, 5, 2980608596290953, 2911597731775108, 20720847711, 1622421296938, 1003987142029, 156, 1539, 15393638699472942, 6, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 5, 10, 5, 3491311242199582, 3419345776992842, 22162403595, 2317743859130, 1036938510557, 156, 1594, 23153922532627964, 5, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 5, 11, 5, 3664419701307853, 3591469369204148, 22642922223, 2549517649496, 1047922281251, 156, 1612, 25922022867097481, 4, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 6, 6, 5, 3419912832846668, 3339437907503233, 23711772546, 1390647506572, 1224777757248, 174, 1521, 16086115894526756, 7, 10, 0, 1⟩,
  ⟨[.h0 0, .solo 69, .solo 70, .solo 71, .solo 72, .solo 73], 7, 1, 5, 2961436402289385, 2873479497834900, 24780622869, 151463407489, 1401632609475, 192, 1429, 3555775669270702, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w4, .d4], 2, 18, 5, 773093628811685, 722328429519529, 16033318800, 4203130800000, 308467432600, 30, 690, 5668688779259645, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w4, .d4], 3, 10, 5, 782867332858491, 726062797641811, 16947266000, 2335074000000, 508660553000, 36, 626, 4718235219141211, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w4, .d4], 4, 9, 5, 1004179319709704, 933361551103048, 20785859400, 2101566600000, 738003737700, 42, 618, 6029654041038014, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w4, .d4], 5, 7, 5, 1156932190525812, 1073262841349404, 24206646200, 1634552400000, 963182117800, 48, 602, 5960920620528316, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w4, .d4], 6, 6, 5, 1340339870501936, 1242678594999892, 28045239600, 1401045600000, 1192525313200, 53, 595, 6252669650610064, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .w4, .d4], 2, 18, 5, 717244711064789, 674902751325672, 13345615800, 4203130800000, 308467432600, 30, 690, 5612839861512749, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .w4, .d4], 3, 10, 5, 725002835731220, 677970516362203, 14020431000, 2335074000000, 508660553000, 36, 626, 4660370722013940, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .w4, .d4], 4, 9, 5, 931218463475278, 872700622562266, 17165007900, 2101566600000, 738003737700, 42, 618, 5956693184803588, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .w4, .d4], 5, 7, 5, 1071998100582069, 1002988000152235, 19956761700, 1634552400000, 963182117800, 48, 602, 5875986530584573, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .w4, .d4], 6, 6, 5, 1242009926184507, 1161535611275018, 23101338600, 1401045600000, 1192525313200, 53, 595, 6154339706292635, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w5, .d5], 7, 6, 5, 1207369380913165, 1094567913419197, 27437311400, 1186218608000, 1211321691000, 53, 373, 5049291648574581, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .w5, .d5], 7, 1, 5, 820300154352319, 732346991741053, 21038779650, 151463407489, 1190403341250, 53, 339, 1032901286012341, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .w4, .d4], 2, 18, 4, 987596249504117, 921289031981777, 20940193800, 4203130800000, 308467432600, 30, 690, 5883191399952077, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .w4, .d4], 3, 10, 4, 963894116555144, 889900299551761, 22081641000, 2335074000000, 508660553000, 36, 626, 4899262002837864, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .w4, .d4], 4, 9, 4, 1226563175814577, 1134387319575902, 27064296900, 2101566600000, 738003737700, 42, 618, 6252037897142887, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .w4, .d4], 5, 7, 4, 1391000257324594, 1282164234997822, 31498208700, 1634552400000, 963182117800, 48, 602, 6194988687327098, 9, 10, 1, 2⟩
]
private theorem eBatch_1_ok : eBatch_1.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_2 : List EarlyEntry := [
  ⟨[.h0 2, .hR 3, .hR 4, .w4, .d4], 6, 6, 4, 1596533831356104, 1469537076858380, 36480864600, 1401045600000, 1192525313200, 53, 595, 6508863611464232, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .w5, .d5], 7, 1, 4, 1132328744432343, 993273275167133, 33266555150, 151463407489, 1190403341250, 53, 339, 1344929876092365, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4], 2, 18, 3, 312580092267788, 261829561261084, 1365033348, 277343585838, 33446699276, 66, 869, 8242399821636644, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4], 3, 10, 3, 298415848627981, 241626971814839, 1288862462, 154079857890, 40837568374, 78, 771, 6107373623081527, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4], 4, 9, 3, 369360917860036, 298562410020444, 1525092336, 138671872101, 55243418238, 91, 759, 7639009363777828, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4], 5, 7, 3, 416415414094280, 332768554870542, 1716693530, 107855940114, 68647095161, 103, 734, 7344986157180224, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4], 6, 6, 3, 475478054783450, 377842871597602, 1952923404, 92447993916, 83052947600, 115, 722, 7593211415629750, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .w4, .d4], 2, 18, 5, 732241045758292, 689899086019175, 13345615800, 4203130800000, 308467432600, 30, 690, 5627836196206252, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .w4, .d4], 3, 10, 5, 736860329583250, 689828010214233, 14020431000, 2335074000000, 508660553000, 36, 626, 4672228215865970, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .w4, .d4], 4, 9, 5, 946487625043044, 887969784130032, 17165007900, 2101566600000, 738003737700, 42, 618, 5971962346371354, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .w4, .d4], 5, 7, 5, 1089155169395289, 1020145068965455, 19956761700, 1634552400000, 963182117800, 48, 602, 5893143599397793, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .w4, .d4], 6, 6, 5, 1261480263638764, 1181005948729275, 23101338600, 1401045600000, 1192525313200, 53, 595, 6173810043746892, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .w4, .d4], 2, 18, 6, 692025957152451, 649683997413334, 13345615800, 4203130800000, 308467432600, 30, 690, 5587621107600411, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .w4, .d4], 3, 10, 6, 713936903018835, 666904583649818, 14020431000, 2335074000000, 508660553000, 36, 626, 4649304789301555, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .w4, .d4], 4, 9, 6, 923488512207237, 864970671294225, 17165007900, 2101566600000, 738003737700, 42, 618, 5948963233535547, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .w4, .d4], 5, 7, 6, 1071108194518901, 1002098094089067, 19956761700, 1634552400000, 963182117800, 48, 602, 5875096624521405, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .w4, .d4], 6, 6, 6, 1246066901228974, 1165592586319485, 23101338600, 1401045600000, 1192525313200, 53, 595, 6158396681337102, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .w4, .d4], 2, 18, 5, 802645231096205, 760303271357088, 13345615800, 4203130800000, 308467432600, 30, 690, 5698240381544165, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .w4, .d4], 3, 10, 5, 797657383932662, 750625064563645, 14020431000, 2335074000000, 508660553000, 36, 626, 4733025270215382, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .w4, .d4], 4, 9, 5, 1020503695240853, 961985854327841, 17165007900, 2101566600000, 738003737700, 42, 618, 6045978416569163, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .w4, .d4], 5, 7, 5, 1169586035099095, 1100575934669261, 19956761700, 1634552400000, 963182117800, 48, 602, 5973574465101599, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .w4, .d4], 6, 6, 5, 1351671180561246, 1271196865651757, 23101338600, 1401045600000, 1192525313200, 53, 595, 6264000960669374, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .d4], 2, 18, 4, 863886767492897, 813121568200741, 16033318800, 4203130800000, 308467432600, 30, 869, 6680293380077641, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .d4], 3, 10, 4, 867723650607761, 810919115391081, 16947266000, 2335074000000, 508660553000, 36, 771, 5607812233857881, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .d4], 4, 9, 4, 1110019022756278, 1039201254149622, 20785859400, 2101566600000, 738003737700, 42, 759, 7184659822314874, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .d4], 5, 7, 4, 1273209289057057, 1189539939880649, 24206646200, 1634552400000, 963182117800, 48, 734, 7069656180049337, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .d4], 6, 6, 4, 1471262332516521, 1373601057014477, 28045239600, 1401045600000, 1192525313200, 53, 722, 7386272792501849, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .w4], 2, 18, 4, 501878063524690, 459543632345573, 5817055800, 1541147960000, 160576752600, 42, 690, 6149760443582938, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .w4], 3, 10, 4, 464901403564752, 417877450655735, 5653971000, 856193800000, 212882233000, 50, 626, 4838723903824872, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .w4], 4, 9, 4, 578813749279557, 520306317706545, 6755667900, 770574420000, 294337397700, 58, 618, 6118339290645003, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .w4], 5, 7, 4, 646530656367740, 577532836017906, 7676681700, 599335880000, 371628137800, 66, 602, 5979125006867532, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .w4], 6, 6, 4, 736011346324009, 655551354374520, 8778378600, 513716720000, 453083313200, 74, 595, 6239053674393433, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .w4], 2, 18, 4, 516874398218193, 474539967039076, 5817055800, 1541147960000, 160576752600, 42, 690, 6164756778276441, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .w4], 3, 10, 4, 476758897416782, 429734944507765, 5653971000, 856193800000, 212882233000, 50, 626, 4850581397676902, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .w4], 4, 9, 4, 594082910847322, 535575479274310, 6755667900, 770574420000, 294337397700, 58, 618, 6133608452212768, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .w4], 5, 7, 4, 663687725180961, 594689904831127, 7676681700, 599335880000, 371628137800, 66, 602, 5996282075680753, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .w4], 6, 6, 4, 755481683778267, 675021691828778, 8778378600, 513716720000, 453083313200, 74, 595, 6258524011847691, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .w4], 2, 18, 5, 481131895491584, 438797464312467, 5817055800, 1541147960000, 160576752600, 40, 690, 6033950413014784, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .w4], 3, 10, 5, 457036033301621, 410012080392604, 5653971000, 856193800000, 212882233000, 48, 626, 4802278862353541, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .w4], 4, 9, 5, 574608516048871, 516101084475859, 6755667900, 770574420000, 294337397700, 55, 618, 6079640929222354, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .w4], 5, 7, 5, 648883252705639, 579885432355805, 7676681700, 599335880000, 371628137800, 63, 602, 5961010931275883, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .w4], 6, 6, 5, 743277085600800, 662817093651311, 8778378600, 513716720000, 453083313200, 70, 595, 6226563960847120, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .w4], 2, 18, 4, 587278583556105, 544944152376988, 5817055800, 1541147960000, 160576752600, 42, 690, 6235160963614353, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .w4], 3, 10, 4, 537555951766194, 490531998857177, 5653971000, 856193800000, 212882233000, 50, 626, 4911378452026314, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .w4], 4, 9, 4, 668098981045132, 609591549472120, 6755667900, 770574420000, 294337397700, 58, 618, 6207624522410578, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .w4], 5, 7, 4, 744118590884766, 675120770534932, 7676681700, 599335880000, 371628137800, 66, 602, 6076712941384558, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .w4], 6, 6, 4, 845672600700748, 765212608751259, 8778378600, 513716720000, 453083313200, 74, 595, 6348714928770172, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w4], 2, 18, 4, 557725479511585, 506969310539429, 7002998800, 1541147960000, 160576752600, 42, 690, 6205607859569833, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w4], 3, 10, 4, 522764158392024, 465969731935344, 6838506000, 856193800000, 212882233000, 50, 626, 4896586658652144, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w4], 4, 9, 4, 651772412533983, 580967246247327, 8183539400, 770574420000, 294337397700, 58, 618, 6191297953899429, 8, 10, 1, 1⟩
]
private theorem eBatch_2_ok : eBatch_2.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_3 : List EarlyEntry := [
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w4], 5, 7, 4, 731462132671483, 647807677215075, 9312926200, 599335880000, 371628137800, 66, 602, 6064056483171275, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w4], 6, 6, 4, 834338226321439, 736694338099395, 10657959600, 513716720000, 453083313200, 74, 595, 6337380554390863, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .d4], 2, 18, 4, 808037849746001, 765695890006884, 13345615800, 4203130800000, 308467432600, 30, 869, 6624444462330745, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .d4], 3, 10, 4, 809859153480490, 762826834111473, 14020431000, 2335074000000, 508660553000, 36, 771, 5549947736730610, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .d4], 4, 9, 4, 1037058166521852, 978540325608840, 17165007900, 2101566600000, 738003737700, 42, 759, 7111698966080448, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .d4], 5, 7, 4, 1188275199113314, 1119265098683480, 19956761700, 1634552400000, 963182117800, 48, 734, 6984722090105594, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .d4], 6, 6, 4, 1372932388199091, 1292458073289602, 23101338600, 1401045600000, 1192525313200, 53, 722, 7287942848184419, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4], 2, 18, 3, 256733630118321, 214403883067228, 1132927776, 277343585838, 33446699276, 66, 869, 8186553359487177, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4], 3, 10, 3, 240554054787675, 193534690535231, 1065314427, 154079857890, 40837568374, 78, 771, 6049511829241221, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4], 4, 9, 3, 296403416176479, 237901481479662, 1258791705, 138671872101, 55243418238, 91, 759, 7566051862094271, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4], 5, 7, 3, 331485272311829, 262493713673373, 1414970322, 107855940114, 68647095161, 103, 734, 7260056015397773, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4], 6, 6, 3, 377152709891217, 296699887872728, 1608447600, 92447993916, 83052947600, 115, 722, 7494886070737517, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .d4], 2, 18, 4, 823034184439504, 780692224700387, 13345615800, 4203130800000, 308467432600, 30, 869, 6639440797024248, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .d4], 3, 10, 4, 821716647332520, 774684327963503, 14020431000, 2335074000000, 508660553000, 36, 771, 5561805230582640, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .d4], 4, 9, 4, 1052327328089617, 993809487176605, 17165007900, 2101566600000, 738003737700, 42, 759, 7126968127648213, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .d4], 5, 7, 4, 1205432267926535, 1136422167496701, 19956761700, 1634552400000, 963182117800, 48, 734, 7001879158918815, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .d4], 6, 6, 4, 1392402725653349, 1311928410743860, 23101338600, 1401045600000, 1192525313200, 53, 722, 7307413185638677, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4], 2, 18, 3, 271729964811823, 229400217760730, 1132927776, 277343585838, 33446699276, 66, 869, 8201549694180679, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4], 3, 10, 3, 252411548639705, 205392184387261, 1065314427, 154079857890, 40837568374, 78, 771, 6061369323093251, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4], 4, 9, 3, 311672577744244, 253170643047427, 1258791705, 138671872101, 55243418238, 91, 759, 7581321023662036, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4], 5, 7, 3, 348642341125049, 279650782486593, 1414970322, 107855940114, 68647095161, 103, 734, 7277213084210993, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4], 6, 6, 3, 396623047345474, 316170225326985, 1608447600, 92447993916, 83052947600, 115, 722, 7514356408191774, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .d4], 2, 18, 5, 718485337920998, 676143378181881, 13345615800, 4203130800000, 308467432600, 30, 869, 6534891950505742, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .d4], 3, 10, 5, 756714177262495, 709681857893478, 14020431000, 2335074000000, 508660553000, 36, 771, 5496802760512615, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .d4], 4, 9, 5, 985752836696818, 927234995783806, 17165007900, 2101566600000, 738003737700, 42, 759, 7060393636255414, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .d4], 5, 7, 5, 1149056684949339, 1080046584519505, 19956761700, 1634552400000, 963182117800, 48, 734, 6945503575941619, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .d4], 6, 6, 5, 1340333423149372, 1259859108239883, 23101338600, 1401045600000, 1192525313200, 53, 722, 7255343883134700, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4], 2, 18, 4, 268653998077721, 226324251026628, 1132927776, 277343585838, 33446699276, 40, 869, 6929784600762741, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4], 3, 10, 4, 254185654079046, 207166289826602, 1065314427, 154079857890, 40837568374, 48, 771, 5613384942146292, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4], 4, 9, 4, 314559449594451, 256057514897634, 1258791705, 138671872101, 55243418238, 55, 759, 7147541865484323, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4], 5, 7, 4, 353574190951128, 284582632312672, 1414970322, 107855940114, 68647095161, 63, 734, 6989596777380992, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4], 6, 6, 4, 403344637175485, 322891815156996, 1608447600, 92447993916, 83052947600, 70, 722, 7279872061088085, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .d4], 2, 18, 4, 1015840368825629, 973498409086512, 13345615800, 4203130800000, 308467432600, 30, 1148, 8267478254796757, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .d4], 3, 10, 4, 1005413932905242, 958381613536225, 14020431000, 2335074000000, 508660553000, 36, 1008, 7060804620853802, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .d4], 4, 9, 4, 1283642765455608, 1225124924542596, 17165007900, 2101566600000, 738003737700, 42, 990, 9077130118710630, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .d4], 5, 7, 4, 1464467176733338, 1395457076303504, 19956761700, 1634552400000, 963182117800, 48, 955, 8922530127413046, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .d4], 6, 6, 4, 1687791451774082, 1607317136864593, 23101338600, 1401045600000, 1192525313200, 53, 938, 9308148579897010, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3], 2, 18, 3, 205286984464096, 162957848254769, 522086010, 122535273256, 15949451002, 97, 1148, 11194839824048004, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3], 3, 10, 3, 196680705397476, 149661923818925, 482640534, 68075190680, 18693929038, 114, 1008, 8003650136082012, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3], 4, 9, 3, 242516403810581, 184015160979860, 566925609, 61267671612, 24993569511, 132, 990, 9926207831678819, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3], 5, 7, 3, 273635246942274, 204644469739249, 633534891, 47652650968, 30785315202, 149, 955, 9443072959816956, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3], 6, 6, 3, 312561854633116, 232109923242261, 717819966, 40845149392, 37084956980, 167, 938, 9705750425280404, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .w4, .d4], 2, 18, 5, 730157192199499, 687815232460382, 13345615800, 4203130800000, 308467432600, 30, 690, 5625752342647459, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .w4, .d4], 3, 10, 5, 738920351934725, 691888032565708, 14020431000, 2335074000000, 508660553000, 36, 626, 4674288238217445, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .w4, .d4], 4, 9, 5, 949671625137120, 891153784224108, 17165007900, 2101566600000, 738003737700, 42, 618, 5975146346465430, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .w4, .d4], 5, 7, 5, 1094349076985197, 1025338976555363, 19956761700, 1634552400000, 963182117800, 48, 602, 5898337506987701, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .w4, .d4], 6, 6, 5, 1268453009903129, 1187978694993640, 23101338600, 1401045600000, 1192525313200, 53, 595, 6180782790011257, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .w4], 2, 18, 4, 514790544659400, 472456113480283, 5817055800, 1541147960000, 160576752600, 42, 690, 6162672924717648, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .w4], 3, 10, 4, 478818919768257, 431794966859240, 5653971000, 856193800000, 212882233000, 50, 626, 4852641420028377, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .w4], 4, 9, 4, 597266910941399, 538759479368387, 6755667900, 770574420000, 294337397700, 58, 618, 6136792452306845, 9, 10, 1, 1⟩
]
private theorem eBatch_3_ok : eBatch_3.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_4 : List EarlyEntry := [
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .w4], 5, 7, 4, 668881632770869, 599883812421035, 7676681700, 599335880000, 371628137800, 66, 602, 6001475983270661, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .w4], 6, 6, 4, 762454430042632, 681994438093143, 8778378600, 513716720000, 453083313200, 74, 595, 6265496758112056, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .d4], 2, 18, 4, 820950330880711, 778608371141594, 13345615800, 4203130800000, 308467432600, 30, 869, 6637356943465455, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .d4], 3, 10, 4, 823776669683995, 776744350314978, 14020431000, 2335074000000, 508660553000, 36, 771, 5563865252934115, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .d4], 4, 9, 4, 1055511328183694, 996993487270682, 17165007900, 2101566600000, 738003737700, 42, 759, 7130152127742290, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .d4], 5, 7, 4, 1210626175516442, 1141616075086608, 19956761700, 1634552400000, 963182117800, 48, 734, 7007073066508722, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .d4], 6, 6, 4, 1399375471917714, 1318901157008225, 23101338600, 1401045600000, 1192525313200, 53, 722, 7314385931903042, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4], 2, 18, 3, 269646111253031, 227316364201938, 1132927776, 277343585838, 33446699276, 66, 869, 8199465840621887, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4], 3, 10, 3, 254471570991179, 207452206738735, 1065314427, 154079857890, 40837568374, 78, 771, 6063429345444725, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4], 4, 9, 3, 314856577838321, 256354643141504, 1258791705, 138671872101, 55243418238, 91, 759, 7584505023756113, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4], 5, 7, 3, 353836248714957, 284844690076501, 1414970322, 107855940114, 68647095161, 103, 734, 7282406991800901, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4], 6, 6, 3, 403595793609839, 323142971591350, 1608447600, 92447993916, 83052947600, 115, 722, 7521329154456139, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4], 7, 6, 3, 553482846850790, 440706582886264, 2233781958, 92447993916, 98460893798, 127, 722, 9036662993394886, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .d4], 7, 6, 4, 1730309506556792, 1617503174734624, 32301639600, 1401045600000, 1426032113200, 59, 722, 8813287002567208, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w4], 7, 6, 4, 975666525708268, 862880276886100, 12218639600, 513716720000, 538702473200, 82, 595, 7548701006182220, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w4, .d4], 7, 6, 5, 1576731007698318, 1463924675876150, 32301639600, 1401045600000, 1426032113200, 59, 595, 7455858094719422, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .w4, .d4], 7, 1, 5, 1143234448719269, 1055277490264553, 24834623100, 151463407489, 1405211058100, 59, 555, 1372079965487909, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .w4], 7, 1, 4, 638375159498971, 550433878324255, 9157343100, 85620260000, 517881418100, 82, 555, 1365087764561709, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .d4], 7, 1, 4, 1244083229467495, 1156126271012779, 24834623100, 151463407489, 1405211058100, 59, 661, 1516636178267623, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4], 7, 1, 3, 341250636241372, 253316859679522, 1652730234, 15408144153, 93450219323, 127, 661, 1498156517916769, 10, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .d5], 7, 6, 4, 1545644318593460, 1432842851099492, 27437311400, 1186218608000, 1211321691000, 53, 722, 8770719364053620, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .w5], 7, 1, 4, 526479735899885, 438541342936619, 6269131650, 58377450000, 354445417250, 71, 339, 1029079706777626, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .hR 4, .w5], 7, 6, 4, 834691194530903, 721908647336935, 8517011400, 350261400000, 375363767000, 71, 373, 5124573233332287, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .hR 4, .d5], 7, 1, 4, 1097120496554442, 1009167333943176, 21038779650, 151463407489, 1190403341250, 53, 661, 1511661346192420, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .w4, .d4], 7, 2, 5, 1223098664881091, 1134148444399202, 25187446200, 467017200000, 1409375273400, 59, 563, 2484356883934223, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .w4], 7, 2, 4, 698999033595419, 610064662533530, 9338026200, 171239640000, 522045633400, 82, 563, 2487270694558563, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .d4], 7, 2, 4, 1334493396181977, 1245543175700088, 25187446200, 467017200000, 1409375273400, 59, 673, 2840578251253029, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4], 7, 2, 3, 376714059494218, 287787336429634, 1690028895, 30816129942, 94452355248, 127, 673, 2832580028185924, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .w5, .d5], 7, 2, 5, 890886594338145, 801940211667156, 21349635300, 395407896000, 1194587015500, 53, 346, 1746447680555789, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .w5], 7, 2, 4, 581295279952730, 492363829103741, 6417813300, 116754300000, 358629091500, 71, 346, 1749670124317166, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .hR 4, .d5], 7, 2, 4, 1179997863652697, 1091051480981708, 21349635300, 395407896000, 1194587015500, 53, 673, 2833597528184185, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .w4, .d4], 7, 4, 6, 1345735718304744, 1254798973768509, 25893092400, 934031400000, 1417703693300, 59, 579, 4822156310693699, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .w4], 7, 4, 5, 785580930067715, 694660379231480, 9699392400, 342478180000, 530374053300, 78, 579, 4850204045430929, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .d4], 7, 4, 5, 1451249785770494, 1360313041234259, 25893092400, 934031400000, 1417703693300, 59, 698, 5624107987458265, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4], 7, 4, 4, 427667363968446, 336754747898394, 1764626217, 61632061929, 96456624523, 78, 698, 5619100678286360, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .w4, .d4], 7, 4, 5, 1362303372910132, 1271366628373897, 25893092400, 934031400000, 1417703693300, 59, 579, 4838723965299087, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .w4], 7, 4, 4, 799723088782271, 708802537946036, 9699392400, 342478180000, 530374053300, 82, 579, 4872669787605329, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .d4], 7, 4, 4, 1494789987989812, 1403853243453577, 25893092400, 934031400000, 1417703693300, 59, 698, 5667648189677583, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4], 7, 4, 3, 427852492076027, 336939876005975, 1764626217, 61632061929, 96456624523, 127, 698, 5735011163562509, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .w5, .d5], 7, 4, 6, 1002797748464941, 911864925674506, 21971346600, 790813252000, 1202954353250, 53, 360, 3273503311460914, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .w5], 7, 4, 5, 661664667972103, 570747101351668, 6715176600, 233507850000, 366996429250, 71, 360, 3302269861423374, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .hR 4, .d5], 7, 4, 5, 1288794800449984, 1197861977659549, 21971346600, 790813252000, 1202954353250, 53, 698, 5610202547466889, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .w5, .d5], 7, 4, 5, 1011524478112831, 920591655322396, 21971346600, 790813252000, 1202954353250, 53, 360, 3282230041108804, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .w5], 7, 4, 4, 670391397619993, 579473830999558, 6715176600, 233507850000, 366996429250, 71, 360, 3310996591071264, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 4, .d5], 7, 4, 4, 1325217581610255, 1234284758819820, 21971346600, 790813252000, 1202954353250, 53, 698, 5646625328627160, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .w4, .d4], 7, 2, 5, 1300127734078264, 1211177513596375, 25187446200, 467017200000, 1409375273400, 59, 563, 2561385953131396, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .w4], 7, 2, 4, 776028102792592, 687093731730703, 9338026200, 171239640000, 522045633400, 82, 563, 2564299763755736, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .d4], 7, 2, 4, 1600908659977354, 1511958439495465, 25187446200, 467017200000, 1409375273400, 59, 868, 3541004369807446, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .w5, .d5], 7, 2, 5, 932846274769678, 843899892098689, 21349635300, 395407896000, 1194587015500, 53, 346, 1788407360987322, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .w5], 7, 2, 4, 623254960384264, 534323509535275, 6417813300, 116754300000, 358629091500, 71, 346, 1791629804748700, 9, 10, 1, 1⟩
]
private theorem eBatch_4_ok : eBatch_4.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_5 : List EarlyEntry := [
  ⟨[.h0 0, .hR 1, .hR 2, .hR 3, .d5], 7, 2, 4, 1400379274784645, 1311432892113656, 21349635300, 395407896000, 1194587015500, 53, 855, 3498147200029037, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 3, .hR 4], 2, 18, 2, 527078221849292, 460790163723332, 1780797420, 277343585838, 33446699276, 66, 869, 8456897951218148, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4], 3, 10, 2, 479437887843549, 405464473724789, 1678756377, 154079857890, 40837568374, 78, 771, 6288395662297095, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4], 4, 9, 2, 591738955802070, 499588178493298, 1985366997, 138671872101, 55243418238, 91, 759, 7861387401719862, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4], 5, 7, 2, 650476706235841, 541669948518961, 2233598808, 107855940114, 68647095161, 103, 734, 7579047449321785, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4], 6, 6, 2, 731664167298642, 604701353456090, 2540209428, 92447993916, 83052947600, 115, 722, 7849397528144942, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .d4], 2, 18, 3, 1078389388185329, 1012082170662989, 20940193800, 4203130800000, 308467432600, 30, 869, 6894796000770073, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .d4], 3, 10, 3, 1048750434304414, 974756617301031, 22081641000, 2335074000000, 508660553000, 36, 771, 5788839017554534, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .d4], 4, 9, 3, 1332402878861151, 1240227022622476, 27064296900, 2101566600000, 738003737700, 42, 759, 7407043678419747, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .d4], 5, 7, 3, 1507277355855840, 1398441333529068, 31498208700, 1634552400000, 963182117800, 48, 734, 7303724246848120, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .d4], 6, 6, 3, 1727456293370689, 1600459538872965, 36480864600, 1401045600000, 1192525313200, 53, 722, 7642466753356017, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .w4], 2, 18, 3, 772225329244017, 705929913001677, 9138913800, 1541147960000, 160576752600, 42, 690, 6420107709302265, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .w4], 3, 10, 3, 703787877388677, 629807233845294, 8908181000, 856193800000, 212882233000, 50, 626, 5077610377648797, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .w4], 4, 9, 3, 874152460658856, 781993014720181, 10653996900, 770574420000, 294337397700, 58, 618, 6413678002024302, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .w4], 5, 7, 3, 965525712430266, 856709070863494, 12117448700, 599335880000, 371628137800, 66, 602, 6298120062930058, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .w4], 6, 6, 3, 1090526956855607, 963552819957883, 13863264600, 513716720000, 453083313200, 74, 595, 6593569284925031, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .d4], 7, 1, 3, 1556114025693019, 1417052554438859, 39268544100, 151463407489, 1405211058100, 59, 661, 1828666974493147, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .w4], 7, 1, 3, 950396844084495, 811360161750335, 14479624100, 85620260000, 517881418100, 82, 555, 1677109449147233, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .w4, .d4], 7, 1, 4, 1455265244944793, 1316203773690633, 39268544100, 151463407489, 1405211058100, 59, 555, 1684110761713433, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .d5], 7, 1, 3, 1409149086634466, 1270093617369256, 33266555150, 151463407489, 1190403341250, 53, 661, 1823689936272444, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .hR 4, .w5], 7, 1, 3, 838499741855909, 699467626362699, 9912783150, 58377450000, 354445417250, 71, 339, 1341099712733650, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .w4, .d4], 2, 18, 4, 863901484109995, 813136284817839, 16033318800, 4203130800000, 308467432600, 30, 690, 5759496634557955, 7, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .w4, .d4], 3, 10, 4, 846788808901474, 789984273684794, 16947266000, 2335074000000, 508660553000, 36, 626, 4782156695184194, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .w4, .d4], 4, 9, 4, 1083662531817612, 1012844763210956, 20785859400, 2101566600000, 738003737700, 42, 618, 6109137253145922, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .w4, .d4], 5, 7, 4, 1237921823766212, 1154252474589804, 24206646200, 1634552400000, 963182117800, 48, 602, 6041910253768716, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .w4, .d4], 6, 6, 4, 1428633627818604, 1330972352316560, 28045239600, 1401045600000, 1192525313200, 53, 595, 6340963407926732, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .w4], 2, 18, 3, 648533334809895, 597777165837739, 7002998800, 1541147960000, 160576752600, 42, 690, 6296415714868143, 7, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .w4], 3, 10, 3, 586685634435006, 529891207978326, 6838506000, 856193800000, 212882233000, 50, 626, 4960508134695126, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .w4], 4, 9, 3, 731255624641891, 660450458355235, 8183539400, 770574420000, 294337397700, 58, 618, 6270781166007337, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .w4], 5, 7, 3, 812451765911884, 728797310455476, 9312926200, 599335880000, 371628137800, 66, 602, 6145046116411676, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .w4], 6, 6, 3, 922631983638106, 824988095416062, 10657959600, 513716720000, 453083313200, 74, 595, 6425674311707530, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .d4], 2, 18, 3, 954694622791207, 903929423499051, 16033318800, 4203130800000, 308467432600, 30, 869, 6771101235375951, 7, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .d4], 3, 10, 3, 931645126650744, 874840591434064, 16947266000, 2335074000000, 508660553000, 36, 771, 5671733709900864, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .d4], 4, 9, 3, 1189502234864186, 1118684466257530, 20785859400, 2101566600000, 738003737700, 42, 759, 7264143034422782, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .d4], 5, 7, 3, 1354198922297457, 1270529573121049, 24206646200, 1634552400000, 963182117800, 48, 734, 7150645813289737, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .d4], 6, 6, 3, 1559556089833188, 1461894814331144, 28045239600, 1401045600000, 1192525313200, 53, 722, 7474566549818516, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4], 2, 18, 2, 403387947566098, 352637416559394, 1365033348, 277343585838, 33446699276, 66, 869, 8333207676934954, 7, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4], 3, 10, 2, 362337324670964, 305548447857822, 1288862462, 154079857890, 40837568374, 78, 771, 6171295099124510, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4], 4, 9, 2, 448844129967944, 378045622128352, 1525092336, 138671872101, 55243418238, 91, 759, 7718492575885736, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4], 5, 7, 2, 497405047334680, 413758188110942, 1716693530, 107855940114, 68647095161, 103, 734, 7425975790420624, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4], 6, 6, 2, 563771812100118, 466136628914270, 1952923404, 92447993916, 83052947600, 115, 722, 7681505172946418, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .w4, .d4], 7, 2, 4, 1357404824076842, 1249245103535570, 30630413200, 467017200000, 1409375273400, 59, 563, 2618663043129974, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .w4], 7, 2, 3, 833301767851170, 725161321669898, 11356053200, 171239640000, 522045633400, 82, 563, 2621573428814314, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .d4], 7, 2, 3, 1468799555377727, 1360639834836455, 30630413200, 467017200000, 1409375273400, 59, 673, 2974884410448779, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .w5, .d5], 7, 2, 4, 1025191924211395, 917036870803523, 25963279800, 395407896000, 1194587015500, 53, 346, 1880753010429039, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .w5], 7, 2, 3, 715597383171981, 607460488240109, 7804803800, 116754300000, 358629091500, 71, 346, 1883972227536417, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .hR 4, .d5], 7, 2, 3, 1314303193525948, 1206148140118076, 25963279800, 395407896000, 1194587015500, 53, 673, 2967902858057436, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .w4, .d4], 2, 18, 5, 753775376035572, 703010176743416, 16033318800, 4203130800000, 308467432600, 30, 690, 5649370526483532, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .w4, .d4], 3, 10, 5, 776165122962856, 719360587746176, 16947266000, 2335074000000, 508660553000, 36, 626, 4711533009245576, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .w4, .d4], 4, 9, 5, 1001440406136356, 930622637529700, 20785859400, 2101566600000, 738003737700, 42, 618, 6026915127464666, 8, 10, 1, 1⟩
]
private theorem eBatch_5_ok : eBatch_5.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_6 : List EarlyEntry := [
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .w4, .d4], 5, 7, 5, 1160374901417131, 1076705552240723, 24206646200, 1634552400000, 963182117800, 48, 602, 5964363331419635, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .w4, .d4], 6, 6, 5, 1348698019922928, 1251036744420884, 28045239600, 1401045600000, 1192525313200, 53, 595, 6261027800031056, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .w4], 2, 18, 4, 542879812614705, 492123643642549, 7002998800, 1541147960000, 160576752600, 40, 690, 6095698330137905, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .w4], 3, 10, 4, 519262510945642, 462468084488962, 6838506000, 856193800000, 212882233000, 48, 626, 4864505339997562, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .w4], 4, 9, 4, 652558216997990, 581753050711334, 8183539400, 770574420000, 294337397700, 55, 618, 6157590630171473, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .w4], 5, 7, 4, 738147345963869, 654492890507461, 9312926200, 599335880000, 371628137800, 63, 602, 6050275024534113, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .w4], 6, 6, 4, 845905139974754, 748261251752710, 10657959600, 513716720000, 453083313200, 70, 595, 6329192015221074, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .d4], 2, 18, 4, 780234756804120, 729469557511964, 16033318800, 4203130800000, 308467432600, 30, 869, 6596641369388864, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .d4], 3, 10, 4, 818942397206517, 762137861989837, 16947266000, 2335074000000, 508660553000, 36, 771, 5559030980456637, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .d4], 4, 9, 4, 1063704730625937, 992886962019281, 20785859400, 2101566600000, 738003737700, 42, 759, 7138345530184533, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .d4], 5, 7, 4, 1238323391847569, 1154654042671161, 24206646200, 1634552400000, 963182117800, 48, 734, 7034770282839849, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .d4], 6, 6, 4, 1442964541843326, 1345303266341282, 28045239600, 1401045600000, 1192525313200, 53, 722, 7357975001828654, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4], 2, 18, 3, 330400961363414, 279650430356710, 1365033348, 277343585838, 33446699276, 40, 869, 6991531564048434, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4], 3, 10, 3, 316411170736102, 259622293922960, 1288862462, 154079857890, 40837568374, 48, 771, 5675610458803348, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4], 4, 9, 3, 392507988972701, 321709481133109, 1525092336, 138671872101, 55243418238, 55, 759, 7225490404862573, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4], 5, 7, 3, 442836949688067, 359190090464329, 1716693530, 107855940114, 68647095161, 63, 734, 7078859536117931, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4], 6, 6, 3, 505971156444243, 408335973258395, 1952923404, 92447993916, 83052947600, 70, 722, 7382498580356843, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .w4, .d4], 2, 18, 4, 791871050978331, 741105851686175, 16033318800, 4203130800000, 308467432600, 30, 690, 5687466201426291, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .w4, .d4], 3, 10, 4, 801148571878746, 744344036662066, 16947266000, 2335074000000, 508660553000, 36, 626, 4736516458161466, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .w4, .d4], 4, 9, 4, 1027623519066239, 956805750459583, 20785859400, 2101566600000, 738003737700, 42, 618, 6053098240394549, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .w4, .d4], 5, 7, 4, 1183615783883427, 1099946434707019, 24206646200, 1634552400000, 963182117800, 48, 602, 5987604213885931, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .w4, .d4], 6, 6, 4, 1371084128597084, 1273422853095040, 28045239600, 1401045600000, 1192525313200, 53, 595, 6283413908705212, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .w4], 2, 18, 3, 576502901678231, 525746732706075, 7002998800, 1541147960000, 160576752600, 42, 690, 6224385281736479, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .w4], 3, 10, 3, 541045397412278, 484250970955598, 6838506000, 856193800000, 212882233000, 50, 626, 4914867897672398, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .w4], 4, 9, 3, 675216611890518, 604411445603862, 8183539400, 770574420000, 294337397700, 58, 618, 6214742153255964, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .w4], 5, 7, 3, 758145726029099, 674491270572691, 9312926200, 599335880000, 371628137800, 66, 602, 6090740076528891, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .w4], 6, 6, 3, 865082484416586, 767438596194542, 10657959600, 513716720000, 453083313200, 74, 595, 6368124812486010, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .d4], 2, 18, 3, 882664189659543, 831898990367387, 16033318800, 4203130800000, 308467432600, 30, 869, 6699070802244287, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .d4], 3, 10, 3, 886004889628016, 829200354411336, 16947266000, 2335074000000, 508660553000, 36, 771, 5626093472878136, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .d4], 4, 9, 3, 1133463222112813, 1062645453506157, 20785859400, 2101566600000, 738003737700, 42, 759, 7208104021671409, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .d4], 5, 7, 3, 1299892882414672, 1216223533238264, 24206646200, 1634552400000, 963182117800, 48, 734, 7096339773406952, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .d4], 6, 6, 3, 1502006590611668, 1404345315109624, 28045239600, 1401045600000, 1192525313200, 53, 722, 7417017050596996, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4], 2, 18, 2, 331357514434434, 280606983427730, 1365033348, 277343585838, 33446699276, 66, 869, 8261177243803290, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4], 3, 10, 2, 316697087648236, 259908210835094, 1288862462, 154079857890, 40837568374, 78, 771, 6125654862101782, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4], 4, 9, 2, 392805117216571, 322006609376979, 1525092336, 138671872101, 55243418238, 91, 759, 7662453563134363, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4], 5, 7, 2, 443099007451895, 359452148228157, 1716693530, 107855940114, 68647095161, 103, 734, 7371669750537839, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4], 6, 6, 2, 506222312878598, 408587129692750, 1952923404, 92447993916, 83052947600, 115, 722, 7623955673724898, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .w4, .d4], 7, 4, 5, 1456545764132586, 1346062737950866, 31466026400, 934031400000, 1417703693300, 59, 579, 4932966356521541, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .w4], 7, 4, 4, 896387490915556, 785924143413836, 11787346400, 342478180000, 530374053300, 78, 579, 4961010606278770, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .d4], 7, 4, 4, 1562059831598335, 1451576805416615, 31466026400, 934031400000, 1417703693300, 59, 698, 5734918033286106, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4], 7, 4, 3, 538472216760668, 428018512080750, 2144524598, 61632061929, 96456624523, 78, 698, 5729905531078582, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .w4, .d4], 7, 4, 4, 1473113418737973, 1362630392556253, 31466026400, 934031400000, 1417703693300, 59, 579, 4949534011126928, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .w4], 7, 4, 3, 910529649630113, 800066302128393, 11787346400, 342478180000, 530374053300, 82, 579, 4983476348453171, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .d4], 7, 4, 3, 1605600033817654, 1495117007635934, 31466026400, 934031400000, 1417703693300, 59, 698, 5778458235505425, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .w5, .d5], 7, 4, 5, 1113606950307782, 1003128689856862, 26700295600, 790813252000, 1202954353250, 53, 360, 3384312513303755, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .w5], 7, 4, 4, 772470586596944, 662010865534024, 8160907600, 233507850000, 366996429250, 71, 360, 3413075780048215, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .hR 4, .d5], 7, 4, 4, 1399604002292826, 1289125741841906, 26700295600, 790813252000, 1202954353250, 53, 698, 5721011749309731, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .w5, .d5], 7, 4, 4, 1122333679955672, 1011855419504752, 26700295600, 790813252000, 1202954353250, 53, 360, 3393039242951645, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .w5], 7, 4, 3, 781197316244834, 670737595181914, 8160907600, 233507850000, 366996429250, 71, 360, 3421802509696105, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 4, .d5], 7, 4, 3, 1436026783453096, 1325548523002176, 26700295600, 790813252000, 1202954353250, 53, 698, 5757434530470001, 9, 10, 1, 1⟩
]
private theorem eBatch_6_ok : eBatch_6.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_7 : List EarlyEntry := [
  ⟨[.h0 1, .hR 2, .hR 3, .w4, .d4], 2, 18, 4, 864359089875036, 813593890582880, 16033318800, 4203130800000, 308467432600, 30, 690, 5759954240322996, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .w4, .d4], 3, 10, 4, 859885603876683, 803081068660003, 16947266000, 2335074000000, 508660553000, 36, 626, 4795253490159403, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .w4, .d4], 4, 9, 4, 1098455589169972, 1027637820563316, 20785859400, 2101566600000, 738003737700, 42, 618, 6123930310498282, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .w4, .d4], 5, 7, 4, 1258855816974705, 1175186467798297, 24206646200, 1634552400000, 963182117800, 48, 602, 6062844246977209, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .w4, .d4], 6, 6, 4, 1454304542724858, 1356643267222814, 28045239600, 1401045600000, 1192525313200, 53, 595, 6366634322832986, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .w4], 2, 18, 3, 648990940574937, 598234771602781, 7002998800, 1541147960000, 160576752600, 42, 690, 6296873320633185, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .w4], 3, 10, 3, 599782429410215, 542988002953535, 6838506000, 856193800000, 212882233000, 50, 626, 4973604929670335, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .w4], 4, 9, 3, 746048681994251, 675243515707595, 8183539400, 770574420000, 294337397700, 58, 618, 6285574223359697, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .w4], 5, 7, 3, 833385759120376, 749731303663968, 9312926200, 599335880000, 371628137800, 66, 602, 6165980109620168, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .w4], 6, 6, 3, 948302898544360, 850659010322316, 10657959600, 513716720000, 453083313200, 74, 595, 6451345226613784, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .d4], 2, 18, 3, 1077554227604461, 1026789028312305, 16033318800, 4203130800000, 308467432600, 30, 1148, 8329192113575589, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .d4], 3, 10, 3, 1067642152849263, 1010837617632583, 16947266000, 2335074000000, 508660553000, 36, 1008, 7123032840797823, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .d4], 4, 9, 3, 1361594659384727, 1290776890778071, 20785859400, 2101566600000, 738003737700, 42, 990, 9155082012639749, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .d4], 5, 7, 3, 1553736958608948, 1470067609432540, 24206646200, 1634552400000, 963182117800, 48, 955, 9011799909288656, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .d4], 6, 6, 3, 1790424813937694, 1692763538435650, 28045239600, 1401045600000, 1192525313200, 53, 938, 9410781942060622, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3], 2, 18, 2, 266998262762521, 216248467480561, 629308604, 122535273256, 15949451002, 97, 1148, 11256551102346429, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3], 3, 10, 2, 258906099870767, 202117927915283, 584004804, 68075190680, 18693929038, 114, 1008, 8065875530555303, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3], 4, 9, 2, 320464796881637, 249667127215335, 686919046, 61267671612, 24993569511, 132, 990, 10004156224749875, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3], 5, 7, 2, 362900914057775, 279255002868285, 768659282, 47652650968, 30785315202, 149, 955, 9532338626932457, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3], 6, 6, 2, 415190426649286, 317556324813318, 871573524, 40845149392, 37084956980, 167, 938, 9808378997296574, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .w4, .d4], 7, 2, 4, 1402737516784102, 1294577796242830, 30630413200, 467017200000, 1409375273400, 59, 563, 2663995735837234, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .w4], 7, 2, 3, 878634460558430, 770494014377158, 11356053200, 171239640000, 522045633400, 82, 563, 2666906121521574, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .d4], 7, 2, 3, 1703518442683192, 1595358722141920, 30630413200, 467017200000, 1409375273400, 59, 868, 3643614152513284, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .w5, .d5], 7, 2, 4, 1035455228153016, 927300174745144, 25963279800, 395407896000, 1194587015500, 53, 346, 1891016314370660, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .w5], 7, 2, 3, 725860687113602, 617723792181730, 7804803800, 116754300000, 358629091500, 71, 346, 1894235531478038, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .hR 3, .d5], 7, 2, 3, 1502988228167982, 1394833174760110, 25963279800, 395407896000, 1194587015500, 53, 855, 3600756153412374, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .w4, .d4], 2, 18, 4, 803157779095463, 760815819356346, 13345615800, 4203130800000, 308467432600, 30, 690, 5698752929543423, 6, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .w4, .d4], 3, 10, 4, 790689557311083, 743657237942066, 14020431000, 2335074000000, 508660553000, 36, 626, 4726057443593803, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .w4, .d4], 4, 9, 4, 1013578919341364, 955061078428352, 17165007900, 2101566600000, 738003737700, 42, 618, 6039053640669674, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .w4, .d4], 5, 7, 4, 1159647010119097, 1090636909689263, 19956761700, 1634552400000, 963182117800, 48, 602, 5963635440121601, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .w4, .d4], 6, 6, 4, 1339548782838075, 1259074467928586, 23101338600, 1401045600000, 1192525313200, 53, 595, 6251878562946203, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .w4], 2, 18, 3, 587791131555363, 545456700376246, 5817055800, 1541147960000, 160576752600, 42, 690, 6235673511613611, 6, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .w4], 3, 10, 3, 530588125144616, 483564172235599, 5653971000, 856193800000, 212882233000, 50, 626, 4904410625404736, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .w4], 4, 9, 3, 661174205145643, 602666773572631, 6755667900, 770574420000, 294337397700, 58, 618, 6200699746511089, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .w4], 5, 7, 3, 734179565904769, 665181745554935, 7676681700, 599335880000, 371628137800, 66, 602, 6066773916404561, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .w4], 6, 6, 3, 833550202977577, 753090211028088, 8778378600, 513716720000, 453083313200, 74, 595, 6336592531047001, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .d4], 2, 18, 3, 893950917776675, 851608958037558, 13345615800, 4203130800000, 308467432600, 30, 869, 6710357530361419, 6, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .d4], 3, 10, 3, 875545875060353, 828513555691336, 14020431000, 2335074000000, 508660553000, 36, 771, 5615634458310473, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .d4], 4, 9, 3, 1119418622387938, 1060900781474926, 17165007900, 2101566600000, 738003737700, 42, 759, 7194059421946534, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .d4], 5, 7, 3, 1275924108650343, 1206914008220509, 19956761700, 1634552400000, 963182117800, 48, 734, 7072370999642623, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .d4], 6, 6, 3, 1470471244852659, 1389996929943170, 23101338600, 1401045600000, 1192525313200, 53, 722, 7385481704837987, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4], 2, 18, 2, 342646698148994, 300316951097901, 1132927776, 277343585838, 33446699276, 66, 869, 8272466427517850, 6, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4], 3, 10, 2, 306240776367538, 259221412115094, 1065314427, 154079857890, 40837568374, 78, 771, 6115198550821084, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4], 4, 9, 2, 378763872042565, 320261937345748, 1258791705, 138671872101, 55243418238, 91, 759, 7648412317960357, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4], 5, 7, 2, 419134181848857, 350142623210401, 1414970322, 107855940114, 68647095161, 103, 734, 7347704924934801, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4], 6, 6, 2, 474691566544785, 394238744526296, 1608447600, 92447993916, 83052947600, 115, 722, 7592424927391085, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .w4, .d4], 7, 1, 4, 1201199195642625, 1113242237187909, 24834623100, 151463407489, 1405211058100, 59, 555, 1430044712411265, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .w4], 7, 1, 3, 696339906422326, 608398625247610, 9157343100, 85620260000, 517881418100, 82, 555, 1423052511485064, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .d4], 7, 1, 3, 1302047976390851, 1214091017936135, 24834623100, 151463407489, 1405211058100, 59, 661, 1574600925190979, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .w5, .d5], 7, 1, 4, 878264901275675, 790311738664409, 21038779650, 151463407489, 1190403341250, 53, 339, 1090866032935697, 10, 10, 0, 1⟩
]
private theorem eBatch_7_ok : eBatch_7.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_8 : List EarlyEntry := [
  ⟨[.h0 0, .hR 3, .hR 4, .w5], 7, 1, 3, 584444482823240, 496506089859974, 6269131650, 58377450000, 354445417250, 71, 339, 1087044453700981, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .hR 4, .d5], 7, 1, 3, 1155085243477797, 1067132080866531, 21038779650, 151463407489, 1190403341250, 53, 661, 1569626093115775, 10, 10, 0, 1⟩,
  ⟨[.h0 3, .hR 4], 2, 18, 1, 2000297297121161, 1861473887969746, 3623246550, 277343585838, 33446699276, 66, 869, 9930117026490017, 8, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4], 3, 10, 1, 1729917955251902, 1582350429262483, 3321018986, 154079857890, 40837568374, 78, 771, 7538875729705448, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4], 4, 9, 1, 2117611276186012, 1936309837769024, 3889200591, 138671872101, 55243418238, 91, 759, 9387259722103804, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4], 5, 7, 1, 2289104130694057, 2077661275258883, 4333038029, 107855940114, 69472803762, 103, 734, 9217068803666867, 9, 10, 0, 1⟩,
  ⟨[.h0 3, .hR 4], 6, 6, 1, 2559286383388841, 2314130922590438, 4901219634, 92447993916, 83052947600, 115, 722, 9677019744235141, 9, 10, 0, 1⟩,
  ⟨[.h0 3, .hR 4, .d4], 2, 18, 2, 2551629116112667, 2412765894909402, 43435298400, 4203130800000, 308467432600, 30, 869, 8368035728697411, 8, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4, .d4], 3, 10, 2, 2299250732797158, 2151642572838725, 43954988000, 2335074000000, 508660553000, 36, 771, 7039339316047278, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4, .d4], 4, 9, 2, 2858299434363799, 2676948681898202, 53203249200, 2101566600000, 738003737700, 42, 759, 8932940233922395, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4, .d4], 5, 7, 2, 3145325694458603, 2933825967489858, 61204571600, 1634552400000, 963182117800, 48, 734, 8941772585450883, 9, 10, 0, 1⟩,
  ⟨[.h0 3, .hR 4, .d4], 6, 6, 2, 3555110120418882, 3309889108007313, 70452832800, 1401045600000, 1192525313200, 53, 722, 9470120580404210, 9, 10, 0, 1⟩,
  ⟨[.h0 3, .hR 4, .w4], 2, 18, 2, 2245452121211356, 2106613637248091, 18698058400, 1541147960000, 160576752600, 42, 690, 7893334501269604, 8, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4, .w4], 3, 10, 2, 1954275051061421, 1806693189382988, 17656708000, 856193800000, 212882233000, 50, 626, 6328097551321541, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4, .w4], 4, 9, 2, 2400033116961504, 2218714673995907, 20893749200, 770574420000, 294337397700, 58, 618, 7939558658326950, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4, .w4], 5, 7, 2, 2603555746813030, 2392093704824285, 23519591600, 599335880000, 371628137800, 66, 602, 7936150097312822, 9, 10, 0, 1⟩,
  ⟨[.h0 3, .hR 4, .w4], 6, 6, 2, 2918159705303800, 2672982389092231, 26756632800, 513716720000, 453083313200, 74, 595, 8421202033373224, 9, 10, 0, 1⟩,
  ⟨[.h0 3, .hR 4, .w4, .d4], 2, 18, 3, 2460835977431455, 2321972756228190, 43435298400, 4203130800000, 308467432600, 30, 690, 7356431127879415, 8, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4, .w4, .d4], 3, 10, 3, 2214394415047888, 2066786255089455, 43954988000, 2335074000000, 508660553000, 36, 626, 6149762301330608, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4, .w4, .d4], 4, 9, 3, 2752459731317225, 2571108978851628, 53203249200, 2101566600000, 738003737700, 42, 618, 7777934452645535, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4, .w4, .d4], 5, 7, 3, 3029048595927358, 2817548868958613, 61204571600, 1634552400000, 963182117800, 48, 602, 7833037025929862, 9, 10, 0, 1⟩,
  ⟨[.h0 3, .hR 4, .w4, .d4], 6, 6, 3, 3424187658404297, 3178966645992728, 70452832800, 1401045600000, 1192525313200, 53, 595, 8336517438512425, 9, 10, 0, 1⟩,
  ⟨[.h0 3, .p4, .hR 4], 2, 18, 2, 1744341043330696, 1605517634179281, 3623246550, 277343585838, 33446699276, 40, 869, 8405471646015716, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .p4, .hR 4], 3, 10, 2, 1538680747049432, 1391113221060013, 3321018986, 154079857890, 40837568374, 48, 771, 6897880035116678, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .p4, .hR 4], 4, 9, 2, 1864951673100297, 1683650234683309, 3889200591, 138671872101, 55243418238, 55, 759, 8697934088990169, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4], 5, 7, 2, 2040342740634950, 1828899885199776, 4333038029, 107855940114, 68647095161, 63, 734, 8676365327064814, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4], 6, 6, 2, 2318682384724583, 2073526923926180, 4901219634, 92447993916, 83052947600, 70, 722, 9195209808637183, 10, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4, .d4], 2, 18, 3, 2194199982537800, 2055336761334535, 43435298400, 4203130800000, 308467432600, 30, 869, 8010606595122544, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .p4, .hR 4, .d4], 3, 10, 3, 2041236949085322, 1893628789126889, 43954988000, 2335074000000, 508660553000, 36, 771, 6781325532335442, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .p4, .hR 4, .d4], 4, 9, 3, 2536178468035078, 2354827715569481, 53203249200, 2101566600000, 738003737700, 42, 759, 8610819267593674, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4, .d4], 5, 7, 3, 2835863564375353, 2624363837406608, 61204571600, 1634552400000, 963182117800, 48, 734, 8632310455367633, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4, .d4], 6, 6, 3, 3255715229420636, 3010494217009067, 70452832800, 1401045600000, 1192525313200, 53, 722, 9170725689405964, 10, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4, .w4], 2, 18, 3, 1956829331428385, 1817990847465120, 18698058400, 1541147960000, 160576752600, 40, 690, 7509647848951585, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .p4, .hR 4, .w4], 3, 10, 3, 1741540873304448, 1593959011626015, 17656708000, 856193800000, 212882233000, 48, 626, 6086783702356368, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .p4, .hR 4, .w4], 4, 9, 3, 2125012247227132, 1943693804261535, 20893749200, 770574420000, 294337397700, 55, 618, 7630044660400615, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4, .w4], 5, 7, 3, 2335664727231653, 2124202685242908, 23519591600, 599335880000, 371628137800, 63, 602, 7647792405801897, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4, .w4], 6, 6, 3, 2658629518632064, 2413452202420495, 26756632800, 513716720000, 453083313200, 70, 595, 8141916393878384, 10, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4, .w4, .d4], 2, 18, 4, 2167740601769252, 2028877380565987, 43435298400, 4203130800000, 308467432600, 30, 690, 7063335752217212, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .p4, .hR 4, .w4, .d4], 3, 10, 4, 1998459674841662, 1850851514883229, 43954988000, 2335074000000, 508660553000, 36, 626, 5933827561124382, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .p4, .hR 4, .w4, .d4], 4, 9, 4, 2473914143545497, 2292563391079900, 53203249200, 2101566600000, 738003737700, 42, 618, 7499388864873807, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4, .w4, .d4], 5, 7, 4, 2757915073944915, 2546415346976170, 61204571600, 1634552400000, 963182117800, 48, 602, 7561903503947419, 9, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4, .w4, .d4], 6, 6, 4, 3161448707500238, 2916227695088669, 70452832800, 1401045600000, 1192525313200, 53, 595, 8073778487608366, 10, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4, .d4], 7, 1, 2, 2994551433120833, 2729992130108240, 74713338800, 151463407489, 1405211058100, 59, 661, 3267104381920961, 10, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4, .w4], 7, 1, 2, 2388811875972308, 2124299737419715, 27548878800, 85620260000, 517881418100, 82, 555, 3115524481035046, 10, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4, .w4, .d4], 7, 1, 3, 2893702652372607, 2629143349360014, 74713338800, 151463407489, 1405211058100, 59, 555, 3122548169141247, 10, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4], 7, 1, 2, 2001786514605448, 1737296952907084, 4972024571, 15408144153, 93450219323, 78, 661, 3152025688377381, 10, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4, .d4], 7, 1, 3, 2894466543083079, 2629907240070486, 74713338800, 151463407489, 1405211058100, 59, 661, 3167019491883207, 10, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4, .w4], 7, 1, 3, 2296076572349168, 2031564433796575, 27548878800, 85620260000, 517881418100, 78, 555, 3022525804821950, 10, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4, .w4, .d4], 7, 1, 4, 2800360968544435, 2535801665531842, 74713338800, 151463407489, 1405211058100, 59, 555, 3029206485313075, 10, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4, .d5], 7, 1, 2, 2847581076412629, 2583033193038636, 63293700200, 151463407489, 1190403341250, 53, 661, 3262121926050607, 10, 10, 1, 2⟩
]
private theorem eBatch_8_ok : eBatch_8.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_9 : List EarlyEntry := [
  ⟨[.h0 3, .hR 4, .w5], 7, 1, 2, 2276910651520072, 2012407202032079, 18859814200, 58377450000, 354445417250, 71, 339, 2779510622397813, 10, 10, 1, 2⟩,
  ⟨[.h0 3, .hR 4, .w5, .d5], 7, 1, 3, 2570760734210507, 2306212850836514, 63293700200, 151463407489, 1190403341250, 53, 339, 2783361865870529, 10, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4, .d5], 7, 1, 3, 2749275559927887, 2484727676553894, 63293700200, 151463407489, 1190403341250, 53, 661, 3163816409565865, 10, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4, .w5], 7, 1, 3, 2185529219078571, 1921025769590578, 18859814200, 58377450000, 354445417250, 71, 339, 2688129189956312, 10, 10, 1, 2⟩,
  ⟨[.h0 3, .p4, .hR 4, .w5, .d5], 7, 1, 4, 2479379301769006, 2214831418395013, 63293700200, 151463407489, 1190403341250, 53, 339, 2691980433429028, 10, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .w4, .d4], 2, 18, 5, 697890898184387, 655548938445270, 13345615800, 4203130800000, 308467432600, 30, 690, 5593486048632347, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .w4, .d4], 3, 10, 5, 718300625835585, 671268306466568, 14020431000, 2335074000000, 508660553000, 36, 626, 4653668512118305, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .w4, .d4], 4, 9, 5, 928479549901930, 869961708988918, 17165007900, 2101566600000, 738003737700, 42, 618, 5953954271230240, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .w4, .d4], 5, 7, 5, 1075443886450768, 1006433786020934, 19956761700, 1634552400000, 963182117800, 48, 602, 5879432316453272, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .w4, .d4], 6, 6, 5, 1250370319075157, 1169896004165668, 23101338600, 1401045600000, 1192525313200, 53, 595, 6162700099183285, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .w4], 2, 18, 4, 486996836523520, 444662405344403, 5817055800, 1541147960000, 160576752600, 40, 690, 6039815354046720, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .w4], 3, 10, 4, 461399756118371, 414375803209354, 5653971000, 856193800000, 212882233000, 48, 626, 4806642585170291, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .w4], 4, 9, 4, 579599553743565, 521092122170553, 6755667900, 770574420000, 294337397700, 55, 618, 6084631966917048, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .w4], 5, 7, 4, 653218944637506, 584221124287672, 7676681700, 599335880000, 371628137800, 63, 602, 5965346623207750, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .w4], 6, 6, 4, 747580503446983, 667120511497494, 8778378600, 513716720000, 453083313200, 70, 595, 6230867378693303, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .d4], 2, 18, 4, 724350278952934, 682008319213817, 13345615800, 4203130800000, 308467432600, 30, 869, 6540756891537678, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .d4], 3, 10, 4, 761077900079246, 714045580710229, 14020431000, 2335074000000, 508660553000, 36, 771, 5501166483329366, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .d4], 4, 9, 4, 990743874391512, 932226033478500, 17165007900, 2101566600000, 738003737700, 42, 759, 7065384673950108, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .d4], 5, 7, 4, 1153392376881206, 1084382276451372, 19956761700, 1634552400000, 963182117800, 48, 734, 6949839267873486, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .d4], 6, 6, 4, 1344636840995555, 1264162526086066, 23101338600, 1401045600000, 1192525313200, 53, 722, 7259647300980883, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4], 2, 18, 3, 274518939109656, 232189192058563, 1132927776, 277343585838, 33446699276, 40, 869, 6935649541794676, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4], 3, 10, 3, 258549376895796, 211530012643352, 1065314427, 154079857890, 40837568374, 48, 771, 5617748664963042, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4], 4, 9, 3, 319550487289144, 261048552592327, 1258791705, 138671872101, 55243418238, 55, 759, 7152532903179016, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4], 5, 7, 3, 357909882882996, 288918324244540, 1414970322, 107855940114, 68647095161, 63, 734, 6993932469312860, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4], 6, 6, 3, 407648055021668, 327195233003179, 1608447600, 92447993916, 83052947600, 70, 722, 7284175478934268, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .w4, .d4], 2, 18, 4, 736022133231435, 693680173492318, 13345615800, 4203130800000, 308467432600, 30, 690, 5631617283679395, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .w4, .d4], 3, 10, 4, 743284074751475, 696251755382458, 14020431000, 2335074000000, 508660553000, 36, 626, 4678651961034195, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .w4, .d4], 4, 9, 4, 954662662831814, 896144821918802, 17165007900, 2101566600000, 738003737700, 42, 618, 5980137384160124, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .w4, .d4], 5, 7, 4, 1098684768917064, 1029674668487230, 19956761700, 1634552400000, 963182117800, 48, 602, 5902673198919568, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .w4, .d4], 6, 6, 4, 1272756427749312, 1192282112839823, 23101338600, 1401045600000, 1192525313200, 53, 595, 6185086207857440, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .w4], 2, 18, 3, 520655485691335, 478321054512218, 5817055800, 1541147960000, 160576752600, 42, 690, 6168537865749583, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .w4], 3, 10, 3, 483182642585007, 436158689675990, 5653971000, 856193800000, 212882233000, 50, 626, 4857005142845127, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .w4], 4, 9, 3, 602257948636092, 543750517063080, 6755667900, 770574420000, 294337397700, 58, 618, 6141783490001538, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .w4], 5, 7, 3, 673217324702736, 604219504352902, 7676681700, 599335880000, 371628137800, 66, 602, 6005811675202528, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .w4], 6, 6, 3, 766757847888815, 686297855939326, 8778378600, 513716720000, 453083313200, 74, 595, 6269800175958239, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .d4], 2, 18, 3, 826815271912647, 784473312173530, 13345615800, 4203130800000, 308467432600, 30, 869, 6643221884497391, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .d4], 3, 10, 3, 828140392500745, 781108073131728, 14020431000, 2335074000000, 508660553000, 36, 771, 5568228975750865, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .d4], 4, 9, 3, 1060502365878387, 1001984524965375, 17165007900, 2101566600000, 738003737700, 42, 759, 7135143165436983, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .d4], 5, 7, 3, 1214961867448310, 1145951767018476, 19956761700, 1634552400000, 963182117800, 48, 734, 7011408758440590, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .d4], 6, 6, 3, 1403678889763897, 1323204574854408, 23101338600, 1401045600000, 1192525313200, 53, 722, 7318689349749225, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 4], 2, 18, 2, 275511052284966, 233181305233873, 1132927776, 277343585838, 33446699276, 66, 869, 8205330781653822, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 4], 3, 10, 2, 258835293807930, 211815929555486, 1065314427, 154079857890, 40837568374, 78, 771, 6067793068261476, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 4], 4, 9, 2, 319847615533014, 261345680836197, 1258791705, 138671872101, 55243418238, 91, 759, 7589496061450806, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 4], 5, 7, 2, 358171940646824, 289180382008368, 1414970322, 107855940114, 68647095161, 103, 734, 7286742683732768, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 4], 6, 6, 2, 407899211456022, 327446389437533, 1608447600, 92447993916, 83052947600, 115, 722, 7525632572302322, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .w4, .d4], 7, 1, 5, 1165423109765799, 1077466151311083, 24834623100, 151463407489, 1405211058100, 59, 555, 1394268626534439, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .w4], 7, 1, 4, 661170200750532, 573228919575816, 9157343100, 85620260000, 517881418100, 78, 555, 1387619433223314, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .d4], 7, 1, 4, 1259528684304444, 1171571725849728, 24834623100, 151463407489, 1405211058100, 59, 661, 1532081633104572, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4], 7, 1, 3, 367680186053534, 279746409491684, 1652730234, 15408144153, 93450219323, 78, 661, 1517919359825467, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .w4, .d4], 7, 1, 4, 1169565065987819, 1081608107533103, 24834623100, 151463407489, 1405211058100, 59, 555, 1398410582756459, 9, 10, 1, 1⟩
]
private theorem eBatch_9_ok : eBatch_9.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_10 : List EarlyEntry := [
  ⟨[.h0 0, .hR 2, .hR 4, .w4], 7, 1, 3, 664705776767521, 576764495592805, 9157343100, 85620260000, 517881418100, 82, 555, 1391418381830259, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .d4], 7, 1, 3, 1270413846736045, 1182456888281329, 24834623100, 151463407489, 1405211058100, 59, 661, 1542966795536173, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .w5, .d5], 7, 1, 5, 844449066785520, 756495904174254, 21038779650, 151463407489, 1190403341250, 53, 339, 1057050198445542, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .w5], 7, 1, 4, 550628648333086, 462690255369820, 6269131650, 58377450000, 354445417250, 71, 339, 1053228619210827, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .hR 4, .d5], 7, 1, 4, 1114345324944402, 1026392162333136, 21038779650, 151463407489, 1190403341250, 53, 661, 1528886174582380, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .w5, .d5], 7, 1, 4, 846630771620869, 758677609009603, 21038779650, 151463407489, 1190403341250, 53, 339, 1059231903280891, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .w5], 7, 1, 3, 552810353168435, 464871960205169, 6269131650, 58377450000, 354445417250, 71, 339, 1055410324046176, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 4, .d5], 7, 1, 3, 1123451113822992, 1035497951211726, 21038779650, 151463407489, 1190403341250, 53, 661, 1537991963460970, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .w4, .d4], 2, 18, 4, 1063861602987074, 997554385464734, 20940193800, 4203130800000, 308467432600, 30, 690, 5959456753435034, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .p4, .hR 4, .w4, .d4], 3, 10, 4, 1107014672564760, 1033020855561377, 22081641000, 2335074000000, 508660553000, 36, 626, 5042382558847480, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .w4, .d4], 4, 9, 4, 1444614334556997, 1352438478318322, 27064296900, 2101566600000, 738003737700, 42, 618, 6470089055885307, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .w4, .d4], 5, 7, 4, 1683596076623481, 1574760054296709, 31498208700, 1634552400000, 963182117800, 48, 602, 6487584506625985, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .w4, .d4], 6, 6, 4, 1964095844535202, 1837099090037478, 36480864600, 1401045600000, 1192525313200, 53, 595, 6876425624643330, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .w4], 2, 18, 3, 852963268606207, 786667852363867, 9138913800, 1541147960000, 160576752600, 40, 690, 6405781786129407, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .p4, .hR 4, .w4], 3, 10, 3, 850108995847547, 776128352304164, 8908181000, 856193800000, 212882233000, 48, 626, 5195351824899467, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .w4], 4, 9, 3, 1095728337438632, 1003568891499957, 10653996900, 770574420000, 294337397700, 55, 618, 6600760750612115, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .w4], 5, 7, 3, 1261364034130219, 1152547392563447, 12117448700, 599335880000, 371628137800, 63, 602, 6573491712700463, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .w4], 6, 6, 3, 1461297734267029, 1334323597369305, 13863264600, 513716720000, 453083313200, 70, 595, 6944584609513349, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .d4], 2, 18, 3, 1090320983755621, 1024013766233281, 20940193800, 4203130800000, 308467432600, 30, 869, 6906727596340365, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .p4, .hR 4, .d4], 3, 10, 3, 1149791946808421, 1075798129805038, 22081641000, 2335074000000, 508660553000, 36, 771, 5889880530058541, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .d4], 4, 9, 3, 1506878659046579, 1414702802807904, 27064296900, 2101566600000, 738003737700, 42, 759, 7581519458605175, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .d4], 5, 7, 3, 1761544567053919, 1652708544727147, 31498208700, 1634552400000, 963182117800, 48, 734, 7557991458046199, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .d4], 6, 6, 3, 2058362366455600, 1931365611957876, 36480864600, 1401045600000, 1192525313200, 53, 722, 7973372826440928, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4], 2, 18, 2, 640482697203988, 574194639078028, 1780797420, 277343585838, 33446699276, 40, 869, 7301613299889008, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .p4, .hR 4], 3, 10, 2, 647255975856922, 573282561738162, 1678756377, 154079857890, 40837568374, 48, 771, 6006455263924168, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4], 4, 9, 2, 835676099230503, 743525321921731, 1985366997, 138671872101, 55243418238, 55, 759, 7668658515120375, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4], 5, 7, 2, 966051350237194, 857244592520314, 2233598808, 107855940114, 68647095161, 63, 734, 7602073936667058, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4], 6, 6, 2, 1121361132717542, 994398318874990, 2540209428, 92447993916, 83052947600, 70, 722, 7997888556630142, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .w4, .d4], 2, 18, 3, 1378409782655635, 1312102565133295, 20940193800, 4203130800000, 308467432600, 30, 690, 6274004933103595, 5, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .w4, .d4], 3, 10, 3, 1309826769828233, 1235832952824850, 22081641000, 2335074000000, 508660553000, 36, 626, 5245194656110953, 7, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .w4, .d4], 4, 9, 3, 1662230008767448, 1570054152528773, 27064296900, 2101566600000, 738003737700, 42, 618, 6687704730095758, 7, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .w4, .d4], 5, 7, 3, 1879840172943630, 1771004150616858, 31498208700, 1634552400000, 963182117800, 48, 602, 6683828602946134, 8, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .w4, .d4], 6, 6, 3, 2157376123742359, 2030379369244635, 36480864600, 1401045600000, 1192525313200, 53, 595, 7069705903850487, 8, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .w4], 2, 18, 2, 1163038862395536, 1096743446153196, 9138913800, 1541147960000, 160576752600, 42, 690, 6810921242453784, 5, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .w4], 3, 10, 2, 1049720530661765, 975739887118382, 8908181000, 856193800000, 212882233000, 50, 626, 5423543030921885, 7, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .w4], 4, 9, 2, 1309819293611727, 1217659847673052, 10653996900, 770574420000, 294337397700, 58, 618, 6849344834977173, 7, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .w4], 5, 7, 2, 1454365628049301, 1345548986482529, 12117448700, 599335880000, 371628137800, 66, 602, 6786959978549093, 8, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .w4], 6, 6, 2, 1651369249241861, 1524395112344137, 13863264600, 513716720000, 453083313200, 74, 595, 7154411577311285, 8, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .d4], 2, 18, 2, 1469202921336847, 1402895703814507, 20940193800, 4203130800000, 308467432600, 30, 869, 7285609533921591, 5, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .d4], 3, 10, 2, 1394683087577503, 1320689270574120, 22081641000, 2335074000000, 508660553000, 36, 771, 6134771670827623, 7, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .d4], 4, 9, 2, 1768069711814022, 1675893855575347, 27064296900, 2101566600000, 738003737700, 42, 759, 7842710511372618, 7, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .d4], 5, 7, 2, 1996117271474875, 1887281249148103, 31498208700, 1634552400000, 963182117800, 48, 734, 7792564162467155, 8, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .d4], 6, 6, 2, 2288298585756943, 2161301831259219, 36480864600, 1401045600000, 1192525313200, 53, 722, 8203309045742271, 8, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4], 2, 18, 1, 917891755000810, 851603696874850, 1780797420, 277343585838, 33446699276, 66, 869, 8847711484369666, 5, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4], 3, 10, 1, 825370541116637, 751397126997877, 1678756377, 154079857890, 40837568374, 78, 771, 6634328315570183, 7, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4], 4, 9, 1, 1027405788754941, 935255011446169, 1985366997, 138671872101, 55243418238, 91, 759, 8297054234672733, 7, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4], 5, 7, 1, 1139316621854876, 1030509864137996, 2233598808, 107855940114, 68647095161, 103, 734, 8067887364940820, 8, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4], 6, 6, 1, 1292506459684897, 1165543645842345, 2540209428, 92447993916, 83052947600, 115, 722, 8410239820531197, 8, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .w4, .d4], 7, 1, 4, 1832263971238716, 1693202499984556, 39268544100, 151463407489, 1405211058100, 59, 555, 2061109488007356, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .w4], 7, 1, 3, 1328001950583449, 1188965268249289, 14479624100, 85620260000, 517881418100, 78, 555, 2054451183056231, 10, 10, 0, 1⟩
]
private theorem eBatch_10_ok : eBatch_10.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_11 : List EarlyEntry := [
  ⟨[.h0 2, .p4, .hR 4, .d4], 7, 1, 3, 1926369545777360, 1787308074523200, 39268544100, 151463407489, 1405211058100, 59, 661, 2198922494577488, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4], 7, 1, 2, 1033722603374671, 894697787359799, 2613304812, 15408144153, 93450219323, 78, 661, 2183961777146604, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .w4, .d4], 7, 1, 3, 1878263150550772, 1739201679296612, 39268544100, 151463407489, 1405211058100, 59, 555, 2107108667319412, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .w4], 7, 1, 2, 1373394749690473, 1234358067356313, 14479624100, 85620260000, 517881418100, 82, 555, 2100107354753211, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .d4], 7, 1, 2, 1979111931298998, 1840050460044838, 39268544100, 151463407489, 1405211058100, 59, 661, 2251664880099126, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .w5, .d5], 7, 1, 4, 1511287722112937, 1372232252847727, 33266555150, 151463407489, 1190403341250, 53, 339, 1723888853772959, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .w5], 7, 1, 3, 1217458719536503, 1078426604043293, 9912783150, 58377450000, 354445417250, 71, 339, 1720058690414244, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .p4, .hR 4, .d5], 7, 1, 3, 1781183980271819, 1642128511006609, 33266555150, 151463407489, 1190403341250, 53, 661, 2195724829909797, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .w5, .d5], 7, 1, 3, 1555326650038322, 1416271180773112, 33266555150, 151463407489, 1190403341250, 53, 339, 1767927781698344, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .w5], 7, 1, 2, 1261497647461887, 1122465531968677, 9912783150, 58377450000, 354445417250, 71, 339, 1764097618339628, 10, 10, 0, 1⟩,
  ⟨[.h0 2, .hR 4, .d5], 7, 1, 2, 1832146992240445, 1693091522975235, 33266555150, 151463407489, 1190403341250, 53, 661, 2246687841878423, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .w4, .d4], 2, 18, 4, 808510172128141, 766168212389024, 13345615800, 4203130800000, 308467432600, 30, 690, 5704105322576101, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .w4, .d4], 3, 10, 4, 802021106749412, 754988787380395, 14020431000, 2335074000000, 508660553000, 36, 626, 4737388993032132, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .w4, .d4], 4, 9, 4, 1025494732935547, 966976892022535, 17165007900, 2101566600000, 738003737700, 42, 618, 6050969454263857, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .w4, .d4], 5, 7, 4, 1173921727030962, 1104911626601128, 19956761700, 1634552400000, 963182117800, 48, 602, 5977910157033466, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .w4, .d4], 6, 6, 4, 1355974598407429, 1275500283497940, 23101338600, 1401045600000, 1192525313200, 53, 595, 6268304378515557, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .w4], 2, 18, 3, 593143524588041, 550809093408924, 5817055800, 1541147960000, 160576752600, 42, 690, 6241025904646289, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .w4], 3, 10, 3, 541919674582944, 494895721673927, 5653971000, 856193800000, 212882233000, 50, 626, 4915742174843064, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .w4], 4, 9, 3, 673090018739825, 614582587166813, 6755667900, 770574420000, 294337397700, 58, 618, 6212615560105271, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .w4], 5, 7, 3, 748454282816634, 679456462466800, 7676681700, 599335880000, 371628137800, 66, 602, 6081048633316426, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .w4], 6, 6, 3, 849976018546931, 769516026597442, 8778378600, 513716720000, 453083313200, 74, 595, 6353018346616355, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .d4], 2, 18, 3, 1021705309857565, 979363350118448, 13345615800, 4203130800000, 308467432600, 30, 1148, 8273343195828693, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .d4], 3, 10, 3, 1009777655721992, 962745336352975, 14020431000, 2335074000000, 508660553000, 36, 1008, 7065168343670552, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .d4], 4, 9, 3, 1288633803150302, 1230115962237290, 17165007900, 2101566600000, 738003737700, 42, 990, 9082121156405324, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .d4], 5, 7, 3, 1468802868665205, 1399792768235371, 19956761700, 1634552400000, 963182117800, 48, 955, 8926865819344913, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .d4], 6, 6, 3, 1692094869620265, 1611620554710776, 23101338600, 1401045600000, 1192525313200, 53, 938, 9312451997743193, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3], 2, 18, 2, 211151925496031, 168822789286704, 522086010, 122535273256, 15949451002, 97, 1148, 11200704765079939, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3], 3, 10, 2, 201044428214226, 154025646635675, 482640534, 68075190680, 18693929038, 114, 1008, 8008013858898762, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3], 4, 9, 2, 247507441505275, 189006198674554, 566925609, 61267671612, 24993569511, 132, 990, 9931198869373513, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .hR 3], 5, 7, 2, 277970938874141, 208980161671116, 633534891, 47652650968, 30785315202, 149, 955, 9447408651748823, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3], 6, 6, 2, 316865272479299, 236413341088444, 717819966, 40845149392, 37084956980, 167, 938, 9710053843126587, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .w4, .d4], 7, 1, 4, 1229611616063880, 1141654657609164, 24834623100, 151463407489, 1405211058100, 59, 555, 1458457132832520, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .w4], 7, 1, 3, 724752326843581, 636811045668865, 9157343100, 85620260000, 517881418100, 82, 555, 1451464931906319, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .d4], 7, 1, 3, 1506752201738819, 1418795243284103, 24834623100, 151463407489, 1405211058100, 59, 850, 1857236326519619, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .w5, .d5], 7, 1, 4, 874112164462737, 786159001851471, 21038779650, 151463407489, 1190403341250, 53, 339, 1086713296122759, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .w5], 7, 1, 3, 580291746010303, 492353353047037, 6269131650, 58377450000, 354445417250, 71, 339, 1082891716888044, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .hR 3, .d5], 7, 1, 3, 1317017943937922, 1229064781326656, 21038779650, 151463407489, 1190403341250, 53, 850, 1850088628041222, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 3, .w4, .d4], 2, 18, 3, 1078861710567468, 1012554493045128, 20940193800, 4203130800000, 308467432600, 30, 690, 5974456861015428, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .w4, .d4], 3, 10, 3, 1040912387573336, 966918570569953, 22081641000, 2335074000000, 508660553000, 36, 626, 4976280273856056, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .w4, .d4], 4, 9, 3, 1320839445274846, 1228663589036171, 27064296900, 2101566600000, 738003737700, 42, 618, 6346314166603156, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .w4, .d4], 5, 7, 3, 1492923883773488, 1384087861446716, 31498208700, 1634552400000, 963182117800, 48, 602, 6296912313775992, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .w4, .d4], 6, 6, 3, 1710498503579026, 1583501749081302, 36480864600, 1401045600000, 1192525313200, 53, 595, 6622828283687154, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .w4], 2, 18, 2, 863490790307369, 797195374065029, 9138913800, 1541147960000, 160576752600, 42, 690, 6511373170365617, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .w4], 3, 10, 2, 780806148406868, 706825504863485, 8908181000, 856193800000, 212882233000, 50, 626, 5154628648666988, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .w4], 4, 9, 2, 968428730119124, 876269284180449, 10653996900, 770574420000, 294337397700, 58, 618, 6507954271484570, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .w4], 5, 7, 2, 1067449338879159, 958632697312387, 12117448700, 599335880000, 371628137800, 66, 602, 6400043689378951, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .w4], 6, 6, 2, 1204491629078528, 1077517492180804, 13863264600, 513716720000, 453083313200, 74, 595, 6707533957147952, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .d4], 2, 18, 2, 1292056848296892, 1225749630774552, 20940193800, 4203130800000, 308467432600, 30, 1148, 8543694734268020, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .d4], 3, 10, 2, 1248668936545916, 1174675119542533, 22081641000, 2335074000000, 508660553000, 36, 1008, 7304059624494476, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .d4], 4, 9, 2, 1583978515489600, 1491802659250925, 27064296900, 2101566600000, 738003737700, 42, 990, 9377465868744622, 9, 10, 1, 2⟩
]
private theorem eBatch_11_ok : eBatch_11.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_12 : List EarlyEntry := [
  ⟨[.h0 2, .hR 3, .d4], 5, 7, 2, 1787805025407731, 1678969003080959, 31498208700, 1634552400000, 963182117800, 48, 955, 9245867976087439, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .d4], 6, 6, 2, 2046618774791862, 1919622020294138, 36480864600, 1401045600000, 1192525313200, 53, 938, 9666975902914790, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3], 2, 18, 1, 481496168123867, 415209069942809, 820852518, 122535273256, 15949451002, 97, 1148, 11471049007707775, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3], 3, 10, 1, 440743734294040, 366771238302623, 760629034, 68075190680, 18693929038, 114, 1008, 8247713164978576, 8, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3], 4, 9, 1, 543953823249365, 451804137105087, 894202503, 61267671612, 26115280227, 132, 990, 10226534757508763, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3], 5, 7, 1, 597848871348565, 489043347139800, 1000090693, 47652650968, 31713457671, 149, 955, 9766400208165352, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3], 6, 6, 1, 671992207239724, 545030799942438, 1133664162, 40845149392, 37741599552, 167, 938, 10064564847154476, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .w4, .d4], 7, 1, 3, 1541289994295694, 1402228523041534, 39268544100, 151463407489, 1405211058100, 59, 555, 1770135511064334, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .w4], 7, 1, 2, 1036421593435396, 897384911101236, 14479624100, 85620260000, 517881418100, 82, 555, 1763134198498134, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .d4], 7, 1, 2, 1818430579970634, 1679369108716474, 39268544100, 151463407489, 1405211058100, 59, 850, 2168914704751434, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .w5, .d5], 7, 1, 3, 1185788336549052, 1046732867283842, 33266555150, 151463407489, 1190403341250, 53, 339, 1398389468209074, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .w5], 7, 1, 2, 891959333972617, 752927218479407, 9912783150, 58377450000, 354445417250, 71, 339, 1394559304850358, 9, 10, 1, 2⟩,
  ⟨[.h0 2, .hR 3, .d5], 7, 1, 2, 1628694116024236, 1489638646759026, 33266555150, 151463407489, 1190403341250, 53, 850, 2161764800127536, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .w4, .d4], 2, 18, 5, 730714681809618, 688372722070501, 13345615800, 4203130800000, 308467432600, 30, 690, 5626309832257578, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .w4, .d4], 3, 10, 5, 759074332895200, 712042013526183, 14020431000, 2335074000000, 508660553000, 36, 626, 4694442219177920, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .w4, .d4], 4, 9, 5, 983988537403120, 925470696490108, 17165007900, 2101566600000, 738003737700, 42, 618, 6009463258731430, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .w4, .d4], 5, 7, 5, 1142006595349016, 1072996494919182, 19956761700, 1634552400000, 963182117800, 48, 602, 5945995025351520, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .w4, .d4], 6, 6, 5, 1328780330868946, 1248306015959457, 23101338600, 1401045600000, 1192525313200, 53, 595, 6241110110977074, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .w4], 2, 18, 4, 519820620148751, 477486188969634, 5817055800, 1541147960000, 160576752600, 40, 690, 6072639137671951, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .w4], 3, 10, 4, 502173463177986, 455149510268969, 5653971000, 856193800000, 212882233000, 48, 626, 4847416292229906, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .w4], 4, 9, 4, 635108541244754, 576601109671742, 6755667900, 770574420000, 294337397700, 55, 618, 6140140954418237, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .w4], 5, 7, 4, 719781653535753, 650783833185919, 7676681700, 599335880000, 371628137800, 63, 602, 6031909332105997, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .w4], 6, 6, 4, 825990515240773, 745530523291284, 8778378600, 513716720000, 453083313200, 70, 595, 6309277390487093, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .d4], 2, 18, 4, 757174062578166, 714832102839049, 13345615800, 4203130800000, 308467432600, 30, 869, 6573580675162910, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .d4], 3, 10, 4, 801851607138860, 754819287769843, 14020431000, 2335074000000, 508660553000, 36, 771, 5541940190388980, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .d4], 4, 9, 4, 1046252861892701, 987735020979689, 17165007900, 2101566600000, 738003737700, 42, 759, 7120893661451297, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .d4], 5, 7, 4, 1219955085779454, 1150944985349620, 19956761700, 1634552400000, 963182117800, 48, 734, 7016401976771734, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .d4], 6, 6, 4, 1423046852789344, 1342572537879855, 23101338600, 1401045600000, 1192525313200, 53, 722, 7338057312774672, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4], 2, 18, 3, 307342722734888, 265012975683795, 1132927776, 277343585838, 33446699276, 40, 869, 6968473325419908, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4], 3, 10, 3, 299323083955411, 252303719702967, 1065314427, 154079857890, 40837568374, 48, 771, 5658522372022657, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4], 4, 9, 3, 375059474790334, 316557540093517, 1258791705, 138671872101, 55243418238, 55, 759, 7208041890680206, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4], 5, 7, 3, 424472591781243, 355481033142787, 1414970322, 107855940114, 68647095161, 63, 734, 7060495178211107, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4], 6, 6, 3, 486058066815458, 405605244796969, 1608447600, 92447993916, 83052947600, 70, 722, 7362585490728058, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .w4, .d4], 2, 18, 4, 801587365137702, 759245405398585, 13345615800, 4203130800000, 308467432600, 30, 690, 5697182515585662, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .w4, .d4], 3, 10, 4, 800757927009137, 753725607640120, 14020431000, 2335074000000, 508660553000, 36, 626, 4736125813291857, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .w4, .d4], 4, 9, 4, 1027120173988838, 968602333075826, 17165007900, 2101566600000, 738003737700, 42, 618, 6052594895317148, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .w4, .d4], 5, 7, 4, 1179337192015159, 1110327091585325, 19956761700, 1634552400000, 963182117800, 48, 602, 5983325622017663, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .w4, .d4], 6, 6, 4, 1364358020682295, 1283883705772806, 23101338600, 1401045600000, 1192525313200, 53, 595, 6276687800790423, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .w4], 2, 18, 3, 586220717597603, 543886286418486, 5817055800, 1541147960000, 160576752600, 42, 690, 6234103097655851, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .w4], 3, 10, 3, 540656494842670, 493632541933653, 5653971000, 856193800000, 212882233000, 50, 626, 4914478995102790, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .w4], 4, 9, 3, 674715459793116, 616208028220104, 6755667900, 770574420000, 294337397700, 58, 618, 6214241001158562, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .w4], 5, 7, 3, 753869747800830, 684871927450996, 7676681700, 599335880000, 371628137800, 66, 602, 6086464098300622, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .w4], 6, 6, 3, 858359440821797, 777899448872308, 8778378600, 513716720000, 453083313200, 74, 595, 6361401768891221, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .d4], 2, 18, 3, 892380503818914, 850038544079797, 13345615800, 4203130800000, 308467432600, 30, 869, 6708787116403658, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .d4], 3, 10, 3, 885614244758407, 838581925389390, 14020431000, 2335074000000, 508660553000, 36, 771, 5625702828008527, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .d4], 4, 9, 3, 1132959877035411, 1074442036122399, 17165007900, 2101566600000, 738003737700, 42, 759, 7207600676594007, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .d4], 5, 7, 3, 1295614290546404, 1226604190116570, 19956761700, 1634552400000, 963182117800, 48, 734, 7092061181538684, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .d4], 6, 6, 3, 1495280482696879, 1414806167787390, 23101338600, 1401045600000, 1192525313200, 53, 722, 7410290942682207, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4], 2, 18, 2, 341076284191234, 298746537140141, 1132927776, 277343585838, 33446699276, 66, 869, 8270896013560090, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4], 3, 10, 2, 316309146065592, 269289781813148, 1065314427, 154079857890, 40837568374, 78, 771, 6125266920519138, 9, 10, 1, 2⟩
]
private theorem eBatch_12_ok : eBatch_12.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_13 : List EarlyEntry := [
  ⟨[.h0 0, .hR 1, .hR 4], 4, 9, 2, 392305126690038, 333803191993221, 1258791705, 138671872101, 55243418238, 91, 759, 7661953572607830, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4], 5, 7, 2, 438824363744919, 369832805106463, 1414970322, 107855940114, 68647095161, 103, 734, 7367395106830863, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4], 6, 6, 2, 499500804389004, 419047982370515, 1608447600, 92447993916, 83052947600, 115, 722, 7617234165235304, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .w4, .d4], 7, 2, 5, 1301756586103906, 1212806365622017, 25187446200, 467017200000, 1409375273400, 59, 563, 2563014805157038, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .w4], 7, 2, 4, 778869707437893, 689935336376004, 9338026200, 171239640000, 522045633400, 78, 563, 2565402937348861, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .d4], 7, 2, 4, 1399664991618252, 1310714771136363, 25187446200, 467017200000, 1409375273400, 59, 673, 2905749846689304, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4], 7, 2, 3, 463563275537176, 374636552472592, 1690028895, 30816129942, 94452355248, 78, 673, 2891252711846884, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .w4, .d4], 7, 2, 4, 1313955197590449, 1225004977108560, 25187446200, 467017200000, 1409375273400, 59, 563, 2575213416643581, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .w4], 7, 2, 3, 789855566304777, 700921195242888, 9338026200, 171239640000, 522045633400, 82, 563, 2578127227267921, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .d4], 7, 2, 3, 1425349928891335, 1336399708409446, 25187446200, 467017200000, 1409375273400, 59, 673, 2931434783962387, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .w5, .d5], 7, 2, 5, 973464993150181, 884518610479192, 21349635300, 395407896000, 1194587015500, 53, 346, 1829026079367825, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .w5], 7, 2, 4, 663873678764767, 574942227915778, 6417813300, 116754300000, 358629091500, 71, 346, 1832248523129203, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .hR 4, .d5], 7, 2, 4, 1248728183334684, 1159781800663695, 21349635300, 395407896000, 1194587015500, 53, 673, 2902327847866172, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .w5, .d5], 7, 2, 4, 981743127047502, 892796744376513, 21349635300, 395407896000, 1194587015500, 53, 346, 1837304213265146, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .w5], 7, 2, 3, 672151812662088, 583220361813099, 6417813300, 116754300000, 358629091500, 71, 346, 1840526657026524, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 4, .d5], 7, 2, 3, 1270854396362055, 1181908013691066, 21349635300, 395407896000, 1194587015500, 53, 673, 2924454060893543, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .p4, .hR 4, .w4, .d4], 2, 18, 4, 914992603975800, 864227404683644, 16033318800, 4203130800000, 308467432600, 30, 690, 5810587754423760, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .w4, .d4], 3, 10, 4, 964879054032064, 908074518815384, 16947266000, 2335074000000, 508660553000, 36, 626, 4900246940314784, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .w4, .d4], 4, 9, 4, 1260027792786855, 1189210024180199, 20785859400, 2101566600000, 738003737700, 42, 618, 6285502514115165, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .w4, .d4], 5, 7, 4, 1468556720330396, 1384887371153988, 24206646200, 1634552400000, 963182117800, 48, 602, 6272545150332900, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .w4, .d4], 6, 6, 4, 1713386503484664, 1615725227982620, 28045239600, 1401045600000, 1192525313200, 53, 595, 6625716283592792, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .w4], 2, 18, 3, 704097040554933, 653340871582777, 7002998800, 1541147960000, 160576752600, 40, 690, 6256915558078133, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .w4], 3, 10, 3, 707976442014850, 651182015558170, 6838506000, 856193800000, 212882233000, 48, 626, 5053219271066770, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .w4], 4, 9, 3, 911145603648489, 840340437361833, 8183539400, 770574420000, 294337397700, 55, 618, 6416178016821972, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .w4], 5, 7, 3, 1046329164877134, 962674709420726, 9312926200, 599335880000, 371628137800, 63, 602, 6358456843447378, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .w4], 6, 6, 3, 1210593623536491, 1112949735314447, 10657959600, 513716720000, 453083313200, 70, 595, 6693880498782811, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .d4], 2, 18, 3, 941451984744348, 890686785452192, 16033318800, 4203130800000, 308467432600, 30, 869, 6757858597329092, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .d4], 3, 10, 3, 1007656328275724, 950851793059044, 16947266000, 2335074000000, 508660553000, 36, 771, 5747744911525844, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .d4], 4, 9, 3, 1322292117276436, 1251474348669780, 20785859400, 2101566600000, 738003737700, 42, 759, 7396932916835032, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .d4], 5, 7, 3, 1546505210760834, 1462835861584426, 24206646200, 1634552400000, 963182117800, 48, 734, 7342952101753114, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .d4], 6, 6, 3, 1807653025405062, 1709991749903018, 28045239600, 1401045600000, 1192525313200, 53, 722, 7722663485390390, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4], 2, 18, 2, 491618189303642, 440867658296938, 1365033348, 277343585838, 33446699276, 40, 869, 7152748791988662, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4], 3, 10, 2, 505125101805310, 448336224992168, 1288862462, 154079857890, 40837568374, 48, 771, 5864324389872556, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4], 4, 9, 2, 651095375623200, 580296867783608, 1525092336, 138671872101, 55243418238, 55, 759, 7484077791513072, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4], 5, 7, 2, 751018768601331, 667371909377593, 1716693530, 107855940114, 68647095161, 63, 734, 7387041355031195, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4], 6, 6, 2, 870659640005980, 773024456820132, 1952923404, 92447993916, 83052947600, 70, 722, 7747187063918580, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .w4, .d4], 2, 18, 3, 1163100993391400, 1112335794099244, 16033318800, 4203130800000, 308467432600, 30, 690, 6058696143839360, 3, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .w4, .d4], 3, 10, 3, 1117498130084740, 1060693594868060, 16947266000, 2335074000000, 508660553000, 36, 626, 5052866016367460, 6, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .w4, .d4], 4, 9, 3, 1423348126494766, 1352530357888110, 20785859400, 2101566600000, 738003737700, 42, 618, 6448822847823076, 6, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .w4, .d4], 5, 7, 3, 1615491364439002, 1531822015262594, 24206646200, 1634552400000, 963182117800, 48, 602, 6419479794441506, 7, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .w4, .d4], 6, 6, 3, 1857837647483629, 1760176371981585, 28045239600, 1401045600000, 1192525313200, 53, 595, 6770167427591757, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .w4], 2, 18, 2, 947732844091300, 896976675119144, 7002998800, 1541147960000, 160576752600, 42, 690, 6595615224149548, 3, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .w4], 3, 10, 2, 857394955618272, 800600529161592, 6838506000, 856193800000, 212882233000, 50, 626, 5231217455878392, 6, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .w4], 4, 9, 2, 1070941219319044, 1000136053032388, 8183539400, 770574420000, 294337397700, 58, 618, 6610466760684490, 6, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .w4], 5, 7, 2, 1190021306584674, 1106366851128266, 9312926200, 599335880000, 371628137800, 66, 602, 6522615657084466, 7, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .w4], 6, 6, 2, 1351836003303132, 1254192115081088, 10657959600, 513716720000, 453083313200, 74, 595, 6854878331372556, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .d4], 2, 18, 2, 1253894132072612, 1203128932780456, 16033318800, 4203130800000, 308467432600, 30, 869, 7070300744657356, 3, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .d4], 3, 10, 2, 1202354447834010, 1145549912617330, 16947266000, 2335074000000, 508660553000, 36, 771, 5942443031084130, 6, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .d4], 4, 9, 2, 1529187829541340, 1458370060934684, 20785859400, 2101566600000, 738003737700, 42, 759, 7603828629099936, 6, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .d4], 5, 7, 2, 1731768462970248, 1648099113793840, 24206646200, 1634552400000, 963182117800, 48, 734, 7528215353962528, 7, 10, 0, 1⟩
]
private theorem eBatch_13_ok : eBatch_13.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_14 : List EarlyEntry := [
  ⟨[.h0 1, .hR 4, .d4], 6, 6, 2, 1988760109498214, 1891098833996170, 28045239600, 1401045600000, 1192525313200, 53, 722, 7903770569483542, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4], 2, 18, 1, 702587456847503, 651836925840799, 1365033348, 277343585838, 33446699276, 66, 869, 8632407186216359, 3, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4], 3, 10, 1, 633046645854229, 576257769041087, 1288862462, 154079857890, 40837568374, 78, 771, 6442004420307775, 6, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4], 4, 9, 1, 788529724645098, 717731216805506, 1525092336, 138671872101, 55243418238, 91, 759, 8058178170562890, 6, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4], 5, 7, 1, 874974588007470, 791327728783732, 1716693530, 107855940114, 68647095161, 103, 734, 7803545331093414, 7, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4], 6, 6, 1, 992975831765143, 895340648579295, 1952923404, 92447993916, 83052947600, 115, 722, 8110709192611443, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .w4, .d4], 7, 2, 4, 1681085220621344, 1572925500080072, 30630413200, 467017200000, 1409375273400, 59, 563, 2942343439674476, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .w4], 7, 2, 3, 1158194917015331, 1050054470834059, 11356053200, 171239640000, 522045633400, 78, 563, 2944728146926299, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .d4], 7, 2, 3, 1778993626135690, 1670833905594418, 30630413200, 467017200000, 1409375273400, 59, 673, 3285078481206742, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4], 7, 2, 2, 842886832325957, 734755686930647, 2055267238, 30816129942, 94452355248, 78, 673, 3270576268635665, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .w4, .d4], 7, 2, 3, 1740092770654454, 1631933050113182, 30630413200, 467017200000, 1409375273400, 59, 563, 3001350989707586, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .w4], 7, 2, 2, 1215989714428782, 1107849268247510, 11356053200, 171239640000, 522045633400, 82, 563, 3004261375391926, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .d4], 7, 2, 2, 1851487501955339, 1743327781414067, 30630413200, 467017200000, 1409375273400, 59, 673, 3357572357026391, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .w5, .d5], 7, 2, 4, 1352792798345119, 1244637744937247, 25963279800, 395407896000, 1194587015500, 53, 346, 2208353884562763, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .w5], 7, 2, 3, 1043198257305705, 935061362373833, 7804803800, 116754300000, 358629091500, 71, 346, 2211573101670141, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .p4, .hR 4, .d5], 7, 2, 3, 1628055988529622, 1519900935121750, 25963279800, 395407896000, 1194587015500, 53, 673, 3281655653061110, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .w5, .d5], 7, 2, 3, 1407879870789007, 1299724817381135, 25963279800, 395407896000, 1194587015500, 53, 346, 2263440957006651, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .w5], 7, 2, 2, 1098285329749593, 990148434817721, 7804803800, 116754300000, 358629091500, 71, 346, 2266660174114029, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 4, .d5], 7, 2, 2, 1696991140103560, 1588836086695688, 25963279800, 395407896000, 1194587015500, 53, 673, 3350590804635048, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .w4, .d4], 2, 18, 4, 841922932799205, 799580973060088, 13345615800, 4203130800000, 308467432600, 30, 690, 5737518083247165, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .w4, .d4], 3, 10, 4, 884139683403787, 837107364034770, 14020431000, 2335074000000, 508660553000, 36, 626, 4819507569686507, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .w4, .d4], 4, 9, 4, 1153624936130583, 1095107095217571, 17165007900, 2101566600000, 738003737700, 42, 618, 6179099657458893, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .w4, .d4], 5, 7, 4, 1343239819430995, 1274229719001161, 19956761700, 1634552400000, 963182117800, 48, 602, 6147228249433499, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .w4, .d4], 6, 6, 4, 1566447245820618, 1485972930911129, 23101338600, 1401045600000, 1192525313200, 53, 595, 6478777025928746, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .w4], 2, 18, 3, 631028871138338, 588694439959221, 5817055800, 1541147960000, 160576752600, 40, 690, 6183847388661538, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .w4], 3, 10, 3, 627238813686573, 580214860777556, 5653971000, 856193800000, 212882233000, 48, 626, 4972481642738493, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .w4], 4, 9, 3, 804744939972218, 746237508399206, 6755667900, 770574420000, 294337397700, 55, 618, 6309777353145701, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .w4], 5, 7, 3, 921014877617733, 852017057267899, 7676681700, 599335880000, 371628137800, 63, 602, 6233142556187977, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .w4], 6, 6, 3, 1063657430192444, 983197438242955, 8778378600, 513716720000, 453083313200, 70, 595, 6546944305438764, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .d4], 2, 18, 3, 868382313567752, 826040353828635, 13345615800, 4203130800000, 308467432600, 30, 869, 6684788926152496, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .d4], 3, 10, 3, 926916957647448, 879884638278431, 14020431000, 2335074000000, 508660553000, 36, 771, 5667005540897568, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .d4], 4, 9, 3, 1215889260620165, 1157371419707153, 17165007900, 2101566600000, 738003737700, 42, 759, 7290530060178761, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .d4], 5, 7, 3, 1421188309861433, 1352178209431599, 19956761700, 1634552400000, 963182117800, 48, 734, 7217635200853713, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .d4], 6, 6, 3, 1660713767741016, 1580239452831527, 23101338600, 1401045600000, 1192525313200, 53, 722, 7575724227726344, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4], 2, 18, 2, 418550973724475, 376221226673382, 1132927776, 277343585838, 33446699276, 40, 869, 7079681576409495, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4], 3, 10, 2, 424388434463998, 377369070211554, 1065314427, 154079857890, 40837568374, 48, 771, 5783587722531244, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4], 4, 9, 2, 544695873517798, 486193938820981, 1258791705, 138671872101, 55243418238, 55, 759, 7377678289407670, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4], 5, 7, 2, 625705815863223, 556714257224767, 1414970322, 107855940114, 68647095161, 63, 734, 7261728402293087, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4], 6, 6, 2, 723724981767129, 643272159748640, 1608447600, 92447993916, 83052947600, 70, 722, 7600252405679729, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .w4, .d4], 2, 18, 3, 1043807829149149, 1001465869410032, 13345615800, 4203130800000, 308467432600, 30, 690, 5939402979597109, 2, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .w4, .d4], 3, 10, 3, 1007442020035705, 960409700666688, 14020431000, 2335074000000, 508660553000, 36, 626, 4942809906318425, 5, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .w4, .d4], 4, 9, 3, 1285085933346417, 1226568092433405, 17165007900, 2101566600000, 738003737700, 42, 618, 6310560654674727, 5, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .w4, .d4], 5, 7, 3, 1461109947882351, 1392099847452517, 19956761700, 1634552400000, 963182117800, 48, 602, 6265098377884855, 6, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .w4, .d4], 6, 6, 3, 1682046862904513, 1601572547995024, 23101338600, 1401045600000, 1192525313200, 53, 595, 6594376643012641, 7, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .w4], 2, 18, 2, 828441181609049, 786106750429932, 5817055800, 1541147960000, 160576752600, 42, 690, 6476323561667297, 2, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .w4], 3, 10, 2, 747340587869238, 700316634960221, 5653971000, 856193800000, 212882233000, 50, 626, 5121163088129358, 5, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .w4], 4, 9, 2, 932681219150695, 874173787577683, 6755667900, 770574420000, 294337397700, 58, 618, 6472206760516141, 5, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .w4], 5, 7, 2, 1035642503668023, 966644683318189, 7676681700, 599335880000, 371628137800, 66, 602, 6368236854167815, 6, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .w4], 6, 6, 2, 1176048283044015, 1095588291094526, 8778378600, 513716720000, 453083313200, 74, 595, 6679090611113439, 7, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .d4], 2, 18, 2, 1134600967830361, 1092259008091244, 13345615800, 4203130800000, 308467432600, 30, 869, 6951007580415105, 2, 10, 0, 1⟩
]
private theorem eBatch_14_ok : eBatch_14.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_15 : List EarlyEntry := [
  ⟨[.h0 0, .hR 4, .d4], 3, 10, 2, 1092298337784975, 1045266018415958, 14020431000, 2335074000000, 508660553000, 36, 771, 5832386921035095, 5, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .d4], 4, 9, 2, 1390925636392990, 1332407795479978, 17165007900, 2101566600000, 738003737700, 42, 759, 7465566435951586, 5, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .d4], 5, 7, 2, 1577387046413597, 1508376945983763, 19956761700, 1634552400000, 963182117800, 48, 734, 7373833937405877, 6, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .d4], 6, 6, 2, 1812969324919097, 1732495010009608, 23101338600, 1401045600000, 1192525313200, 53, 722, 7727979784904425, 7, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4], 2, 18, 1, 583296748202680, 540967001151587, 1132927776, 277343585838, 33446699276, 66, 869, 8513116477571536, 2, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4], 3, 10, 1, 522993239092160, 475973874839716, 1065314427, 154079857890, 40837568374, 78, 771, 6331951013545706, 5, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4], 4, 9, 1, 650270886047618, 591768951350801, 1258791705, 138671872101, 55243418238, 91, 759, 7919919331965410, 5, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4], 5, 7, 1, 720597119612111, 651605560973655, 1414970322, 107855940114, 68647095161, 103, 734, 7649167862698055, 6, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4], 6, 6, 1, 817189646611223, 736736824592734, 1608447600, 92447993916, 83052947600, 115, 722, 7934923007457523, 7, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .w4, .d4], 7, 1, 4, 1455872415087862, 1367915456633146, 24834623100, 151463407489, 1405211058100, 59, 555, 1684717931856502, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .w4], 7, 1, 3, 951619506072596, 863678224897880, 9157343100, 85620260000, 517881418100, 78, 555, 1678068738545378, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .d4], 7, 1, 3, 1549977989626507, 1462021031171791, 24834623100, 151463407489, 1405211058100, 59, 661, 1822530938426635, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4], 7, 1, 2, 657344520570239, 569410744008389, 1652730234, 15408144153, 93450219323, 78, 661, 1807583694342172, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .w4, .d4], 7, 1, 3, 1482670349343942, 1394713390889226, 24834623100, 151463407489, 1405211058100, 59, 555, 1711515866112582, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .w4], 7, 1, 2, 977811060123644, 889869778948928, 9157343100, 85620260000, 517881418100, 82, 555, 1704523665186382, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .d4], 7, 1, 2, 1583519130092168, 1495562171637452, 24834623100, 151463407489, 1405211058100, 59, 661, 1856072078892296, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .w5, .d5], 7, 1, 4, 1134898372107584, 1046945209496318, 21038779650, 151463407489, 1190403341250, 53, 339, 1347499503767606, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .w5], 7, 1, 3, 841077953655149, 753139560691883, 6269131650, 58377450000, 354445417250, 71, 339, 1343677924532890, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .hR 4, .d5], 7, 1, 3, 1404794630266465, 1316841467655199, 21038779650, 151463407489, 1190403341250, 53, 661, 1819335479904443, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .w5, .d5], 7, 1, 3, 1159736054976992, 1071782892365726, 21038779650, 151463407489, 1190403341250, 53, 339, 1372337186637014, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .w5], 7, 1, 2, 865915636524558, 777977243561292, 6269131650, 58377450000, 354445417250, 71, 339, 1368515607402299, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 4, .d5], 7, 1, 2, 1436556397179115, 1348603234567849, 21038779650, 151463407489, 1190403341250, 53, 661, 1851097246817093, 10, 10, 0, 1⟩,
  ⟨[.h0 4, .hR 4], 2, 18, 1, 6274625915471324, 5978381668161295, 7869661434, 277343585838, 45258349300, 66, 869, 14194181320969324, 8, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4], 3, 10, 1, 6002005421861714, 5678039090348443, 7332767883, 154079857890, 69844702763, 78, 771, 11788598695701341, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4], 4, 9, 1, 7435531172823400, 7034257246105908, 8637172560, 138671872101, 95833344295, 91, 759, 14674371864863929, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4], 5, 7, 1, 8409871928301868, 7938396575419740, 9678534633, 107855940114, 120076286625, 103, 734, 15300693644853236, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4], 6, 6, 1, 9623472689886230, 9074711048864221, 10982939310, 92447993916, 146064928158, 115, 722, 16695711400769654, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .d4], 2, 18, 2, 6808844483259660, 6512514813142865, 93292468200, 4203130800000, 308467432600, 30, 869, 12625251095844404, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .d4], 3, 10, 2, 6547124079639989, 6223068381945601, 96698949000, 2335074000000, 508660553000, 36, 771, 11287212662890109, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .d4], 4, 9, 2, 8142409927707831, 7741026728128799, 117910034100, 2101566600000, 738003737700, 42, 759, 14217050727266427, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .d4], 5, 7, 2, 9223709926835262, 8752107674883467, 136577604300, 1634552400000, 963182117800, 48, 734, 15020156817827542, 8, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .d4], 6, 6, 2, 10566732215584695, 10017823768812596, 157788689400, 1401045600000, 1192525313200, 53, 722, 16481742675570023, 8, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .w4], 2, 18, 2, 6502639413958349, 6206362555481554, 40480828200, 1541147960000, 160576752600, 42, 690, 12150521794016597, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .w4], 3, 10, 2, 6202116938844252, 5878118998489864, 38941609000, 856193800000, 212882233000, 50, 626, 10575939439104372, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .w4], 4, 9, 2, 7684104380245536, 7282792720226504, 46370474100, 770574420000, 294337397700, 58, 618, 13223629921610982, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .w4], 5, 7, 2, 8681893604749689, 8210375412217894, 52518184300, 599335880000, 371628137800, 66, 602, 14014487955249481, 8, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .w4], 6, 6, 2, 9929727655029613, 9380917049897514, 59947049400, 513716720000, 453083313200, 74, 595, 15432769983099037, 8, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .w4, .d4], 2, 18, 3, 6718051344578448, 6421721674461653, 93292468200, 4203130800000, 308467432600, 30, 690, 11613646495026408, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .w4, .d4], 3, 10, 3, 6462267761890719, 6138212064196331, 96698949000, 2335074000000, 508660553000, 36, 626, 10397635648173439, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .w4, .d4], 4, 9, 3, 8036570224661257, 7635187025082225, 117910034100, 2101566600000, 738003737700, 42, 618, 13062044945989567, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .w4, .d4], 5, 7, 3, 9107432828304017, 8635830576352222, 136577604300, 1634552400000, 963182117800, 48, 602, 13911421258306521, 8, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .w4, .d4], 6, 6, 3, 10435809753570110, 9886901306798011, 157788689400, 1401045600000, 1192525313200, 53, 595, 15348139533678238, 8, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4], 2, 18, 2, 6101935216062578, 5805690968752549, 7869661434, 277343585838, 56075955645, 40, 869, 12743400994962937, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4], 3, 10, 2, 5814579678938898, 5490613347425627, 7332767883, 154079857890, 69844702763, 48, 771, 11151414466392225, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4], 4, 9, 2, 7186884191480063, 6785610264762571, 8637172560, 138671872101, 95833344295, 55, 759, 13989058853492672, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4], 5, 7, 2, 8154285874882148, 7682810522000020, 9678534633, 107855940114, 120076286625, 63, 734, 14752559434777436, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4], 6, 6, 2, 9351089689448353, 8802328048426344, 10982939310, 92447993916, 146064928158, 70, 722, 16182122463398077, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .d4], 2, 18, 3, 6529932568484801, 6233602898368006, 93292468200, 4203130800000, 308467432600, 30, 869, 12346339181069545, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .d4], 3, 10, 3, 6292921761207807, 5968866063513419, 96698949000, 2335074000000, 508660553000, 36, 771, 11033010344457927, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .d4], 4, 9, 3, 7824301583121488, 7422918383542456, 117910034100, 2101566600000, 738003737700, 42, 759, 13898942382680084, 7, 10, 1, 1⟩
]
private theorem eBatch_15_ok : eBatch_15.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_16 : List EarlyEntry := [
  ⟨[.h0 4, .p4, .hR 4, .d4], 5, 7, 3, 8906816440612267, 8435214188660472, 136577604300, 1634552400000, 963182117800, 48, 734, 14703263331604547, 8, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .d4], 6, 6, 3, 10235558322812829, 9686649876040730, 157788689400, 1401045600000, 1192525313200, 53, 722, 16150568782798157, 8, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .w4], 2, 18, 3, 6292533842975387, 5996256984498592, 40480828200, 1541147960000, 160576752600, 40, 690, 11845352360498587, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .w4], 3, 10, 3, 5993194226366933, 5669196286012545, 38941609000, 856193800000, 212882233000, 48, 626, 10338437055418853, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .w4], 4, 9, 3, 7413096132253541, 7011784472234509, 46370474100, 770574420000, 294337397700, 55, 618, 12918128545427024, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .w4], 5, 7, 3, 8406571229028567, 7935053036496772, 52518184300, 599335880000, 371628137800, 63, 602, 13718698907598811, 8, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .w4], 6, 6, 3, 9638418466584258, 9089607861452159, 59947049400, 513716720000, 453083313200, 70, 595, 15121705341830578, 8, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .w4, .d4], 2, 18, 4, 6503473187716254, 6207143517599459, 93292468200, 4203130800000, 308467432600, 30, 690, 11399068338164214, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .w4, .d4], 3, 10, 4, 6250144486964147, 5926088789269759, 96698949000, 2335074000000, 508660553000, 36, 626, 10185512373246867, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .w4, .d4], 4, 9, 4, 7762037258631907, 7360654059052875, 117910034100, 2101566600000, 738003737700, 42, 618, 12787511979960217, 7, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .w4, .d4], 5, 7, 4, 8828867950181829, 8357265698230034, 136577604300, 1634552400000, 963182117800, 48, 602, 13632856380184333, 8, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .w4, .d4], 6, 6, 4, 10141291800892431, 9592383354120332, 157788689400, 1401045600000, 1192525313200, 53, 595, 15053621581000559, 8, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .d4], 7, 1, 2, 9811524552191846, 9213752231472703, 168825714900, 151463407489, 1405211058100, 59, 661, 10084077500991974, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .w4], 7, 1, 2, 9205725585083322, 8608059838784179, 62251294900, 85620260000, 517881418100, 82, 555, 9932438190146060, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .w4, .d4], 7, 1, 3, 9710675771443620, 9112903450724477, 168825714900, 151463407489, 1405211058100, 59, 555, 9939521288212260, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4], 7, 1, 2, 8905385964167951, 8307771233990137, 11235173571, 15408144153, 165070772882, 78, 661, 10008283952037385, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .d4], 7, 1, 3, 9746403439694930, 9148631118975787, 168825714900, 151463407489, 1405211058100, 59, 661, 10018956388495058, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .w4], 7, 1, 3, 9147954059001019, 8550288312701876, 62251294900, 85620260000, 517881418100, 78, 555, 9874403291473801, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .w4, .d4], 7, 1, 4, 9652297865156286, 9054525544437143, 168825714900, 151463407489, 1405211058100, 59, 555, 9881143381924926, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .d5], 7, 1, 2, 9664718745135999, 9066972228624406, 143021507350, 151463407489, 1190403341250, 53, 661, 10079259594773977, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .w5], 7, 1, 2, 9093992349807442, 8496346237617849, 42617185350, 58377450000, 354445417250, 71, 339, 9596592320685183, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .hR 4, .w5, .d5], 7, 1, 3, 9387898402933877, 8790151886422284, 143021507350, 151463407489, 1190403341250, 53, 339, 9600499534593899, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .d5], 7, 1, 3, 9601377006192095, 9003630489680502, 143021507350, 151463407489, 1190403341250, 53, 661, 10015917855830073, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .w5], 7, 1, 3, 9037574694906779, 8439928582717186, 42617185350, 58377450000, 354445417250, 71, 339, 9540174665784520, 9, 10, 1, 1⟩,
  ⟨[.h0 4, .p4, .hR 4, .w5, .d5], 7, 1, 4, 9331480748033214, 8733734231521621, 143021507350, 151463407489, 1190403341250, 53, 339, 9544081879693236, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .w4, .d4], 2, 18, 4, 823506506821643, 781164547082526, 13345615800, 4203130800000, 308467432600, 30, 690, 5719101657269603, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .w4, .d4], 3, 10, 4, 813878600601441, 766846281232424, 14020431000, 2335074000000, 508660553000, 36, 626, 4749246486884161, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .w4, .d4], 4, 9, 4, 1040763894503312, 982246053590300, 17165007900, 2101566600000, 738003737700, 42, 618, 6066238615831622, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .w4, .d4], 5, 7, 4, 1191078795844182, 1122068695414348, 19956761700, 1634552400000, 963182117800, 48, 602, 5995067225846686, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .w4, .d4], 6, 6, 4, 1375444935861686, 1294970620952197, 23101338600, 1401045600000, 1192525313200, 53, 595, 6287774715969814, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .w4], 2, 18, 3, 608139859281544, 565805428102427, 5817055800, 1541147960000, 160576752600, 42, 690, 6256022239339792, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .w4], 3, 10, 3, 553777168434974, 506753215525957, 5653971000, 856193800000, 212882233000, 50, 626, 4927599668695094, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .w4], 4, 9, 3, 688359180307591, 629851748734579, 6755667900, 770574420000, 294337397700, 58, 618, 6227884721673037, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .w4], 5, 7, 3, 765611351629854, 696613531280020, 7676681700, 599335880000, 371628137800, 66, 602, 6098205702129646, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .w4], 6, 6, 3, 869446356001188, 788986364051699, 8778378600, 513716720000, 453083313200, 74, 595, 6372488684070612, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .d4], 2, 18, 3, 1036701644551068, 994359684811951, 13345615800, 4203130800000, 308467432600, 30, 1148, 8288339530522196, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .d4], 3, 10, 3, 1021635149574021, 974602830205004, 14020431000, 2335074000000, 508660553000, 36, 1008, 7077025837522581, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .d4], 4, 9, 3, 1303902964718067, 1245385123805055, 17165007900, 2101566600000, 738003737700, 42, 990, 9097390317973089, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .d4], 5, 7, 3, 1485959937478426, 1416949837048592, 19956761700, 1634552400000, 963182117800, 48, 955, 8944022888158134, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .d4], 6, 6, 3, 1711565207074522, 1631090892165033, 23101338600, 1401045600000, 1192525313200, 53, 938, 9331922335197450, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3], 2, 18, 2, 226148260189534, 183819123980207, 522086010, 122535273256, 15949451002, 97, 1148, 11215701099773442, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3], 3, 10, 2, 212901922066256, 165883140487705, 482640534, 68075190680, 18693929038, 114, 1008, 8019871352750792, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3], 4, 9, 2, 262776603073040, 204275360242319, 566925609, 61267671612, 24993569511, 132, 990, 9946468030941278, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3], 5, 7, 2, 295128007687362, 226137230484337, 633534891, 47652650968, 30785315202, 149, 955, 9464565720562044, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3], 6, 6, 2, 336335609933556, 255883678542701, 717819966, 40845149392, 37084956980, 167, 938, 9729524180580844, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .w4, .d4], 7, 2, 4, 1318903013095769, 1229952792613880, 25187446200, 467017200000, 1409375273400, 59, 563, 2580161232148901, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .w4], 7, 2, 3, 794803381810097, 705869010748208, 9338026200, 171239640000, 522045633400, 82, 563, 2583075042773241, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .d4], 7, 2, 3, 1619683938994859, 1530733718512970, 25187446200, 467017200000, 1409375273400, 59, 868, 3559779648824951, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .w5, .d5], 7, 2, 4, 951621553787183, 862675171116194, 21349635300, 395407896000, 1194587015500, 53, 346, 1807182640004827, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 3, .w5], 7, 2, 3, 642030239401768, 553098788552779, 6417813300, 116754300000, 358629091500, 71, 346, 1810405083766204, 9, 10, 1, 2⟩
]
private theorem eBatch_16_ok : eBatch_16.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_17 : List EarlyEntry := [
  ⟨[.h0 0, .hR 1, .hR 3, .d5], 7, 2, 3, 1419154553802149, 1330208171131160, 21349635300, 395407896000, 1194587015500, 53, 855, 3516922479046541, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 3, .w4, .d4], 2, 18, 3, 955166945173346, 904401745881190, 16033318800, 4203130800000, 308467432600, 30, 690, 5850762095621306, 7, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .w4, .d4], 3, 10, 3, 923807079919666, 867002544702986, 16947266000, 2335074000000, 508660553000, 36, 626, 4859174966202386, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .w4, .d4], 4, 9, 3, 1177938801277881, 1107121032671225, 20785859400, 2101566600000, 738003737700, 42, 618, 6203413522606191, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .w4, .d4], 5, 7, 3, 1339845450215105, 1256176101038697, 24206646200, 1634552400000, 963182117800, 48, 602, 6143833880217609, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .w4, .d4], 6, 6, 3, 1542598300041525, 1444937024539481, 28045239600, 1401045600000, 1192525313200, 53, 595, 6454928080149653, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .w4], 2, 18, 2, 739798795873246, 689042626901090, 7002998800, 1541147960000, 160576752600, 42, 690, 6387681175931494, 7, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .w4], 3, 10, 2, 663703905453198, 606909478996518, 6838506000, 856193800000, 212882233000, 50, 626, 5037526405713318, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .w4], 4, 9, 2, 825531894102159, 754726727815503, 8183539400, 770574420000, 294337397700, 58, 618, 6365057435467605, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .w4], 5, 7, 2, 914375392360777, 830720936904369, 9312926200, 599335880000, 371628137800, 66, 602, 6246969742860569, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .w4], 6, 6, 2, 1036596655861028, 938952767638984, 10657959600, 513716720000, 453083313200, 74, 595, 6539638983930452, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .d4], 2, 18, 2, 1168362082902770, 1117596883610614, 16033318800, 4203130800000, 308467432600, 30, 1148, 8419999968873898, 7, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .d4], 3, 10, 2, 1131563628892246, 1074759093675566, 16947266000, 2335074000000, 508660553000, 36, 1008, 7186954316840806, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .d4], 4, 9, 2, 1441077871492636, 1370260102885980, 20785859400, 2101566600000, 738003737700, 42, 990, 9234565224747658, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .d4], 5, 7, 2, 1634726591849348, 1551057242672940, 24206646200, 1634552400000, 963182117800, 48, 955, 9092789542529056, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .d4], 6, 6, 2, 1878718571254361, 1781057295752317, 28045239600, 1401045600000, 1192525313200, 53, 938, 9499075699377289, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3], 2, 18, 1, 357806118060831, 307056322778871, 629308604, 122535273256, 15949451002, 97, 1148, 11347358957644739, 7, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3], 3, 10, 1, 322827575913750, 266039403958266, 584004804, 68075190680, 18693929038, 114, 1008, 8129797006598286, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3], 4, 9, 1, 399948008989546, 329150339323244, 686919046, 61267671612, 24993569511, 132, 990, 10083639436857784, 8, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3], 5, 7, 1, 443890547298175, 360244636108685, 768659282, 47652650968, 30785315202, 149, 955, 9613328260172857, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3], 6, 6, 1, 503484183965953, 405850082129985, 871573524, 40845149392, 37084956980, 167, 938, 9896672754613241, 9, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .w4, .d4], 7, 2, 3, 1453209172291519, 1345049451750247, 30630413200, 467017200000, 1409375273400, 59, 563, 2714467391344651, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .w4], 7, 2, 2, 929106116065848, 820965669884576, 11356053200, 171239640000, 522045633400, 82, 563, 2717377777028992, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .d4], 7, 2, 2, 1753990098190610, 1645830377649338, 30630413200, 467017200000, 1409375273400, 59, 868, 3694085808020702, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .w5, .d5], 7, 2, 3, 1085926883660434, 977771830252562, 25963279800, 395407896000, 1194587015500, 53, 346, 1941487969878078, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .w5], 7, 2, 2, 776332342621019, 668195447689147, 7804803800, 116754300000, 358629091500, 71, 346, 1944707186985455, 10, 10, 0, 1⟩,
  ⟨[.h0 1, .hR 3, .d5], 7, 2, 2, 1553459883675400, 1445304830267528, 25963279800, 395407896000, 1194587015500, 53, 855, 3651227808919792, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .w4, .d4], 2, 18, 3, 894423240158814, 852081280419697, 13345615800, 4203130800000, 308467432600, 30, 690, 5790018390606774, 6, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .w4, .d4], 3, 10, 3, 867707828329275, 820675508960258, 14020431000, 2335074000000, 508660553000, 36, 626, 4803075714611995, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .w4, .d4], 4, 9, 3, 1107855188801633, 1049337347888621, 17165007900, 2101566600000, 738003737700, 42, 618, 6133329910129943, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .w4, .d4], 5, 7, 3, 1261570636567991, 1192560536138157, 19956761700, 1634552400000, 963182117800, 48, 602, 6065559066570495, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .w4, .d4], 6, 6, 3, 1453513455060997, 1373039140151508, 23101338600, 1401045600000, 1192525313200, 53, 595, 6365843235169125, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .w4], 2, 18, 2, 679056592618714, 636722161439597, 5817055800, 1541147960000, 160576752600, 42, 690, 6326938972676962, 6, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .w4], 3, 10, 2, 607606396162807, 560582443253790, 5653971000, 856193800000, 212882233000, 50, 626, 4981428896422927, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .w4], 4, 9, 2, 755450474605911, 696943043032899, 6755667900, 770574420000, 294337397700, 58, 618, 6294976015971357, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .w4], 5, 7, 2, 836103192353662, 767105372003828, 7676681700, 599335880000, 371628137800, 66, 602, 6168697542853454, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .w4], 6, 6, 2, 947514875200499, 867054883251010, 8778378600, 513716720000, 453083313200, 74, 595, 6450557203269923, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .d4], 2, 18, 2, 1107618377888238, 1065276418149121, 13345615800, 4203130800000, 308467432600, 30, 1148, 8359256263859366, 6, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .d4], 3, 10, 2, 1075464377301855, 1028432057932838, 14020431000, 2335074000000, 508660553000, 36, 1008, 7130855065250415, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .d4], 4, 9, 2, 1370994259016388, 1312476418103376, 17165007900, 2101566600000, 738003737700, 42, 990, 9164481612271410, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .d4], 5, 7, 2, 1556451778202234, 1487441677772400, 19956761700, 1634552400000, 963182117800, 48, 955, 9014514728881942, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .d4], 6, 6, 2, 1789633726273833, 1709159411364344, 23101338600, 1401045600000, 1192525313200, 53, 938, 9409990854396761, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3], 2, 18, 1, 297064993526705, 254735857317378, 522086010, 122535273256, 15949451002, 97, 1148, 11286617833110613, 6, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3], 3, 10, 1, 266731149794090, 219712368215539, 482640534, 68075190680, 18693929038, 114, 1008, 8073700580478626, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3], 4, 9, 1, 329867897371361, 271366654540640, 566925609, 61267671612, 24993569511, 132, 990, 10013559325239599, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3], 5, 7, 1, 365619848411170, 296629071208145, 633534891, 47652650968, 30785315202, 149, 955, 9535057561285852, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3], 6, 6, 1, 414404129132867, 333952197742012, 717819966, 40845149392, 37084956980, 167, 938, 9807592699780155, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .w4, .d4], 7, 1, 3, 1287800472960575, 1199843514505859, 24834623100, 151463407489, 1405211058100, 59, 555, 1516645989729215, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .w4], 7, 1, 2, 782941183740276, 694999902565560, 9157343100, 85620260000, 517881418100, 82, 555, 1509653788803014, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .d4], 7, 1, 2, 1564941058635514, 1476984100180798, 24834623100, 151463407489, 1405211058100, 59, 850, 1915425183416314, 10, 10, 0, 1⟩
]
private theorem eBatch_17_ok : eBatch_17.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_18 : List EarlyEntry := [
  ⟨[.h0 0, .hR 3, .w5, .d5], 7, 1, 3, 932301021359432, 844347858748166, 21038779650, 151463407489, 1190403341250, 53, 339, 1144902153019454, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .w5], 7, 1, 2, 638480602906998, 550542209943732, 6269131650, 58377450000, 354445417250, 71, 339, 1141080573784739, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .hR 3, .d5], 7, 1, 2, 1375206800834617, 1287253638223351, 21038779650, 151463407489, 1190403341250, 53, 850, 1908277484937917, 10, 10, 0, 1⟩,
  ⟨[.h0 3, .hR 3, .w4, .d4], 2, 18, 3, 2016751364089107, 1877888142885842, 43435298400, 4203130800000, 308467432600, 30, 690, 6912346514537067, 7, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .w4, .d4], 3, 10, 3, 1914636073285165, 1767027913326732, 43954988000, 2335074000000, 508660553000, 36, 626, 5850003959567885, 7, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .w4, .d4], 4, 9, 3, 2386014242127861, 2204663489662264, 53203249200, 2101566600000, 738003737700, 42, 618, 7411488963456171, 7, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .w4, .d4], 5, 7, 3, 2695186263173289, 2483686536204544, 61204571600, 1634552400000, 963182117800, 48, 602, 7499174693175793, 7, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .w4, .d4], 6, 6, 3, 3085162511601000, 2839941499189431, 70452832800, 1401045600000, 1192525313200, 53, 595, 7997492291709128, 6, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .w4], 2, 18, 2, 1801367507869007, 1662529023905742, 18698058400, 1541147960000, 160576752600, 42, 690, 7449249887927255, 7, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .w4], 3, 10, 2, 1654516709298698, 1506934847620265, 17656708000, 856193800000, 212882233000, 50, 626, 6028339209558818, 7, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .w4], 4, 9, 2, 2033587627772139, 1852269184806542, 20893749200, 770574420000, 294337397700, 58, 618, 7573113169137585, 7, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .w4], 5, 7, 2, 2269693414058961, 2058231372070216, 23519591600, 599335880000, 371628137800, 66, 602, 7602287764558753, 7, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .w4], 6, 6, 2, 2579134558500502, 2333957242288933, 26756632800, 513716720000, 453083313200, 74, 595, 8082176886569926, 6, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .d4], 2, 18, 2, 2229946501818531, 2091083280615266, 43435298400, 4203130800000, 308467432600, 30, 1148, 9481584387789659, 7, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .d4], 3, 10, 2, 2122392622257745, 1974784462299312, 43954988000, 2335074000000, 508660553000, 36, 1008, 8177783310206305, 7, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .d4], 4, 9, 2, 2649153312342615, 2467802559877018, 53203249200, 2101566600000, 738003737700, 42, 990, 10442640665597637, 7, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .d4], 5, 7, 2, 2990067404807532, 2778567677838787, 61204571600, 1634552400000, 963182117800, 48, 955, 10448130355487240, 7, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .d4], 6, 6, 2, 3421282782813835, 3176061770402266, 70452832800, 1401045600000, 1192525313200, 53, 938, 11041639910936763, 6, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3], 2, 18, 1, 1429689879159046, 1290868427805877, 1665448304, 122535273256, 21765198321, 97, 1148, 12412566240820742, 8, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3], 3, 10, 1, 1327758796987329, 1180193088824384, 1503192512, 68075190680, 32001527617, 114, 1008, 9121314168304233, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3], 4, 9, 1, 1627534965435464, 1446235665584723, 1750634344, 61267671612, 43369510236, 132, 990, 11293034211985952, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3], 5, 7, 1, 1823881839352266, 1612441377407177, 1939547944, 47652650968, 53851956033, 149, 955, 10971290910233343, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3], 6, 6, 1, 2076093427007888, 1830940680439343, 2186989776, 40845149392, 65219938651, 167, 938, 11442891384847778, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .w4, .d4], 7, 1, 3, 2810643158405406, 2546083855392813, 74713338800, 151463407489, 1405211058100, 59, 555, 3039488675174046, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .w4], 7, 1, 2, 2305752382005107, 2041240243452514, 27548878800, 85620260000, 517881418100, 82, 555, 3032464987067845, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .d4], 7, 1, 2, 3087783744080346, 2823224441067753, 74713338800, 151463407489, 1405211058100, 59, 850, 3438267868861146, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .w5, .d5], 7, 1, 3, 2455366103134880, 2190818219760887, 63293700200, 151463407489, 1190403341250, 53, 339, 2667967234794902, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .w5], 7, 1, 2, 2161516020444446, 1897012570956453, 18859814200, 58377450000, 354445417250, 71, 339, 2664115991322187, 9, 10, 1, 1⟩,
  ⟨[.h0 3, .hR 3, .d5], 7, 1, 2, 2898271882610065, 2633723999236072, 63293700200, 151463407489, 1190403341250, 53, 850, 3431342566713365, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .w4, .d4], 2, 18, 5, 846448168193593, 804106208454476, 13345615800, 4203130800000, 308467432600, 30, 690, 5742043318641553, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .w4, .d4], 3, 10, 5, 882621132832079, 835588813463062, 14020431000, 2335074000000, 508660553000, 36, 626, 4817989019114799, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .w4, .d4], 4, 9, 5, 1148813464670141, 1090295623757129, 17165007900, 2101566600000, 738003737700, 42, 618, 6174288185998451, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .w4, .d4], 5, 7, 5, 1337396550201540, 1268386449771706, 19956761700, 1634552400000, 963182117800, 48, 602, 6141384980204044, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .w4, .d4], 6, 6, 5, 1559499378635732, 1479025063726243, 23101338600, 1401045600000, 1192525313200, 53, 595, 6471829158743860, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .w4], 2, 18, 4, 635554106532726, 593219675353609, 5817055800, 1541147960000, 160576752600, 40, 690, 6188372624055926, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .w4], 3, 10, 4, 625720263114865, 578696310205848, 5653971000, 856193800000, 212882233000, 48, 626, 4970963092166785, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .w4], 4, 9, 4, 799933468511776, 741426036938764, 6755667900, 770574420000, 294337397700, 55, 618, 6304965881685259, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .w4], 5, 7, 4, 915171608388277, 846173788038443, 7676681700, 599335880000, 371628137800, 63, 602, 6227299286958521, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .w4], 6, 6, 4, 1056709563007558, 976249571058069, 8778378600, 513716720000, 453083313200, 70, 595, 6539996438253878, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .d4], 2, 18, 4, 998800269595583, 956458309856466, 13345615800, 4203130800000, 308467432600, 30, 1182, 8425340891391575, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .d4], 3, 10, 4, 1153086756819627, 1106054437450610, 14020431000, 2335074000000, 508660553000, 36, 1136, 7918851577263547, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .d4], 4, 9, 4, 1548091728373681, 1489573887460669, 17165007900, 2101566600000, 738003737700, 42, 1130, 10383304265687143, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .d4], 5, 7, 4, 1852648895945420, 1783638795515586, 19956761700, 1634552400000, 963182117800, 48, 1119, 10543766298157880, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .d4], 6, 6, 4, 2192865874841844, 2112391559932355, 23101338600, 1401045600000, 1192525313200, 53, 1113, 11194869609094772, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4], 2, 18, 3, 220588036117197, 178258579123786, 842870094, 272019620158, 18923320158, 40, 1720, 11518667047305197, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4], 3, 10, 3, 223528421567732, 176509226826298, 895803417, 151122097490, 32341786244, 48, 1541, 10229529771350928, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4], 4, 9, 3, 281344116281392, 222842339903536, 1100472744, 136009887741, 47242282617, 55, 1518, 13292472424086514, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4], 5, 7, 3, 323944598034278, 254953170900645, 1283465499, 105785507074, 61931027327, 63, 1474, 13195735303792158, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4], 6, 6, 3, 374532324479948, 294079622774233, 1488134826, 90673336156, 76831524244, 70, 1451, 13824561619212104, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .w4, .d4], 2, 18, 4, 957546935648976, 915204975909859, 13345615800, 4203130800000, 308467432600, 30, 690, 5853142086096936, 8, 10, 1, 2⟩
]
private theorem eBatch_18_ok : eBatch_18.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_19 : List EarlyEntry := [
  ⟨[.h0 0, .hR 1, .hR 2, .w4, .d4], 3, 10, 4, 953978644036969, 906946324667952, 14020431000, 2335074000000, 508660553000, 36, 626, 4889346530319689, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .w4, .d4], 4, 9, 4, 1223167691672984, 1164649850759972, 17165007900, 2101566600000, 738003737700, 42, 618, 6248642413001294, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .w4, .d4], 5, 7, 4, 1403108451306630, 1334098350876796, 19956761700, 1634552400000, 963182117800, 48, 602, 6207096881309134, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .w4, .d4], 6, 6, 4, 1622578879783229, 1542104564873740, 23101338600, 1401045600000, 1192525313200, 53, 595, 6534908659891357, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .w4], 2, 18, 3, 742180288108876, 699845856929759, 5817055800, 1541147960000, 160576752600, 42, 690, 6390062668167124, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .w4], 3, 10, 3, 693877211870502, 646853258961485, 5653971000, 856193800000, 212882233000, 50, 626, 5067699712130622, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .w4], 4, 9, 3, 870762977477263, 812255545904251, 6755667900, 770574420000, 294337397700, 58, 618, 6410288518842709, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .w4], 5, 7, 3, 977641007092302, 908643186742468, 7676681700, 599335880000, 371628137800, 66, 602, 6310235357592094, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .w4], 6, 6, 3, 1116580299922731, 1036120307973242, 8778378600, 513716720000, 453083313200, 74, 595, 6619622627992155, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .d4], 2, 18, 3, 1322948508577448, 1280606548838331, 13345615800, 4203130800000, 308467432600, 30, 1182, 8749489130373440, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .d4], 3, 10, 3, 1364202161641930, 1317169842272913, 14020431000, 2335074000000, 508660553000, 36, 1136, 8129966982085850, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .d4], 4, 9, 3, 1767485359274406, 1708967518361394, 17165007900, 2101566600000, 738003737700, 42, 1130, 10602697896587868, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .d4], 5, 7, 3, 2046147176563730, 1977137076133896, 19956761700, 1634552400000, 963182117800, 48, 1119, 10737264578776190, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .d4], 6, 6, 3, 2378314828934160, 2297840514024671, 23101338600, 1401045600000, 1192525313200, 53, 1113, 11380318563187088, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2], 2, 18, 2, 178744336245975, 136415465925508, 256197150, 64581104742, 9382471610, 122, 1720, 15520227993621299, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .hR 2], 3, 10, 2, 172573733380893, 125555190606863, 243836013, 35878412010, 10124168047, 145, 1541, 11684028775941436, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2], 4, 9, 2, 213436486758606, 154935521542266, 289311228, 32290570809, 13966449812, 167, 1518, 14651213314802322, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2], 5, 7, 2, 243236161829565, 174245691637324, 326524107, 25114897626, 17567674396, 189, 1474, 14117452763023103, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2], 6, 6, 2, 279404071876996, 198952486306785, 371999322, 21527065644, 21409956161, 212, 1451, 14585899806972169, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .w4, .d4], 7, 2, 5, 1535193200050007, 1446242979568118, 25187446200, 467017200000, 1409375273400, 59, 563, 2796451419103139, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .w4], 7, 2, 4, 1012306321383994, 923371950322105, 9338026200, 171239640000, 522045633400, 78, 563, 2798839551294962, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .d4], 7, 2, 4, 2243879481745899, 2154929261264010, 25187446200, 467017200000, 1409375273400, 59, 1090, 4678079856993975, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4], 7, 2, 3, 376575617035129, 287648956225003, 1627774437, 30224574822, 91096842746, 78, 1361, 5244824338305531, 10, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .w4, .d4], 7, 2, 4, 1558471481217106, 1469521260735217, 25187446200, 467017200000, 1409375273400, 59, 563, 2819729700270238, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .w4], 7, 2, 3, 1034371849931434, 945437478869545, 9338026200, 171239640000, 522045633400, 82, 563, 2822643510894578, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .d4], 7, 2, 3, 2312227215571434, 2223276995089545, 25187446200, 467017200000, 1409375273400, 59, 1090, 4746427590819510, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .w5, .d5], 7, 2, 5, 1093733674186563, 1004787291515574, 21349635300, 395407896000, 1194587015500, 53, 346, 1949294760404207, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .w5], 7, 2, 4, 784142359801149, 695210908952160, 6417813300, 116754300000, 358629091500, 71, 346, 1952517204165585, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .p4, .d5], 7, 2, 4, 1944413916142101, 1855467533471112, 21349635300, 395407896000, 1194587015500, 53, 855, 4042181841386493, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .w5, .d5], 7, 2, 4, 1107273533340670, 1018327150669681, 21349635300, 395407896000, 1194587015500, 53, 346, 1962834619558314, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .w5], 7, 2, 3, 797682218955255, 708750768106266, 6417813300, 116754300000, 358629091500, 71, 346, 1966057063319691, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .hR 2, .d5], 7, 2, 3, 2001556484479255, 1912610101808266, 21349635300, 395407896000, 1194587015500, 53, 855, 4099324409723647, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .w4, .d4], 2, 18, 4, 908197587076714, 857432387784558, 16033318800, 4203130800000, 308467432600, 30, 690, 5803792737524674, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .w4, .d4], 3, 10, 4, 944849352776100, 888044817559420, 16947266000, 2335074000000, 508660553000, 36, 626, 4880217239058820, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .w4, .d4], 4, 9, 4, 1226765358599260, 1155947589992604, 20785859400, 2101566600000, 738003737700, 42, 618, 6252240079927570, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .w4, .d4], 5, 7, 4, 1426663257099770, 1342993907923362, 24206646200, 1634552400000, 963182117800, 48, 602, 6230651687102274, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .w4, .d4], 6, 6, 4, 1662130497329686, 1564469221827642, 28045239600, 1401045600000, 1192525313200, 53, 595, 6574460277437814, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .w4], 2, 18, 3, 697302023655847, 646545854683691, 7002998800, 1541147960000, 160576752600, 40, 690, 6250120541179047, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .w4], 3, 10, 3, 687946740758886, 631152314302206, 6838506000, 856193800000, 212882233000, 48, 626, 5033189569810806, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .w4], 4, 9, 3, 877883169460895, 807078003174239, 8183539400, 770574420000, 294337397700, 55, 618, 6382915582634378, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .w4], 5, 7, 3, 1004435701646507, 920781246190099, 9312926200, 599335880000, 371628137800, 63, 602, 6316563380216751, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .w4], 6, 6, 3, 1159337617381512, 1061693729159468, 10657959600, 513716720000, 453083313200, 70, 595, 6642624492627832, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .d4], 2, 18, 3, 1060549688478704, 1009784489186548, 16033318800, 4203130800000, 308467432600, 30, 1182, 8487090310274696, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .d4], 3, 10, 3, 1215314976763648, 1158510441546968, 16947266000, 2335074000000, 508660553000, 36, 1136, 7981079797207568, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .d4], 4, 9, 3, 1626043622302800, 1555225853696144, 20785859400, 2101566600000, 738003737700, 42, 1130, 10461256159616262, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .d4], 5, 7, 3, 1941915602843650, 1858246253667242, 24206646200, 1634552400000, 963182117800, 48, 1119, 10633033005056110, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .d4], 6, 6, 3, 2295496993535798, 2197835718033754, 28045239600, 1401045600000, 1192525313200, 53, 1113, 11297500727788726, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4], 2, 18, 2, 283446559369931, 232696381104599, 1012291976, 272019620158, 18923320158, 40, 1720, 11581525570557931, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4], 3, 10, 2, 285931484219561, 229142813557679, 1082711202, 151122097490, 32341786244, 48, 1541, 10291932834002757, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4], 4, 9, 2, 359830464420045, 289032149125459, 1332547330, 136009887741, 47242282617, 55, 1518, 13370958772225167, 9, 10, 1, 1⟩
]
private theorem eBatch_19_ok : eBatch_19.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_20 : List EarlyEntry := [
  ⟨[.h0 1, .hR 2, .p4], 5, 7, 2, 414015183863512, 330368484580832, 1556752472, 105785507074, 61931027327, 63, 1474, 13285805889621392, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4], 6, 6, 2, 478085700523540, 380450663672496, 1806588600, 90673336156, 76831524244, 70, 1451, 13928114995255696, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .w4, .d4], 2, 18, 3, 1019260794427807, 968495595135651, 16033318800, 4203130800000, 308467432600, 30, 690, 5914855944875767, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .w4, .d4], 3, 10, 3, 1016206863980991, 959402328764311, 16947266000, 2335074000000, 508660553000, 36, 626, 4951574750263711, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .w4, .d4], 4, 9, 3, 1301119585602104, 1230301816995448, 20785859400, 2101566600000, 738003737700, 42, 618, 6326594306930414, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .w4, .d4], 5, 7, 3, 1492375158204860, 1408705809028452, 24206646200, 1634552400000, 963182117800, 48, 602, 6296363588207364, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .w4, .d4], 6, 6, 3, 1725209998477183, 1627548722975139, 28045239600, 1401045600000, 1192525313200, 53, 595, 6637539778585311, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .w4], 2, 18, 2, 803892645127707, 753136476155551, 7002998800, 1541147960000, 160576752600, 42, 690, 6451775025185955, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .w4], 3, 10, 2, 756103689514523, 699309263057843, 6838506000, 856193800000, 212882233000, 50, 626, 5129926189774643, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .w4], 4, 9, 2, 948712678426382, 877907512139726, 8183539400, 770574420000, 294337397700, 58, 618, 6488238219791828, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .w4], 5, 7, 2, 1066905100350532, 983250644894124, 9312926200, 599335880000, 371628137800, 66, 602, 6399499450850324, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .w4], 6, 6, 2, 1219208354296686, 1121564466074642, 10657959600, 513716720000, 453083313200, 74, 595, 6722250682366110, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .d4], 2, 18, 2, 1384662367356279, 1333897168064123, 16033318800, 4203130800000, 308467432600, 30, 1182, 8811202989152271, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .d4], 3, 10, 2, 1426430381585952, 1369625846369272, 16947266000, 2335074000000, 508660553000, 36, 1136, 8192195202029872, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .d4], 4, 9, 2, 1845437253203525, 1774619484596869, 20785859400, 2101566600000, 738003737700, 42, 1130, 10680649790516987, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .d4], 5, 7, 2, 2135413883461960, 2051744534285552, 24206646200, 1634552400000, 963182117800, 48, 1119, 10826531285674420, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .d4], 6, 6, 2, 2480945947628114, 2383284672126070, 28045239600, 1401045600000, 1192525313200, 53, 1113, 11482949681881042, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2], 2, 18, 1, 238527104822940, 187777630257176, 308592408, 64581104742, 7595052470, 122, 1720, 15583085123119064, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2], 3, 10, 1, 238145590175102, 181357707251644, 294972778, 35878412010, 12180198207, 145, 1541, 11746432290259085, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2], 4, 9, 1, 296333383130196, 225536049887978, 350494962, 32290570809, 16870422147, 167, 1518, 14729701981169382, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2], 5, 7, 1, 338780533629301, 255134994959349, 396139744, 25114897626, 21281371575, 189, 1474, 14207523145180993, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2], 6, 6, 1, 389578754483562, 291945072559190, 451661928, 21527065644, 25971595515, 212, 1451, 14689455550876081, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .w4, .d4], 7, 2, 4, 1637452648052133, 1529292927510861, 30630413200, 467017200000, 1409375273400, 59, 563, 2898710867105265, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .w4], 7, 2, 3, 1114562344446120, 1006421898264848, 11356053200, 171239640000, 522045633400, 78, 563, 2901095574357088, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .d4], 7, 2, 3, 2346138929748025, 2237979209206753, 30630413200, 467017200000, 1409375273400, 59, 1090, 4780339304996101, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4], 7, 2, 2, 479831132331262, 371700062671420, 1979531770, 30224574822, 91096842746, 78, 1361, 5348079853601664, 9, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .w4, .d4], 7, 2, 3, 1660730929219232, 1552571208677960, 30630413200, 467017200000, 1409375273400, 59, 563, 2921989148272364, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .w4], 7, 2, 2, 1136627872993561, 1028487426812289, 11356053200, 171239640000, 522045633400, 82, 563, 2924899533956705, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .d4], 7, 2, 2, 2414486663573561, 2306326943032289, 30630413200, 467017200000, 1409375273400, 59, 1090, 4848687038821637, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .w5, .d5], 7, 2, 4, 1195992292866190, 1087837239458318, 25963279800, 395407896000, 1194587015500, 53, 346, 2051553379083834, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .w5], 7, 2, 3, 886397751826775, 778260856894903, 7804803800, 116754300000, 358629091500, 71, 346, 2054772596191211, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .p4, .d5], 7, 2, 3, 2046672534821728, 1938517481413856, 25963279800, 395407896000, 1194587015500, 53, 855, 4144440460066120, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .w5, .d5], 7, 2, 3, 1209532152020297, 1101377098612425, 25963279800, 395407896000, 1194587015500, 53, 346, 2065093238237941, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .w5], 7, 2, 2, 899937610980882, 791800716049010, 7804803800, 116754300000, 358629091500, 71, 346, 2068312455345318, 8, 10, 1, 1⟩,
  ⟨[.h0 1, .hR 2, .d5], 7, 2, 2, 2103815103158882, 1995660049751010, 25963279800, 395407896000, 1194587015500, 53, 855, 4201583028403274, 8, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .w4, .d4], 2, 18, 4, 852313109225529, 809971149486412, 13345615800, 4203130800000, 308467432600, 30, 690, 5747908259673489, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .w4, .d4], 3, 10, 4, 886984855648829, 839952536279812, 14020431000, 2335074000000, 508660553000, 36, 626, 4822352741931549, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .w4, .d4], 4, 9, 4, 1153804502364835, 1095286661451823, 17165007900, 2101566600000, 738003737700, 42, 618, 6179279223693145, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .w4, .d4], 5, 7, 4, 1341732242133407, 1272722141703573, 19956761700, 1634552400000, 963182117800, 48, 602, 6145720672135911, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .w4, .d4], 6, 6, 4, 1563802796481915, 1483328481572426, 23101338600, 1401045600000, 1192525313200, 53, 595, 6476132576590043, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .w4], 2, 18, 3, 641419047564661, 599084616385544, 5817055800, 1541147960000, 160576752600, 40, 690, 6194237565087861, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .w4], 3, 10, 3, 630083985931615, 583060033022598, 5653971000, 856193800000, 212882233000, 48, 626, 4975326814983535, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .w4], 4, 9, 3, 804924506206469, 746417074633457, 6755667900, 770574420000, 294337397700, 55, 618, 6309956919379952, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .w4], 5, 7, 3, 919507300320145, 850509479970311, 7676681700, 599335880000, 371628137800, 63, 602, 6231634978890389, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .w4], 6, 6, 3, 1061012980853741, 980552988904252, 8778378600, 513716720000, 453083313200, 70, 595, 6544299856100061, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .d4], 2, 18, 3, 1004665210627519, 962323250888402, 13345615800, 4203130800000, 308467432600, 30, 1182, 8431205832423511, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .d4], 3, 10, 3, 1157450479636377, 1110418160267360, 14020431000, 2335074000000, 508660553000, 36, 1136, 7923215300080297, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .d4], 4, 9, 3, 1553082766068374, 1494564925155362, 17165007900, 2101566600000, 738003737700, 42, 1130, 10388295303381836, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4, .d4], 5, 7, 3, 1856984587877287, 1787974487447453, 19956761700, 1634552400000, 963182117800, 48, 1119, 10548101990089747, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .d4], 6, 6, 3, 2197169292688027, 2116694977778538, 23101338600, 1401045600000, 1192525313200, 53, 1113, 11199173026940955, 9, 10, 1, 1⟩
]
private theorem eBatch_20_ok : eBatch_20.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_21 : List EarlyEntry := [
  ⟨[.h0 0, .hR 2, .p4], 2, 18, 2, 226452977149133, 184123520155722, 842870094, 272019620158, 18923320158, 40, 1720, 11524531988337133, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .p4], 3, 10, 2, 228829411716610, 181810216975176, 895803417, 151122097490, 32341786244, 48, 1541, 10234830761499806, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4], 4, 9, 2, 286486389014970, 227984612637114, 1100472744, 136009887741, 47242282617, 55, 1518, 13297614696820092, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4], 5, 7, 2, 328280289966145, 259288862832512, 1283465499, 105785507074, 61931027327, 63, 1474, 13200070995724025, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4], 6, 6, 2, 378835742326131, 298383040620416, 1488134826, 90673336156, 76831524244, 70, 1451, 13828865037058287, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .w4, .d4], 2, 18, 3, 963411876680911, 921069916941794, 13345615800, 4203130800000, 308467432600, 30, 690, 5859007027128871, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .w4, .d4], 3, 10, 3, 958342366853720, 911310047484703, 14020431000, 2335074000000, 508660553000, 36, 626, 4893710253136440, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .w4, .d4], 4, 9, 3, 1228158729367678, 1169640888454666, 17165007900, 2101566600000, 738003737700, 42, 618, 6253633450695988, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .w4, .d4], 5, 7, 3, 1407444143238497, 1338434042808663, 19956761700, 1634552400000, 963182117800, 48, 602, 6211432573241001, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .w4, .d4], 6, 6, 3, 1626882297629412, 1546407982719923, 23101338600, 1401045600000, 1192525313200, 53, 595, 6539212077737540, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .w4], 2, 18, 2, 748045229140812, 705710797961695, 5817055800, 1541147960000, 160576752600, 42, 690, 6395927609199060, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .w4], 3, 10, 2, 698240934687252, 651216981778235, 5653971000, 856193800000, 212882233000, 50, 626, 5072063434947372, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .w4], 4, 9, 2, 875754015171956, 817246583598944, 6755667900, 770574420000, 294337397700, 58, 618, 6415279556537402, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .w4], 5, 7, 2, 981976699024169, 912978878674335, 7676681700, 599335880000, 371628137800, 66, 602, 6314571049523961, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .w4], 6, 6, 2, 1120883717768914, 1040423725819425, 8778378600, 513716720000, 453083313200, 74, 595, 6623926045838338, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .d4], 2, 18, 2, 1328813449609383, 1286471489870266, 13345615800, 4203130800000, 308467432600, 30, 1182, 8755354071405375, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .d4], 3, 10, 2, 1368565884458680, 1321533565089663, 14020431000, 2335074000000, 508660553000, 36, 1136, 8134330704902600, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .d4], 4, 9, 2, 1772476396969099, 1713958556056087, 17165007900, 2101566600000, 738003737700, 42, 1130, 10607688934282561, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2, .d4], 5, 7, 2, 2050482868495597, 1981472768065763, 19956761700, 1634552400000, 963182117800, 48, 1119, 10741600270708057, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .d4], 6, 6, 2, 2382618246780343, 2302143931870854, 23101338600, 1401045600000, 1192525313200, 53, 1113, 11384621981033271, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2], 2, 18, 1, 184609277277911, 142280406957444, 256197150, 64581104742, 9382471610, 122, 1720, 15526092934653235, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 2], 3, 10, 1, 177874723529771, 130856180755741, 243836013, 35878412010, 10124168047, 145, 1541, 11689329766090314, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2], 4, 9, 1, 218578759492184, 160077794275844, 289311228, 32290570809, 13966449812, 167, 1518, 14656355587535900, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2], 5, 7, 1, 247571853761432, 178581383569191, 326524107, 25114897626, 17567674396, 189, 1474, 14121788454954970, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2], 6, 6, 1, 283707489723179, 203255904152968, 371999322, 21527065644, 21409956161, 212, 1451, 14590203224818352, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .w4, .d4], 7, 1, 4, 1460778484861354, 1372821526406638, 24834623100, 151463407489, 1405211058100, 59, 555, 1689624001629994, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .w4], 7, 1, 3, 956525575846087, 868584294671371, 9157343100, 85620260000, 517881418100, 78, 555, 1682974808318869, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .d4], 7, 1, 3, 2156626550863230, 2068669592408514, 24834623100, 151463407489, 1405211058100, 59, 1084, 2603596893524862, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4], 7, 1, 2, 360624552432042, 272690822502561, 1606097865, 15112365073, 90885129370, 78, 1339, 2683257932405832, 10, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .w4, .d4], 7, 1, 3, 1472417700211693, 1384460741756977, 24834623100, 151463407489, 1405211058100, 59, 555, 1701263216980333, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .w4], 7, 1, 2, 967558410991395, 879617129816679, 9157343100, 85620260000, 517881418100, 82, 555, 1694271016054133, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .d4], 7, 1, 2, 2190800637299966, 2102843678845250, 24834623100, 151463407489, 1405211058100, 59, 1084, 2637770979961598, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .w5, .d5], 7, 1, 4, 1028630610073558, 940677447462292, 21038779650, 151463407489, 1190403341250, 53, 339, 1241231741733580, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .w5], 7, 1, 3, 734810191621123, 646871798657857, 6269131650, 58377450000, 354445417250, 71, 339, 1237410162498864, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .p4, .d5], 7, 1, 3, 1865431636505694, 1777478473894428, 21038779650, 151463407489, 1190403341250, 53, 850, 2398502320608994, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .w5, .d5], 7, 1, 3, 1035400583138865, 947447420527599, 21038779650, 151463407489, 1190403341250, 53, 339, 1248001714798887, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .w5], 7, 1, 2, 741580164686430, 653641771723164, 6269131650, 58377450000, 354445417250, 71, 339, 1244180135564171, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 2, .d5], 7, 1, 2, 1894003104208716, 1806049941597450, 21038779650, 151463407489, 1190403341250, 53, 850, 2427073788312016, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .w4, .d4], 2, 18, 4, 1030300435974422, 963993218452082, 20940193800, 4203130800000, 308467432600, 30, 690, 5925895586422382, 8, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .w4, .d4], 3, 10, 4, 1067550727629805, 993556910626422, 22081641000, 2335074000000, 508660553000, 36, 626, 5002918613912525, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .w4, .d4], 4, 9, 4, 1380136665504106, 1287960809265431, 27064296900, 2101566600000, 738003737700, 42, 618, 6405611386832416, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .w4, .d4], 5, 7, 4, 1603257275236903, 1494421252910131, 31498208700, 1634552400000, 963182117800, 48, 602, 6407245705239407, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .w4, .d4], 6, 6, 4, 1866125742619982, 1739128988122258, 36480864600, 1401045600000, 1192525313200, 53, 595, 6778455522728110, 6, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .w4], 2, 18, 3, 819402101593555, 753106685351215, 9138913800, 1541147960000, 160576752600, 40, 690, 6372220619116755, 8, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .w4], 3, 10, 3, 810645050912591, 736664407369208, 8908181000, 856193800000, 212882233000, 48, 626, 5155887879964511, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .w4], 4, 9, 3, 1031250668385741, 939091222447066, 10653996900, 770574420000, 294337397700, 55, 618, 6536283081559224, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .w4], 5, 7, 3, 1181025232743641, 1072208591176869, 12117448700, 599335880000, 371628137800, 63, 602, 6493152911313885, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .w4], 6, 6, 3, 1363327632351809, 1236353495454085, 13863264600, 513716720000, 453083313200, 70, 595, 6846614507598129, 6, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .d4], 2, 18, 3, 1182652537376412, 1116345319854072, 20940193800, 4203130800000, 308467432600, 30, 1182, 8609193159172404, 8, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .d4], 3, 10, 3, 1338016351617353, 1264022534613970, 22081641000, 2335074000000, 508660553000, 36, 1136, 8103781172061273, 7, 10, 1, 1⟩
]
private theorem eBatch_21_ok : eBatch_21.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_22 : List EarlyEntry := [
  ⟨[.h0 2, .hR 2, .p4, .d4], 4, 9, 3, 1779414929207646, 1687239072968971, 27064296900, 2101566600000, 738003737700, 42, 1130, 10614627466521108, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .d4], 5, 7, 3, 2118509620980783, 2009673598654011, 31498208700, 1634552400000, 963182117800, 48, 1119, 10809627023193243, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .d4], 6, 6, 3, 2499492238826095, 2372495484328371, 36480864600, 1401045600000, 1192525313200, 53, 1113, 11501495973079023, 6, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4], 2, 18, 2, 407412688224678, 341125088635260, 1322260878, 272019620158, 18923320158, 40, 1720, 11705491699412678, 8, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4], 3, 10, 2, 409584228003758, 335611081861908, 1410779467, 151122097490, 32341786244, 48, 1541, 10415585577786954, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4], 4, 9, 2, 514372122679740, 422221595658559, 1735079406, 136009887741, 47242282617, 55, 1518, 13525500430484862, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4], 5, 7, 2, 591952058245044, 483145508430677, 2025696295, 105785507074, 61931027327, 63, 1474, 13463742764002924, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4], 6, 6, 2, 683625540083386, 556662916454028, 2349996234, 90673336156, 76831524244, 70, 1451, 14133654834815542, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .w4, .d4], 2, 18, 3, 1141303813670474, 1074996596148134, 20940193800, 4203130800000, 308467432600, 30, 690, 6036898964118434, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .w4, .d4], 3, 10, 3, 1138908238834695, 1064914421831312, 22081641000, 2335074000000, 508660553000, 36, 626, 5074276125117415, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .w4, .d4], 4, 9, 3, 1454490892506950, 1362315036268275, 27064296900, 2101566600000, 738003737700, 42, 618, 6479965613835260, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .w4, .d4], 5, 7, 3, 1668969176341993, 1560133154015221, 31498208700, 1634552400000, 963182117800, 48, 602, 6472957606344497, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .w4, .d4], 6, 6, 3, 1929205243767479, 1802208489269755, 36480864600, 1401045600000, 1192525313200, 53, 595, 6841535023875607, 6, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .w4], 2, 18, 2, 925932893410375, 859637477168035, 9138913800, 1541147960000, 160576752600, 42, 690, 6573815273468623, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .w4], 3, 10, 2, 878801999668228, 804821356124845, 8908181000, 856193800000, 212882233000, 50, 626, 5252624499928348, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .w4], 4, 9, 2, 1102080177351228, 1009920731412553, 10653996900, 770574420000, 294337397700, 58, 618, 6641605718716674, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .w4], 5, 7, 2, 1243494631447665, 1134677989880893, 12117448700, 599335880000, 371628137800, 66, 602, 6576088981947457, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .w4], 6, 6, 2, 1423198369266982, 1296224232369258, 13863264600, 513716720000, 453083313200, 74, 595, 6926240697336406, 6, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .d4], 2, 18, 2, 1506705386598946, 1440398169076606, 20940193800, 4203130800000, 308467432600, 30, 1182, 8933246008394938, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .d4], 3, 10, 2, 1549131756439656, 1475137939436273, 22081641000, 2335074000000, 508660553000, 36, 1136, 8314896576883576, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .d4], 4, 9, 2, 1998808560108371, 1906632703869696, 27064296900, 2101566600000, 738003737700, 42, 1130, 10834021097421833, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .d4], 5, 7, 2, 2312007901599093, 2203171879272321, 31498208700, 1634552400000, 963182117800, 48, 1119, 11003125303811553, 7, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .d4], 6, 6, 2, 2684941192918411, 2557944438420687, 36480864600, 1401045600000, 1192525313200, 53, 1113, 11686944927171339, 6, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2], 2, 18, 1, 366568063519187, 300281383560041, 402630606, 64581104742, 9963281644, 122, 1720, 15707052727636031, 8, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2], 3, 10, 1, 367512726083999, 293540606501353, 384220263, 35878412010, 15887902037, 145, 1541, 11870085854565952, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2], 4, 9, 1, 458631127048871, 366481878821910, 456285186, 32290570809, 21977144947, 167, 1518, 14884247719877657, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2], 5, 7, 1, 526174467686593, 417369428143450, 515425071, 25114897626, 27697524448, 189, 1474, 14385459669903483, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2], 6, 6, 1, 606462466619936, 479501605496818, 587489994, 21527065644, 33786767358, 212, 1451, 14894999448668262, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .w4, .d4], 7, 1, 4, 1759106407160325, 1620044935906165, 39268544100, 151463407489, 1405211058100, 59, 555, 1987951923928965, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .w4], 7, 1, 3, 1254844386505059, 1115807704170899, 14479624100, 85620260000, 517881418100, 78, 555, 1981293618977841, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .d4], 7, 1, 3, 2454954473162202, 2315893001908042, 39268544100, 151463407489, 1405211058100, 59, 1084, 2901924815823834, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4], 7, 1, 2, 660403680102874, 521378937828841, 2539563973, 15112365073, 90885129370, 78, 1339, 2983037060076664, 10, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .w4, .d4], 7, 1, 3, 1770745622510665, 1631684151256505, 39268544100, 151463407489, 1405211058100, 59, 555, 1999591139279305, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .w4], 7, 1, 2, 1265877221650366, 1126840539316206, 14479624100, 85620260000, 517881418100, 82, 555, 1992589826713104, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .d4], 7, 1, 2, 2489128559598938, 2350067088344778, 39268544100, 151463407489, 1405211058100, 59, 1084, 2936098902260570, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .w5, .d5], 7, 1, 4, 1326956326227029, 1187900856961819, 33266555150, 151463407489, 1190403341250, 53, 339, 1539557457887051, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .w5], 7, 1, 3, 1033127323650595, 894095208157385, 9912783150, 58377450000, 354445417250, 71, 339, 1535727294528336, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .p4, .d5], 7, 1, 3, 2163757352659166, 2024701883393956, 33266555150, 151463407489, 1190403341250, 53, 850, 2696828036762466, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .w5, .d5], 7, 1, 3, 1333726299292337, 1194670830027127, 33266555150, 151463407489, 1190403341250, 53, 339, 1546327430952359, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .w5], 7, 1, 2, 1039897296715902, 900865181222692, 9912783150, 58377450000, 354445417250, 71, 339, 1542497267593643, 9, 10, 1, 1⟩,
  ⟨[.h0 2, .hR 2, .d5], 7, 1, 2, 2192328820362188, 2053273351096978, 33266555150, 151463407489, 1190403341250, 53, 850, 2725399504465488, 9, 10, 1, 1⟩,
  ⟨[.h0 0, .hR 1, .p4, .w4, .d4], 2, 18, 4, 927709632900733, 885367673161616, 13345615800, 4203130800000, 308467432600, 30, 690, 5823304783348693, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .w4, .d4], 3, 10, 4, 1012602951552194, 965570632183177, 14020431000, 2335074000000, 508660553000, 36, 626, 4947970837834914, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .w4, .d4], 4, 9, 4, 1331198590864062, 1272680749951050, 17165007900, 2101566600000, 738003737700, 42, 618, 6356673312192372, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .w4, .d4], 5, 7, 4, 1566676748241375, 1497666647811541, 19956761700, 1634552400000, 963182117800, 48, 602, 6370665178243879, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .w4, .d4], 6, 6, 4, 1837138694624030, 1756664379714541, 23101338600, 1401045600000, 1192525313200, 53, 595, 6749468474732158, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .w4], 2, 18, 3, 716815571239866, 674481140060749, 5817055800, 1541147960000, 160576752600, 40, 690, 6269634088763066, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .w4], 3, 10, 3, 755702081834980, 708678128925963, 5653971000, 856193800000, 212882233000, 48, 626, 5100944910886900, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .w4], 4, 9, 3, 982318594705697, 923811163132685, 6755667900, 770574420000, 294337397700, 55, 618, 6487351007879180, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .w4], 5, 7, 3, 1144451806428113, 1075453986078279, 7676681700, 599335880000, 371628137800, 63, 602, 6456579484998357, 9, 10, 1, 2⟩
]
private theorem eBatch_22_ok : eBatch_22.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_23 : List EarlyEntry := [
  ⟨[.h0 0, .hR 1, .p4, .w4], 6, 6, 3, 1334348878995856, 1253888887046367, 8778378600, 513716720000, 453083313200, 70, 595, 6817635754242176, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .d4], 2, 18, 3, 1118949940729390, 1076607980990273, 13345615800, 4203130800000, 308467432600, 30, 1182, 8545490562525382, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .d4], 3, 10, 3, 1396224909962599, 1349192590593582, 14020431000, 2335074000000, 508660553000, 36, 1136, 8161989730406519, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .d4], 4, 9, 3, 1906844788201887, 1848326947288875, 17165007900, 2101566600000, 738003737700, 42, 1130, 10742057325515349, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .d4], 5, 7, 3, 2334776166579542, 2265766066149708, 19956761700, 1634552400000, 963182117800, 48, 1119, 11025893568792002, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .d4], 6, 6, 3, 2797620247020618, 2717145932111129, 23101338600, 1401045600000, 1192525313200, 53, 1113, 11799623981273546, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4], 2, 18, 2, 253258570857676, 210929113864265, 842870094, 272019620158, 18923320158, 40, 1983, 12980411787204370, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4], 3, 10, 2, 260839676691704, 213820481950270, 895803417, 151122097490, 32341786244, 48, 1923, 12568817597041532, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4], 4, 9, 2, 332208002039535, 273706225661679, 1100472744, 136009887741, 47242282617, 55, 1916, 16579735249362399, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .w4, .d4], 2, 18, 3, 1400021673038364, 1357679713299247, 13345615800, 4203130800000, 308467432600, 30, 690, 6295616823486324, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .w4, .d4], 3, 10, 3, 1362540482094762, 1315508162725745, 14020431000, 2335074000000, 508660553000, 36, 626, 5297908368377482, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .w4, .d4], 4, 9, 3, 1739984456774892, 1681466615861880, 17165007900, 2101566600000, 738003737700, 42, 618, 6765459178103202, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .w4, .d4], 5, 7, 3, 1981889110481085, 1912879010051251, 19956761700, 1634552400000, 963182117800, 48, 602, 6785877540483589, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .w4, .d4], 6, 6, 3, 2283357211893523, 2202882896984034, 23101338600, 1401045600000, 1192525313200, 53, 595, 7195686992001651, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .w4], 2, 18, 2, 1184655025498265, 1142320594319148, 5817055800, 1541147960000, 160576752600, 42, 690, 6832537405556513, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .w4], 3, 10, 2, 1102439049928295, 1055415097019278, 5653971000, 856193800000, 212882233000, 50, 626, 5476261550188415, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .w4], 4, 9, 2, 1387579742579171, 1329072311006159, 6755667900, 770574420000, 294337397700, 58, 618, 6927105283944617, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .w4], 5, 7, 2, 1556421666266757, 1487423845916923, 7676681700, 599335880000, 371628137800, 66, 602, 6889016016766549, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .w4], 6, 6, 2, 1777358632033025, 1696898640083536, 8778378600, 513716720000, 453083313200, 74, 595, 7280400960102449, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .d4], 2, 18, 2, 2219393691444932, 2177051731705815, 13345615800, 4203130800000, 308467432600, 30, 1182, 9645934313240924, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .d4], 3, 10, 2, 2300741147668295, 2253708828299278, 14020431000, 2335074000000, 508660553000, 36, 1136, 9066505968112215, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .d4], 4, 9, 2, 2992181494145837, 2933663653232825, 17165007900, 2101566600000, 738003737700, 42, 1130, 11827394031459299, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .d4], 5, 7, 2, 3470110206386757, 3401100105956923, 19956761700, 1634552400000, 963182117800, 48, 1119, 12161227608599217, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .d4], 6, 6, 2, 4038191791766358, 3957717476856869, 23101338600, 1401045600000, 1192525313200, 53, 1113, 13040195526019286, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1], 2, 18, 1, 174896115494444, 132567305006295, 196364832, 49695016492, 9382471610, 217, 3084, 27600055487919212, 8, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .w4, .d4], 7, 2, 4, 1840522697288146, 1751572476806257, 25187446200, 467017200000, 1409375273400, 59, 563, 3101780916341278, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .w4], 7, 2, 3, 1317635818622133, 1228701447560244, 9338026200, 171239640000, 522045633400, 78, 563, 3104169048533101, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .d4], 7, 2, 3, 2994817473433562, 2905867252951673, 25187446200, 467017200000, 1409375273400, 59, 1090, 5429017848681638, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .w4, .d4], 7, 2, 3, 2154975364420537, 2066025143938648, 25187446200, 467017200000, 1409375273400, 59, 563, 3416233583473669, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .w4], 7, 2, 2, 1630875733134865, 1541941362072976, 9338026200, 171239640000, 522045633400, 82, 563, 3419147394098009, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .d4], 7, 2, 2, 3923554769434865, 3834604548952976, 25187446200, 467017200000, 1409375273400, 59, 1090, 6357755144682941, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .w5, .d5], 7, 2, 4, 1316468922406002, 1227522539735013, 21349635300, 395407896000, 1194587015500, 53, 346, 2172030008623646, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .w5], 7, 2, 3, 1006877608020588, 917946157171599, 6417813300, 116754300000, 358629091500, 71, 346, 2175252452385024, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .p4, .d5], 7, 2, 3, 2586959272290302, 2498012889619313, 21349635300, 395407896000, 1194587015500, 53, 855, 4684727197534694, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .w5, .d5], 7, 2, 3, 1515806236399746, 1426859853728757, 21349635300, 395407896000, 1194587015500, 53, 346, 2371367322617390, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .w5], 7, 2, 2, 1206214922014332, 1117283471165343, 6417813300, 116754300000, 358629091500, 71, 346, 2374589766378768, 9, 10, 1, 2⟩,
  ⟨[.h0 0, .hR 1, .d5], 7, 2, 2, 3366159908844332, 3277213526173343, 21349635300, 395407896000, 1194587015500, 53, 855, 5463927834088724, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .w4, .d4], 2, 18, 4, 981423960446078, 930658761153922, 16033318800, 4203130800000, 308467432600, 30, 690, 5877019110894038, 8, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .w4, .d4], 3, 10, 4, 1067255869211408, 1010451333994728, 16947266000, 2335074000000, 508660553000, 36, 626, 5002623755494128, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .w4, .d4], 4, 9, 4, 1399824299875431, 1329006531268775, 20785859400, 2101566600000, 738003737700, 42, 618, 6425299021203741, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .w4, .d4], 5, 7, 4, 1646078903273771, 1562409554097363, 24206646200, 1634552400000, 963182117800, 48, 602, 6450067333276275, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .w4, .d4], 6, 6, 4, 1928939173153682, 1831277897651638, 28045239600, 1401045600000, 1192525313200, 53, 595, 6841268953261810, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .w4], 2, 18, 3, 770528397025211, 719772228053055, 7002998800, 1541147960000, 160576752600, 40, 690, 6323346914548411, 8, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .w4], 3, 10, 3, 810353257194194, 753558830737514, 6838506000, 856193800000, 212882233000, 48, 626, 5155596086246114, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .w4], 4, 9, 3, 1050942110737066, 980136944450410, 8183539400, 770574420000, 294337397700, 55, 618, 6555974523910549, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .w4], 5, 7, 3, 1223851347820508, 1140196892364100, 9312926200, 599335880000, 371628137800, 63, 602, 6535979026390752, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .w4], 6, 6, 3, 1426146293205508, 1328502404983464, 10657959600, 513716720000, 453083313200, 70, 595, 6909433168451828, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .d4], 2, 18, 3, 1172664268274735, 1121899068982579, 16033318800, 4203130800000, 308467432600, 30, 1182, 8599204890070727, 8, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .d4], 3, 10, 3, 1450877827621813, 1394073292405133, 16947266000, 2335074000000, 508660553000, 36, 1136, 8216642648065733, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .d4], 4, 9, 3, 1975470497213256, 1904652728606600, 20785859400, 2101566600000, 738003737700, 42, 1130, 10810683034526718, 9, 10, 1, 2⟩
]
private theorem eBatch_23_ok : eBatch_23.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_24 : List EarlyEntry := [
  ⟨[.h0 1, .hR 1, .p4, .d4], 5, 7, 3, 2414178321611937, 2330508972435529, 24206646200, 1634552400000, 963182117800, 48, 1119, 11105295723824397, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .d4], 6, 6, 3, 2889420725550270, 2791759450048226, 28045239600, 1401045600000, 1192525313200, 53, 1113, 11891424459803198, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4], 2, 18, 2, 307286222830578, 256536044565246, 1012291976, 272019620158, 18923320158, 40, 1983, 13034439439177272, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4], 3, 10, 2, 315693709362406, 258905038700524, 1082711202, 151122097490, 32341786244, 48, 1923, 12623671629712234, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4], 4, 9, 2, 401495558530572, 330697243235986, 1332547330, 136009887741, 47242282617, 55, 1916, 16649022805853436, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .w4, .d4], 2, 18, 3, 1452798961973307, 1402033762681151, 16033318800, 4203130800000, 308467432600, 30, 690, 6348394112421267, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .w4, .d4], 3, 10, 3, 1417088849264694, 1360284314048014, 16947266000, 2335074000000, 508660553000, 36, 626, 5352456735547414, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .w4, .d4], 4, 9, 3, 1808318200572722, 1737500431966066, 20785859400, 2101566600000, 738003737700, 42, 618, 6833792921901032, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .w4, .d4], 5, 7, 3, 2060892803019069, 1977223453842661, 24206646200, 1634552400000, 963182117800, 48, 602, 6864881233021573, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .w4, .d4], 6, 6, 3, 2374724246013355, 2277062970511311, 28045239600, 1401045600000, 1192525313200, 53, 595, 7287054026121483, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .w4], 2, 18, 2, 1237430812673207, 1186674643701051, 7002998800, 1541147960000, 160576752600, 42, 690, 6885313192731455, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .w4], 3, 10, 2, 1156985674798226, 1100191248341546, 6838506000, 856193800000, 212882233000, 50, 626, 5530808175058346, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .w4], 4, 9, 2, 1455911293397000, 1385106127110344, 8183539400, 770574420000, 294337397700, 58, 618, 6995436834762446, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .w4], 5, 7, 2, 1635422745164740, 1551768289708332, 9312926200, 599335880000, 371628137800, 66, 602, 6968017095664532, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .w4], 6, 6, 2, 1868722601832857, 1771078713610813, 10657959600, 513716720000, 453083313200, 74, 595, 7371764929902281, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .d4], 2, 18, 2, 2272170980379874, 2221405781087718, 16033318800, 4203130800000, 308467432600, 30, 1182, 9698711602175866, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .d4], 3, 10, 2, 2355289514838226, 2298484979621546, 16947266000, 2335074000000, 508660553000, 36, 1136, 9121054335282146, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .d4], 4, 9, 2, 3060515237943667, 2989697469337011, 20785859400, 2101566600000, 738003737700, 42, 1130, 11895727775257129, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .d4], 5, 7, 2, 3549113898924740, 3465444549748332, 24206646200, 1634552400000, 963182117800, 48, 1119, 12240231301137200, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .d4], 6, 6, 2, 4129558825886191, 4031897550384147, 28045239600, 1401045600000, 1192525313200, 53, 1113, 13131562560139119, 5, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1], 2, 18, 1, 238173539693374, 187424137206058, 236513960, 49695016492, 13046743116, 217, 3084, 27652032298793638, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .w4, .d4], 7, 2, 4, 1934942200627446, 1826782480086174, 30630413200, 467017200000, 1409375273400, 59, 563, 3196200419680578, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .w4], 7, 2, 3, 1412051897021433, 1303911450840161, 11356053200, 171239640000, 522045633400, 78, 563, 3198585126932401, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .d4], 7, 2, 3, 3089236976772861, 2981077256231589, 30630413200, 467017200000, 1409375273400, 59, 1090, 5523437352020937, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .w4, .d4], 7, 2, 3, 2248994982652889, 2140835262111617, 30630413200, 467017200000, 1409375273400, 59, 563, 3510253201706021, 6, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .w4], 7, 2, 2, 1724891926427217, 1616751480245945, 11356053200, 171239640000, 522045633400, 82, 563, 3513163587390361, 6, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .d4], 7, 2, 2, 4017574387667217, 3909414667125945, 30630413200, 467017200000, 1409375273400, 59, 1090, 6451774762915293, 6, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .w5, .d5], 7, 2, 4, 1410887596422802, 1302732543014930, 25963279800, 395407896000, 1194587015500, 53, 346, 2266448682640446, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .w5], 7, 2, 3, 1101293055383387, 993156160451515, 7804803800, 116754300000, 358629091500, 71, 346, 2269667899747823, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .p4, .d5], 7, 2, 3, 2681377946307102, 2573222892899230, 25963279800, 395407896000, 1194587015500, 53, 855, 4779145871551494, 9, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .w5, .d5], 7, 2, 3, 1609825025309599, 1501669971901727, 25963279800, 395407896000, 1194587015500, 53, 346, 2465386111527243, 6, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .w5], 7, 2, 2, 1300230484270184, 1192093589338312, 7804803800, 116754300000, 358629091500, 71, 346, 2468605328634620, 6, 10, 1, 2⟩,
  ⟨[.h0 1, .hR 1, .d5], 7, 2, 2, 3460178697754184, 3352023644346312, 25963279800, 395407896000, 1194587015500, 53, 855, 5557946622998576, 6, 10, 1, 2⟩,
  ⟨[.h0 0, .p4, .w4, .d4], 2, 18, 3, 1038917883890320, 996575924151203, 13345615800, 4203130800000, 308467432600, 30, 690, 5934513034338280, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .w4, .d4], 3, 10, 3, 1137668302060782, 1090635982691765, 14020431000, 2335074000000, 508660553000, 36, 626, 5073036188343502, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .w4, .d4], 4, 9, 3, 1500834989591526, 1442317148678514, 17165007900, 2101566600000, 738003737700, 42, 618, 6526309710919836, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .w4, .d4], 5, 7, 3, 1767909972323355, 1698899871893521, 19956761700, 1634552400000, 963182117800, 48, 602, 6571898402325859, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .w4, .d4], 6, 6, 3, 2074805609575702, 1994331294666213, 23101338600, 1401045600000, 1192525313200, 53, 595, 6987135389683830, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .w4], 2, 18, 2, 828023822229453, 785689391050336, 5817055800, 1541147960000, 160576752600, 40, 690, 6380842339752653, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .w4], 3, 10, 2, 880767432343568, 833743479434551, 5653971000, 856193800000, 212882233000, 48, 626, 5226010261395488, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .w4], 4, 9, 2, 1151954993433161, 1093447561860149, 6755667900, 770574420000, 294337397700, 55, 618, 6656987406606644, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .w4], 5, 7, 2, 1345685030510092, 1276687210160258, 7676681700, 599335880000, 371628137800, 63, 602, 6657812709080336, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .w4], 6, 6, 2, 1572015793947528, 1491555801998039, 8778378600, 513716720000, 453083313200, 70, 595, 7055302669193848, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .d4], 2, 18, 2, 1230158191718977, 1187816231979860, 13345615800, 4203130800000, 308467432600, 30, 1182, 8656698813514969, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .d4], 3, 10, 2, 1521290260471187, 1474257941102170, 14020431000, 2335074000000, 508660553000, 36, 1136, 8287055080915107, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .d4], 4, 9, 2, 2076481186929351, 2017963346016339, 17165007900, 2101566600000, 738003737700, 42, 1130, 10911693724242813, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .d4], 5, 7, 2, 2536009390661521, 2466999290231687, 19956761700, 1634552400000, 963182117800, 48, 1119, 11227126792873981, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .d4], 6, 6, 2, 3035287161972290, 2954812847062801, 23101338600, 1401045600000, 1192525313200, 53, 1113, 12037290896225218, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4], 2, 18, 1, 364112712379215, 321783255385804, 842870094, 272019620158, 18923320158, 40, 1983, 13091265928725909, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .p4], 3, 10, 1, 385905027200292, 338885832458858, 895803417, 151122097490, 32341786244, 48, 1923, 12693882947550120, 9, 10, 0, 1⟩
]
private theorem eBatch_24_ok : eBatch_24.all EarlyEntry.ok = true := by decide +kernel

private def eBatch_25 : List EarlyEntry := [
  ⟨[.h0 0, .p4], 4, 9, 1, 501844400766999, 443342624389143, 1100472744, 136009887741, 47242282617, 55, 1916, 16749371648089863, 9, 10, 0, 1⟩,
  ⟨[.h0 0, .w4, .d4], 2, 18, 2, 2900933942786694, 2858591983047577, 13345615800, 4203130800000, 308467432600, 30, 690, 7796529093234654, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .w4, .d4], 3, 10, 2, 2731701582698311, 2684669263329294, 14020431000, 2335074000000, 508660553000, 36, 626, 6667069468981031, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .w4, .d4], 4, 9, 2, 3464872274625829, 3406354433712817, 17165007900, 2101566600000, 738003737700, 42, 618, 8490346995954139, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .w4, .d4], 5, 7, 2, 3907050717093038, 3838040616663204, 19956761700, 1634552400000, 963182117800, 48, 602, 8711039147095542, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .w4, .d4], 6, 6, 2, 4477762139191632, 4397287824282143, 23101338600, 1401045600000, 1192525313200, 53, 595, 9390091919299760, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .w4], 2, 18, 1, 2685567295246595, 2643232864067478, 5817055800, 1541147960000, 160576752600, 42, 690, 8333449675304843, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .w4], 3, 10, 1, 2471600150531843, 2424576197622826, 5653971000, 856193800000, 212882233000, 50, 626, 6845422650791963, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .w4], 4, 9, 1, 3112467560430107, 3053960128857095, 6755667900, 770574420000, 294337397700, 58, 618, 8651993101795553, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .w4], 5, 7, 1, 3481583272878710, 3412585452528876, 7676681700, 599335880000, 371628137800, 66, 602, 8814177623378502, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .w4], 6, 6, 1, 3971763559331134, 3891303567381645, 8778378600, 513716720000, 453083313200, 74, 595, 9474805887400558, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .d4], 2, 18, 1, 5275261511266595, 5232919551527478, 13345615800, 4203130800000, 308467432600, 30, 1182, 12701802133062587, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .d4], 3, 10, 1, 5445356594291843, 5398324274922826, 14020431000, 2335074000000, 508660553000, 36, 1136, 12211121414735763, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .d4], 4, 9, 1, 7084174219830107, 7025656378917095, 17165007900, 2101566600000, 738003737700, 42, 1130, 15919386757143569, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .d4], 5, 7, 1, 8210328013158710, 8141317912728876, 19956761700, 1634552400000, 963182117800, 48, 1119, 16901445415371170, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .d4], 6, 6, 1, 9553528688471134, 9473054373561645, 23101338600, 1401045600000, 1192525313200, 53, 1113, 18555532422724062, 0, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .w4, .d4], 7, 1, 3, 1978065357602642, 1890108399147926, 24834623100, 151463407489, 1405211058100, 59, 555, 2206910874371282, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .w4], 7, 1, 2, 1473812448587375, 1385871167412659, 9157343100, 85620260000, 517881418100, 78, 555, 2200261681060157, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .d4], 7, 1, 2, 3132789608861661, 3044832650406945, 24834623100, 151463407489, 1405211058100, 59, 1084, 3579759951523293, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .w4, .d4], 7, 1, 2, 3846377758310870, 3758420799856154, 24834623100, 151463407489, 1405211058100, 59, 555, 4075223275079510, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .w4], 7, 1, 1, 3341518469090572, 3253577187915856, 9157343100, 85620260000, 517881418100, 82, 555, 4068231074153310, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .d4], 7, 1, 1, 8754690329370572, 8666733370915856, 24834623100, 151463407489, 1405211058100, 59, 1084, 9201660672032204, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .w5, .d5], 7, 1, 3, 1461131114212007, 1373177951600741, 21038779650, 151463407489, 1190403341250, 53, 339, 1673732245872029, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .w5], 7, 1, 2, 1167310695759573, 1079372302796307, 6269131650, 58377450000, 354445417250, 71, 339, 1669910666637314, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .p4, .d5], 7, 1, 2, 2730241809912716, 2642288647301450, 21038779650, 151463407489, 1190403341250, 53, 850, 3263312494016016, 10, 10, 0, 1⟩,
  ⟨[.h0 0, .w5, .d5], 7, 1, 2, 2635324250033356, 2547371087422090, 21038779650, 151463407489, 1190403341250, 53, 339, 2847925381693378, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .w5], 7, 1, 1, 2341503831580922, 2253565438617656, 6269131650, 58377450000, 354445417250, 71, 339, 2844103802458663, 8, 10, 0, 1⟩,
  ⟨[.h0 0, .d5], 7, 1, 1, 7441281531528922, 7353328368917656, 21038779650, 151463407489, 1190403341250, 53, 850, 7974352215632222, 8, 10, 0, 1⟩
]
private theorem eBatch_25_ok : eBatch_25.all EarlyEntry.ok = true := by decide +kernel

private def eBatches : List (List EarlyEntry) := [eBatch_0, eBatch_1, eBatch_2, eBatch_3, eBatch_4, eBatch_5, eBatch_6, eBatch_7, eBatch_8, eBatch_9, eBatch_10, eBatch_11, eBatch_12, eBatch_13, eBatch_14, eBatch_15, eBatch_16, eBatch_17, eBatch_18, eBatch_19, eBatch_20, eBatch_21, eBatch_22, eBatch_23, eBatch_24, eBatch_25]

def earlyEntries : Array EarlyEntry := eBatches.flatten.toArray

private theorem eBatches_all_ok : ∀ b ∈ eBatches, b.all EarlyEntry.ok = true :=
  List.forall_mem_cons.mpr ⟨eBatch_0_ok, List.forall_mem_cons.mpr ⟨eBatch_1_ok, List.forall_mem_cons.mpr ⟨eBatch_2_ok, List.forall_mem_cons.mpr ⟨eBatch_3_ok, List.forall_mem_cons.mpr ⟨eBatch_4_ok, List.forall_mem_cons.mpr ⟨eBatch_5_ok, List.forall_mem_cons.mpr ⟨eBatch_6_ok, List.forall_mem_cons.mpr ⟨eBatch_7_ok, List.forall_mem_cons.mpr ⟨eBatch_8_ok, List.forall_mem_cons.mpr ⟨eBatch_9_ok, List.forall_mem_cons.mpr ⟨eBatch_10_ok, List.forall_mem_cons.mpr ⟨eBatch_11_ok, List.forall_mem_cons.mpr ⟨eBatch_12_ok, List.forall_mem_cons.mpr ⟨eBatch_13_ok, List.forall_mem_cons.mpr ⟨eBatch_14_ok, List.forall_mem_cons.mpr ⟨eBatch_15_ok, List.forall_mem_cons.mpr ⟨eBatch_16_ok, List.forall_mem_cons.mpr ⟨eBatch_17_ok, List.forall_mem_cons.mpr ⟨eBatch_18_ok, List.forall_mem_cons.mpr ⟨eBatch_19_ok, List.forall_mem_cons.mpr ⟨eBatch_20_ok, List.forall_mem_cons.mpr ⟨eBatch_21_ok, List.forall_mem_cons.mpr ⟨eBatch_22_ok, List.forall_mem_cons.mpr ⟨eBatch_23_ok, List.forall_mem_cons.mpr ⟨eBatch_24_ok, List.forall_mem_cons.mpr ⟨eBatch_25_ok, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem earlyEntry_ok (i : ℕ) (hi : i < earlyEntries.size) : earlyEntries[i].ok = true := by
  have hmem : earlyEntries[i] ∈ eBatches.flatten :=
    List.mem_toArray.mp (Array.getElem_mem hi)
  obtain ⟨b, hb, hmb⟩ := List.mem_flatten.mp hmem
  exact List.all_eq_true.mp (eBatches_all_ok b hb) _ hmb

theorem early_card_of_entry {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (i : ℕ) (hi : i < earlyEntries.size)
    (lo : 2295 ≤ M.overhead.toNat) (hiM : M.overhead.toNat ≤ 2325)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1) (hjd2 : 2 ≤ jetDegree G)
    (hjd : jetDegree G ≤ earlyEntries[i].a) (hsd : seedDegree G ≤ earlyEntries[i].s)
    (hrows : ∀ sid ∈ earlyEntries[i].ids,
      ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
        (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179720 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q) :
    (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ earlyEntries[i].totalCap := by
  apply early_card_of_spec F Crt earlyEntries[i].toSpec (earlyEntry_ok i hi) lo hiM noPole residues
    prime slope hjd2 hjd hsd
  intro st hst
  obtain ⟨sid, hsid, rfl⟩ := List.mem_map.mp hst
  exact hrows sid hsid

end Koala6971.Band2295.RescuePlansA

