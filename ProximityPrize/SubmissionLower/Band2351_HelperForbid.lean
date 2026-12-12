import ProximityPrize.SubmissionLower.Band2351_BankRealAxis
import ProximityPrize.SubmissionLower.Band2351_Helper5
import ProximityPrize.SubmissionLower.Band2351_ZPack0556
import ProximityPrize.SubmissionLower.Band2351_ZPoleFast
import ProximityPrize.SubmissionLower.Band2351_ZOpt6972FastCover

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Koala6976.Band2351.HelperForbid
open B2351
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969
open PhysicalWindow
open Koala6976.Band2351.Helper5
  (bankAt helperBank helperReserve helperU helperCutoff bankAt_ok helper_bank_ok)
open Koala6976.Band2351.RectSource (avoiding_of_cover)
open Research6966
open scoped Classical

theorem avoiding_of_tri_cover (req : Request) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - 2428) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : _root_.Lower6960.HelperSource.WidthGuard req.bank 179662 2371 req.reserve)
    (hcov : Cover (Triangular req) 2428 2371 ends)
    {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hdeg : req.jet ≤ jetDegree G)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hseed : req.seed ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G ∣ Q := by
  obtain ⟨a, b, ha, hb, hble, htri⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := _root_.Lower6960.HelperSource.width_at_height req.bank 179662 2371 h req.reserve
    lo (hi.trans (by decide)) hres hw
  have hnz : 0 < req.top h := (Nat.zero_le _).trans_lt hwide
  have hpos := triangle_positive req hp ha hb (hJ.trans_le (by omega)) (by omega) htri
  by_contra all
  push Not at all
  exact HelperAvoidance.triangle_contradiction hp hl Crt word req.bank M irr.ne_zero
    hdeg (hsl ▸ sl) hwt hseed hr.moment.2 hnz hwide.le hr.nodes hr.moment.1 hpos fun W hW P hP => by
      apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr sl us hU _ P hP
      rw [RectangularHelperShift.all_axes]; exact all

theorem avoiding_of_rect_cover (req : Request) (short : ℕ) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - 2428) (hU : req.shape.U < K1.p)
    (hsh : short ≤ req.shape.U)
    (hwide : req.shape.B * (131071 - 2371) ≤ req.top 2428)
    (hnz : 0 < req.top 2428)
    (hcov : Cover (Rectangle req short) 2428 2371 ends)
    {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hdeg : req.jet ≤ jetDegree G)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hseed : 2 * req.seed - 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G ∣ Q :=
  avoiding_of_cover hcov lo hi (by omega) (by omega) hJ hwide hnz hsh (by omega) hr hU
    Crt word M irr sl us hdeg (by omega) hwt hseed

theorem shrink_bank_core (big small : P1_7.Bank) (r deg wt sd : ℕ) (ends : List ℕ)
    (hsmallOk : P3_7_1.BankOK small)
    (hm : small.shape.m = big.shape.m) (hB : small.shape.B = big.shape.B)
    (hJeq : small.shape.J = big.shape.J) (hu : small.shape.U ≤ big.shape.U)
    (hJ : small.shape.J < 131071 - 2428) (hU : small.shape.U < K1.p)
    (hres : 2 * r ≤ small.shape.B)
    (hw : _root_.Lower6960.HelperSource.WidthGuard small 179662 2371 r)
    (hcov : Cover (Triangular ⟨small, r, deg + 1, 2, wt + 128642, sd + 1⟩) 2428 2371 ends)
    {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (evaluated Crt word big.shape (_root_.Lower6960.HelperSource.cutoffCount big.shape 179662 h r - 1)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word small.shape (_root_.Lower6960.HelperSource.cutoffCount big.shape 179662 h r - 1)) G ∧
    (∃ H ∈ evaluated Crt word small.shape (_root_.Lower6960.HelperSource.cutoffCount big.shape 179662 h r - 1), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word small.shape (_root_.Lower6960.HelperSource.cutoffCount big.shape 179662 h r - 1)) Q₁ →
      PrefixRows.Common (evaluated Crt word small.shape (_root_.Lower6960.HelperSource.cutoffCount big.shape 179662 h r - 1)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  obtain ⟨a, b, ha, hb, hble, htri⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := _root_.Lower6960.HelperSource.width_at_height small 179662 2371 h r lo (hi.trans (by decide)) hres hw
  have hcut : (⟨small, r, deg + 1, 2, wt + 128642, sd + 1⟩ : Request).top h - 1 =
      _root_.Lower6960.HelperSource.cutoffCount big.shape 179662 h r - 1 := by
    change _root_.Lower6960.HelperSource.cutoffCount small.shape 179662 h r - 1 = _
    simp only [_root_.Lower6960.HelperSource.cutoffCount, hm]
  have hsub : evaluated Crt word small.shape (_root_.Lower6960.HelperSource.cutoffCount big.shape 179662 h r - 1) ≤
      evaluated Crt word big.shape (_root_.Lower6960.HelperSource.cutoffCount big.shape 179662 h r - 1) :=
    fun Q hQ => K1_14_1.evaluated_mono Crt word hm hB hJeq hu le_rfl hQ
  have hcom : PrefixRows.Common (evaluated Crt word small.shape (_root_.Lower6960.HelperSource.cutoffCount big.shape 179662 h r - 1)) G :=
    ⟨common.1, common.2.1, common.2.2.1, fun Q hQ => common.2.2.2 Q (hsub hQ)⟩
  have hnz := Lower6960.Prefix6969KnownHelper.restricted_nonzero
    ⟨small, r, deg + 1, 2, wt + 128642, sd + 1⟩
    hp hl ha hb (hJ.trans_le (by omega)) (by dsimp; omega) htri hsmallOk hwide Crt word
  have huniq := Lower6960.Prefix6969KnownHelper.known_unique small r
    deg wt sd 128642 hp hl ha hb (hJ.trans_le (by omega)) hsmallOk hU hwide htri
    Crt word phys (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hcom)
    jd wd ud (by omega)
  refine ⟨hcom, ?_, ?_⟩
  · simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hnz
  · intro Q₁ Q₂ hQ₁ hQ₂ hcop
    exact huniq Q₁ Q₂ (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hQ₁)
      (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hQ₂) hcop

theorem shrink_core (k : Fin 5) (u deg wt sd : ℕ) (ends : List ℕ)
    (hu : u ≤ helperU k) (hJ : (bankAt k u).shape.J < 131071 - 2428)
    (hU : (bankAt k u).shape.U < K1.p)
    (hres : 2 * helperReserve k ≤ (bankAt k u).shape.B)
    (hw : _root_.Lower6960.HelperSource.WidthGuard (bankAt k u) 179662 2371 (helperReserve k))
    (hcov : Cover (Triangular ⟨bankAt k u, helperReserve k, deg + 1, 2, wt + 128642, sd + 1⟩) 2428 2371 ends)
    {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt k u).shape (helperCutoff k h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt k u).shape (helperCutoff k h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt k u).shape (helperCutoff k h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt k u).shape (helperCutoff k h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_bank_core (helperBank k) (bankAt k u) (helperReserve k) deg wt sd ends
    (bankAt_ok k u) (by fin_cases k <;> rfl) (by fin_cases k <;> rfl) (by fin_cases k <;> rfl)
    (by fin_cases k <;> exact hu) hJ hU hres hw hcov lo hi Crt word phys common jd wd ud

private def req_fh0_a1 : Request := ⟨helperBank 0, helperReserve 0, 1, 1, 128642, 29⟩
theorem forbid_h0_a1 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128642 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 57 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh0_a1 900 [2389, 2428] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh0_a1]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh0_a2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 257285, 28⟩
theorem forbid_h0_a2 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257285 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 55 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh0_a2 900 [2385, 2428] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh0_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh0_a3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 385928, 27⟩
theorem forbid_h0_a3 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 53 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh0_a3 900 [2383, 2428] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh0_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh0_a4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 514571, 25⟩
theorem forbid_h0_a4 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 49 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh0_a4 1000 [2373, 2385, 2428] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh0_a4]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh0_a5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 643214, 40⟩
theorem forbid_h0_a5 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 40 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh0_a5 [2381, 2424, 2428] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh0_a6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 771857, 25⟩
theorem forbid_h0_a6 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 771857 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh0_a6 [2381, 2424, 2428] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh0_a7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 900500, 5⟩
theorem forbid_h0_a7 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 900500 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 5 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh0_a7 [2372, 2380, 2412, 2428] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh1_a1 : Request := ⟨helperBank 1, helperReserve 1, 1, 1, 128642, 29⟩
theorem forbid_h1_a1 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128642 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 57 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh1_a1 1100 [2377, 2403, 2428] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh1_a1]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh1_a2 : Request := ⟨helperBank 1, helperReserve 1, 2, 1, 257285, 28⟩
theorem forbid_h1_a2 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257285 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 55 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh1_a2 1100 [2375, 2394, 2428] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh1_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh1_a3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 385928, 27⟩
theorem forbid_h1_a3 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 53 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh1_a3 1100 [2376, 2399, 2428] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh1_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh1_a4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 514571, 26⟩
theorem forbid_h1_a4 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh1_a4 1100 [2380, 2417, 2428] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh1_a4]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh1_a5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 643214, 42⟩
theorem forbid_h1_a5 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 42 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh1_a5 [2377, 2403, 2428] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh1_a6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 771857, 26⟩
theorem forbid_h1_a6 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 771857 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh1_a6 [2378, 2408, 2428] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh1_a7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 900500, 5⟩
theorem forbid_h1_a7 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 900500 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 5 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh1_a7 [2375, 2394, 2428] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh2_a1 : Request := ⟨helperBank 2, helperReserve 2, 1, 1, 128642, 29⟩
theorem forbid_h2_a1 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128642 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 57 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh2_a1 1400 [2382, 2424, 2428] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh2_a1]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh2_a2 : Request := ⟨helperBank 2, helperReserve 2, 2, 1, 257285, 28⟩
theorem forbid_h2_a2 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257285 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 55 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh2_a2 1400 [2379, 2410, 2428] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh2_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh2_a3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 385928, 27⟩
theorem forbid_h2_a3 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 53 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh2_a3 1400 [2377, 2402, 2428] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh2_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh2_a4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 514571, 25⟩
theorem forbid_h2_a4 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 49 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh2_a4 1600 [2371, 2375, 2388, 2428] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh2_a4]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh2_a5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 643214, 40⟩
theorem forbid_h2_a5 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 40 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh2_a5 [2372, 2379, 2403, 2428] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh2_a6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 771857, 25⟩
theorem forbid_h2_a6 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 771857 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh2_a6 [2378, 2406, 2428] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh2_a7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 900500, 5⟩
theorem forbid_h2_a7 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 900500 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 5 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh2_a7 [2376, 2397, 2428] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh3_a1 : Request := ⟨helperBank 3, helperReserve 3, 1, 1, 128642, 29⟩
theorem forbid_h3_a1 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128642 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 57 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh3_a1 2700 [2381, 2416, 2428] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh3_a1]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh3_a2 : Request := ⟨helperBank 3, helperReserve 3, 2, 1, 257285, 28⟩
theorem forbid_h3_a2 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257285 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 55 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh3_a2 2700 [2380, 2412, 2428] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh3_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh3_a3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 385928, 27⟩
theorem forbid_h3_a3 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 53 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh3_a3 2700 [2380, 2412, 2428] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh3_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh3_a4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 514571, 26⟩
theorem forbid_h3_a4 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh3_a4 2700 [2382, 2420, 2428] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh3_a4]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh3_a5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 643214, 41⟩
theorem forbid_h3_a5 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 41 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh3_a5 [2374, 2387, 2428] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh3_a6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 771857, 25⟩
theorem forbid_h3_a6 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 771857 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh3_a6 [2373, 2383, 2415, 2428] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh3_a7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 900500, 5⟩
theorem forbid_h3_a7 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 900500 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 5 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh3_a7 [2376, 2395, 2428] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh4_a1 : Request := ⟨helperBank 4, helperReserve 4, 1, 1, 128642, 29⟩
theorem forbid_h4_a1 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128642 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 57 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh4_a1 6300 [2372, 2378, 2396, 2428] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh4_a1]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh4_a2 : Request := ⟨helperBank 4, helperReserve 4, 2, 1, 257285, 28⟩
theorem forbid_h4_a2 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257285 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 55 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh4_a2 7300 [2375, 2390, 2428] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh4_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh4_a3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 385928, 27⟩
theorem forbid_h4_a3 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 53 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh4_a3 7300 [2380, 2410, 2428] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh4_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh4_a4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 514571, 26⟩
theorem forbid_h4_a4 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh4_a4 6300 [2371, 2374, 2383, 2410, 2428] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh4_a4]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh4_a5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 643214, 41⟩
theorem forbid_h4_a5 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 41 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh4_a5 [2376, 2394, 2428] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh4_a6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 771857, 26⟩
theorem forbid_h4_a6 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 771857 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh4_a6 [2377, 2398, 2428] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh4_a7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 900500, 6⟩
theorem forbid_h4_a7 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 900500 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh4_a7 [2372, 2378, 2396, 2428] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)


def forbidCutoff (k : Fin 5) (a : ℕ) : ℕ :=
  match k, a with
  | ⟨0, _⟩, 2 => 55 | ⟨0, _⟩, 3 => 53 | ⟨0, _⟩, 4 => 49 | ⟨0, _⟩, 5 => 40 | ⟨0, _⟩, 6 => 25 | ⟨0, _⟩, 7 => 5
  | ⟨1, _⟩, 2 => 55 | ⟨1, _⟩, 3 => 53 | ⟨1, _⟩, 4 => 51 | ⟨1, _⟩, 5 => 42 | ⟨1, _⟩, 6 => 26 | ⟨1, _⟩, 7 => 5
  | ⟨2, _⟩, 2 => 55 | ⟨2, _⟩, 3 => 53 | ⟨2, _⟩, 4 => 49 | ⟨2, _⟩, 5 => 40 | ⟨2, _⟩, 6 => 25 | ⟨2, _⟩, 7 => 5
  | ⟨3, _⟩, 2 => 55 | ⟨3, _⟩, 3 => 53 | ⟨3, _⟩, 4 => 51 | ⟨3, _⟩, 5 => 41 | ⟨3, _⟩, 6 => 25 | ⟨3, _⟩, 7 => 5
  | ⟨4, _⟩, 2 => 55 | ⟨4, _⟩, 3 => 53 | ⟨4, _⟩, 4 => 51 | ⟨4, _⟩, 5 => 41 | ⟨4, _⟩, 6 => 26 | ⟨4, _⟩, 7 => 6
  | _, _ => 57

abbrev affineCap (k : Fin 5) : ℕ :=
  match k.val with
  | 0 => 56
  | 1 => 56
  | 2 => 56
  | 3 => 56
  | _ => 56

theorem forbid_a1_k {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128642 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G ≤ affineCap k := by
  by_contra hlt
  fin_cases k
  · exact forbid_h0_a1 lo hi Crt word M com hd hw (by simp only [affineCap] at hlt; omega)
  · exact forbid_h1_a1 lo hi Crt word M com hd hw (by simp only [affineCap] at hlt; omega)
  · exact forbid_h2_a1 lo hi Crt word M com hd hw (by simp only [affineCap] at hlt; omega)
  · exact forbid_h3_a1 lo hi Crt word M com hd hw (by simp only [affineCap] at hlt; omega)
  · exact forbid_h4_a1 lo hi Crt word M com hd hw (by simp only [affineCap] at hlt; omega)

theorem forbid_a1 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128642 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G ≤ 56 :=
  (forbid_a1_k lo hi Crt word M k com hd hw).trans (by fin_cases k <;> decide)

theorem forbid_helper {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (h2 : 2 ≤ jetDegree G) (h7 : jetDegree G ≤ 7)
    (hw : jetDegree G * 128643 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < forbidCutoff k (jetDegree G) := by
  by_contra hlt
  have hs : forbidCutoff k (jetDegree G) ≤ seedDegree G := by omega
  generalize ha : jetDegree G = a at h2 h7 hw hs
  fin_cases k <;> interval_cases a
  · exact forbid_h0_a2 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h0_a3 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h0_a4 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h0_a5 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h0_a6 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h0_a7 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h1_a2 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h1_a3 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h1_a4 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h1_a5 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h1_a6 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h1_a7 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h2_a2 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h2_a3 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h2_a4 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h2_a5 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h2_a6 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h2_a7 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h3_a2 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h3_a3 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h3_a4 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h3_a5 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h3_a6 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h3_a7 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h4_a2 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h4_a3 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h4_a4 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h4_a5 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h4_a6 lo hi Crt word M com (by omega) hw hs
  · exact forbid_h4_a7 lo hi Crt word M com (by omega) hw hs

def naU : Fin 5 → ℕ := ![5926, 7191, 9480, 17744, 41135]

private theorem tri_na (k : Fin 5) :
    Cover (Triangular ⟨bankAt k (naU k), helperReserve k, 3, 2, 257285 + 128642, 2⟩) 2428 2371 [2382, 2402, 2428] := by
  fin_cases k <;> exact _root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)

theorem shr_na (k : Fin 5) {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (h2 : 2 ≤ jetDegree G)
    (hw : 257285 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hs : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core k (naU k) 2 257285 1 [2382, 2402, 2428]
    (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
    (by fin_cases k <;> decide)
    (by fin_cases k <;> (unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel))
    (tri_na k) lo hi Crt word phys com h2 hw hs

end
end Koala6976.Band2351.HelperForbid
