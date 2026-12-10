import ProximityPrize.SubmissionLower.Band74M_BankRealAxis
import ProximityPrize.SubmissionLower.Band74M_Helper5
import ProximityPrize.SubmissionLower.Band74M_PairBanks
import ProximityPrize.SubmissionLower.Z6969Pack0556_74
import ProximityPrize.SubmissionLower.Z6969PoleFast_74

namespace Band74M

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Koala6974.Band74M.HelperForbid
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969
open PhysicalWindow
open Koala6974.Band74M.Helper5
  (bankAt helperBank helperReserve helperU helperCutoff bankAt_ok helper_bank_ok
   auxBank1At aux1U aux1Reserve auxBank1
   aux1Cutoff auxBank1At_ok)
open Koala6974.Band74M.RectSource (avoiding_of_cover)
open Research6966
open scoped Classical

private theorem bank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega,
    ZPoleFast.certified_of_fast b j P jb pole, small⟩

theorem avoiding_of_tri_cover (req : Request) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - 2290) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179691 2277 req.reserve)
    (hcov : Cover (Triangular req) 2290 2277 ends)
    {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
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
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179691 2277 h req.reserve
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
    (hJ : req.shape.J < 131071 - 2290) (hU : req.shape.U < K1.p)
    (hsh : short ≤ req.shape.U)
    (hwide : req.shape.B * (131071 - 2277) ≤ req.top 2290)
    (hnz : 0 < req.top 2290)
    (hcov : Cover (Rectangle req short) 2290 2277 ends)
    {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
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
    (hJ : small.shape.J < 131071 - 2290) (hU : small.shape.U < K1.p)
    (hres : 2 * r ≤ small.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard small 179691 2277 r)
    (hcov : Cover (Triangular ⟨small, r, deg + 1, 2, wt + 128780, sd + 1⟩) 2290 2277 ends)
    {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (evaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179691 h r - 1)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179691 h r - 1)) G ∧
    (∃ H ∈ evaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179691 h r - 1), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179691 h r - 1)) Q₁ →
      PrefixRows.Common (evaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179691 h r - 1)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  obtain ⟨a, b, ha, hb, hble, htri⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := Lower6960.HelperSource.width_at_height small 179691 2277 h r lo (hi.trans (by decide)) hres hw
  have hcut : (⟨small, r, deg + 1, 2, wt + 128780, sd + 1⟩ : Request).top h - 1 =
      Lower6960.HelperSource.cutoffCount big.shape 179691 h r - 1 := by
    change Lower6960.HelperSource.cutoffCount small.shape 179691 h r - 1 = _
    simp only [Lower6960.HelperSource.cutoffCount, hm]
  have hsub : evaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179691 h r - 1) ≤
      evaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179691 h r - 1) :=
    fun Q hQ => K1_14_1.evaluated_mono Crt word hm hB hJeq hu le_rfl hQ
  have hcom : PrefixRows.Common (evaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179691 h r - 1)) G :=
    ⟨common.1, common.2.1, common.2.2.1, fun Q hQ => common.2.2.2 Q (hsub hQ)⟩
  have hnz := Lower6960.Prefix6969KnownHelper.restricted_nonzero
    ⟨small, r, deg + 1, 2, wt + 128780, sd + 1⟩
    hp hl ha hb (hJ.trans_le (by omega)) (by dsimp; omega) htri hsmallOk hwide Crt word
  have huniq := Lower6960.Prefix6969KnownHelper.known_unique small r
    deg wt sd 128780 hp hl ha hb (hJ.trans_le (by omega)) hsmallOk hU hwide htri
    Crt word phys (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hcom)
    jd wd ud (by omega)
  refine ⟨hcom, ?_, ?_⟩
  · simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hnz
  · intro Q₁ Q₂ hQ₁ hQ₂ hcop
    exact huniq Q₁ Q₂ (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hQ₁)
      (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hQ₂) hcop

theorem shrink_core (k : Fin 5) (u deg wt sd : ℕ) (ends : List ℕ)
    (hu : u ≤ helperU k) (hJ : (bankAt k u).shape.J < 131071 - 2290)
    (hU : (bankAt k u).shape.U < K1.p)
    (hres : 2 * helperReserve k ≤ (bankAt k u).shape.B)
    (hw : Lower6960.HelperSource.WidthGuard (bankAt k u) 179691 2277 (helperReserve k))
    (hcov : Cover (Triangular ⟨bankAt k u, helperReserve k, deg + 1, 2, wt + 128780, sd + 1⟩) 2290 2277 ends)
    {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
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
      IsRelPrime Q₁ Q₂ → False) := by
  have hm : (bankAt k u).shape.m = (helperBank k).shape.m := by fin_cases k <;> rfl
  have hB : (bankAt k u).shape.B = (helperBank k).shape.B := by fin_cases k <;> rfl
  have hJeq : (bankAt k u).shape.J = (helperBank k).shape.J := by fin_cases k <;> rfl
  have hUeq : (bankAt k u).shape.U ≤ (helperBank k).shape.U := by fin_cases k <;> exact hu
  have hcut : Lower6960.HelperSource.cutoffCount (helperBank k).shape 179691 h (helperReserve k) - 1 =
      helperCutoff k h := by fin_cases k <;> rfl
  simpa only [hcut] using shrink_bank_core (helperBank k) (bankAt k u) (helperReserve k) deg wt sd ends
    (bankAt_ok k u) hm hB hJeq hUeq hJ hU hres hw hcov lo hi Crt word phys
    (by simpa only [hcut] using common) jd wd ud

/-! ### 1. Exact Seed-Degree Forbid Theorems (`k = 0..4, a = 1..7`) -/

private def req_forbid_h0_a1 : Request := ⟨helperBank 0, helperReserve 0, 1, 1, 128780, 29⟩
theorem forbid_h0_a1 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128780 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 57 := by
  by_contra hge
  have hs : 2 * req_forbid_h0_a1.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h0_a1]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h0_a1 1000 [2285, 2290] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h0_a2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 257561, 28⟩
theorem forbid_h0_a2 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257561 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 55 := by
  by_contra hge
  have hs : 2 * req_forbid_h0_a2.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h0_a2]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h0_a2 1000 [2281, 2290] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h0_a3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 386342, 27⟩
theorem forbid_h0_a3 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 53 := by
  by_contra hge
  have hs : 2 * req_forbid_h0_a3.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h0_a3]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h0_a3 1000 [2279, 2290] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h0_a4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 515123, 26⟩
theorem forbid_h0_a4 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 51 := by
  by_contra hge
  have hs : 2 * req_forbid_h0_a4.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h0_a4]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h0_a4 1000 [2279, 2290] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h0_a5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 643904, 41⟩
theorem forbid_h0_a5 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 41 := by
  by_contra hge
  have hs : 41 ≤ seedDegree G := by omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h0_a5 [2277, 2281, 2290] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h0_a6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 772685, 24⟩
theorem forbid_h0_a6 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 24 := by
  by_contra hge
  have hs : 24 ≤ seedDegree G := by omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h0_a6 [2279, 2290] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h0_a7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 901466, 2⟩
theorem forbid_h0_a7 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 901466 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 2 := by
  by_contra hge
  have hs : 2 ≤ seedDegree G := by omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h0_a7 [2277, 2281, 2290] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h1_a1 : Request := ⟨helperBank 1, helperReserve 1, 1, 1, 128780, 29⟩
theorem forbid_h1_a1 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128780 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 57 := by
  by_contra hge
  have hs : 2 * req_forbid_h1_a1.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h1_a1]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h1_a1 1367 [2283, 2290] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h1_a2 : Request := ⟨helperBank 1, helperReserve 1, 2, 1, 257561, 28⟩
theorem forbid_h1_a2 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257561 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 55 := by
  by_contra hge
  have hs : 2 * req_forbid_h1_a2.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h1_a2]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h1_a2 1500 [2277, 2281, 2290] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h1_a3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 386342, 27⟩
theorem forbid_h1_a3 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 53 := by
  by_contra hge
  have hs : 2 * req_forbid_h1_a3.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h1_a3]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h1_a3 1500 [2286, 2290] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h1_a4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 515123, 26⟩
theorem forbid_h1_a4 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 51 := by
  by_contra hge
  have hs : 2 * req_forbid_h1_a4.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h1_a4]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h1_a4 1500 [2290] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h1_a5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 643904, 43⟩
theorem forbid_h1_a5 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 43 := by
  by_contra hge
  have hs : 43 ≤ seedDegree G := by omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h1_a5 [2287, 2290] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h1_a6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 772685, 25⟩
theorem forbid_h1_a6 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 25 := by
  by_contra hge
  have hs : 25 ≤ seedDegree G := by omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h1_a6 [2280, 2290] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h1_a7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 901466, 3⟩
theorem forbid_h1_a7 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 901466 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 3 := by
  by_contra hge
  have hs : 3 ≤ seedDegree G := by omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h1_a7 [2281, 2290] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h2_a1 : Request := ⟨helperBank 2, helperReserve 2, 1, 1, 128780, 29⟩
theorem forbid_h2_a1 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128780 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 57 := by
  by_contra hge
  have hs : 2 * req_forbid_h2_a1.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h2_a1]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h2_a1 1830 [2283, 2290] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h2_a2 : Request := ⟨helperBank 2, helperReserve 2, 2, 1, 257561, 28⟩
theorem forbid_h2_a2 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257561 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 55 := by
  by_contra hge
  have hs : 2 * req_forbid_h2_a2.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h2_a2]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h2_a2 2000 [2277, 2281, 2290] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h2_a3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 386342, 27⟩
theorem forbid_h2_a3 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 53 := by
  by_contra hge
  have hs : 2 * req_forbid_h2_a3.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h2_a3]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h2_a3 2000 [2286, 2290] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h2_a4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 515123, 26⟩
theorem forbid_h2_a4 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 51 := by
  by_contra hge
  have hs : 2 * req_forbid_h2_a4.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h2_a4]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h2_a4 2000 [2290] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h2_a5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 643904, 43⟩
theorem forbid_h2_a5 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 43 := by
  by_contra hge
  have hs : 43 ≤ seedDegree G := by omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h2_a5 [2286, 2290] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h2_a6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 772685, 25⟩
theorem forbid_h2_a6 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 25 := by
  by_contra hge
  have hs : 25 ≤ seedDegree G := by omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h2_a6 [2283, 2290] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h2_a7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 901466, 2⟩
theorem forbid_h2_a7 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 901466 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 2 := by
  by_contra hge
  have hs : 2 ≤ seedDegree G := by omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h2_a7 [2279, 2290] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h3_a1 : Request := ⟨helperBank 3, helperReserve 3, 1, 1, 128780, 29⟩
theorem forbid_h3_a1 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128780 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 57 := by
  by_contra hge
  have hs : 2 * req_forbid_h3_a1.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h3_a1]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h3_a1 3310 [2282, 2290] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h3_a2 : Request := ⟨helperBank 3, helperReserve 3, 2, 1, 257561, 28⟩
theorem forbid_h3_a2 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257561 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 55 := by
  by_contra hge
  have hs : 2 * req_forbid_h3_a2.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h3_a2]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h3_a2 3310 [2283, 2290] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h3_a3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 386342, 27⟩
theorem forbid_h3_a3 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 53 := by
  by_contra hge
  have hs : 2 * req_forbid_h3_a3.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h3_a3]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h3_a3 3310 [2287, 2290] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h3_a4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 515123, 26⟩
theorem forbid_h3_a4 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 51 := by
  by_contra hge
  have hs : 2 * req_forbid_h3_a4.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h3_a4]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h3_a4 3310 [2290] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h3_a5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 643904, 42⟩
theorem forbid_h3_a5 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 42 := by
  by_contra hge
  have hs : 42 ≤ seedDegree G := by omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h3_a5 [2278, 2285, 2290] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h3_a6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 772685, 25⟩
theorem forbid_h3_a6 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 25 := by
  by_contra hge
  have hs : 25 ≤ seedDegree G := by omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h3_a6 [2280, 2290] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h3_a7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 901466, 3⟩
theorem forbid_h3_a7 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 901466 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 3 := by
  by_contra hge
  have hs : 3 ≤ seedDegree G := by omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h3_a7 [2280, 2290] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h4_a1 : Request := ⟨helperBank 4, helperReserve 4, 1, 1, 128780, 29⟩
theorem forbid_h4_a1 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128780 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 57 := by
  by_contra hge
  have hs : 2 * req_forbid_h4_a1.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h4_a1]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h4_a1 9703 [2287, 2290] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h4_a2 : Request := ⟨helperBank 4, helperReserve 4, 2, 1, 257561, 28⟩
theorem forbid_h4_a2 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257561 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 55 := by
  by_contra hge
  have hs : 2 * req_forbid_h4_a2.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h4_a2]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h4_a2 9703 [2287, 2290] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h4_a3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 386342, 27⟩
theorem forbid_h4_a3 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 53 := by
  by_contra hge
  have hs : 2 * req_forbid_h4_a3.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h4_a3]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h4_a3 9703 [2289, 2290] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h4_a4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 515123, 26⟩
theorem forbid_h4_a4 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 51 := by
  by_contra hge
  have hs : 2 * req_forbid_h4_a4.seed - 1 ≤ seedDegree G := by dsimp only [req_forbid_h4_a4]; omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h4_a4 9703 [2290] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h4_a5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 643904, 41⟩
theorem forbid_h4_a5 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 41 := by
  by_contra hge
  have hs : 41 ≤ seedDegree G := by omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h4_a5 [2277, 2280, 2289, 2290] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h4_a6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 772685, 25⟩
theorem forbid_h4_a6 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 25 := by
  by_contra hge
  have hs : 25 ≤ seedDegree G := by omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h4_a6 [2283, 2290] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)
private def req_forbid_h4_a7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 901466, 3⟩
theorem forbid_h4_a7 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 901466 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < 3 := by
  by_contra hge
  have hs : 3 ≤ seedDegree G := by omega
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h4_a7 [2278, 2284, 2290] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)


def forbidCutoff (k : Fin 5) (a : ℕ) : ℕ :=
  match k.val with
  | 0 => match a with
    | 1 => 57
    | 2 => 55
    | 3 => 53
    | 4 => 51
    | 5 => 41
    | 6 => 24
    | 7 => 2
    | _ => 1
  | 1 => match a with
    | 1 => 57
    | 2 => 55
    | 3 => 53
    | 4 => 51
    | 5 => 43
    | 6 => 25
    | 7 => 3
    | _ => 1
  | 2 => match a with
    | 1 => 57
    | 2 => 55
    | 3 => 53
    | 4 => 51
    | 5 => 43
    | 6 => 25
    | 7 => 2
    | _ => 1
  | 3 => match a with
    | 1 => 57
    | 2 => 55
    | 3 => 53
    | 4 => 51
    | 5 => 42
    | 6 => 25
    | 7 => 3
    | _ => 1
  | 4 => match a with
    | 1 => 57
    | 2 => 55
    | 3 => 53
    | 4 => 51
    | 5 => 41
    | 6 => 25
    | 7 => 3
    | _ => 1
  | _ => 1

def affineCap (k : Fin 5) : ℕ :=
  match k.val with
  | 0 => 56
  | 1 => 56
  | 2 => 56
  | 3 => 56
  | 4 => 56
  | _ => 1

theorem forbid_a1_k {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (k : Fin 5) (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128780 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G ≤ affineCap k := by
  fin_cases k
  · have hlt := forbid_h0_a1 lo hi Crt word M com hd hw; change seedDegree G ≤ 56; omega
  · have hlt := forbid_h1_a1 lo hi Crt word M com hd hw; change seedDegree G ≤ 56; omega
  · have hlt := forbid_h2_a1 lo hi Crt word M com hd hw; change seedDegree G ≤ 56; omega
  · have hlt := forbid_h3_a1 lo hi Crt word M com hd hw; change seedDegree G ≤ 56; omega
  · have hlt := forbid_h4_a1 lo hi Crt word M com hd hw; change seedDegree G ≤ 56; omega

theorem forbid_helper {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (k : Fin 5) (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (ha2 : 2 ≤ jetDegree G) (ha7 : jetDegree G ≤ 7)
    (hwt : jetDegree G * 128781 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G < forbidCutoff k (jetDegree G) := by
  generalize ha : jetDegree G = a at ha2 ha7 hwt ⊢
  have hw : a * 128781 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw := hwt
  fin_cases k <;> interval_cases a
  · exact forbid_h0_a2 lo hi Crt word M com (by omega) hw
  · exact forbid_h0_a3 lo hi Crt word M com (by omega) hw
  · exact forbid_h0_a4 lo hi Crt word M com (by omega) hw
  · exact forbid_h0_a5 lo hi Crt word M com (by omega) hw
  · exact forbid_h0_a6 lo hi Crt word M com (by omega) hw
  · exact forbid_h0_a7 lo hi Crt word M com (by omega) hw
  · exact forbid_h1_a2 lo hi Crt word M com (by omega) hw
  · exact forbid_h1_a3 lo hi Crt word M com (by omega) hw
  · exact forbid_h1_a4 lo hi Crt word M com (by omega) hw
  · exact forbid_h1_a5 lo hi Crt word M com (by omega) hw
  · exact forbid_h1_a6 lo hi Crt word M com (by omega) hw
  · exact forbid_h1_a7 lo hi Crt word M com (by omega) hw
  · exact forbid_h2_a2 lo hi Crt word M com (by omega) hw
  · exact forbid_h2_a3 lo hi Crt word M com (by omega) hw
  · exact forbid_h2_a4 lo hi Crt word M com (by omega) hw
  · exact forbid_h2_a5 lo hi Crt word M com (by omega) hw
  · exact forbid_h2_a6 lo hi Crt word M com (by omega) hw
  · exact forbid_h2_a7 lo hi Crt word M com (by omega) hw
  · exact forbid_h3_a2 lo hi Crt word M com (by omega) hw
  · exact forbid_h3_a3 lo hi Crt word M com (by omega) hw
  · exact forbid_h3_a4 lo hi Crt word M com (by omega) hw
  · exact forbid_h3_a5 lo hi Crt word M com (by omega) hw
  · exact forbid_h3_a6 lo hi Crt word M com (by omega) hw
  · exact forbid_h3_a7 lo hi Crt word M com (by omega) hw
  · exact forbid_h4_a2 lo hi Crt word M com (by omega) hw
  · exact forbid_h4_a3 lo hi Crt word M com (by omega) hw
  · exact forbid_h4_a4 lo hi Crt word M com (by omega) hw
  · exact forbid_h4_a5 lo hi Crt word M com (by omega) hw
  · exact forbid_h4_a6 lo hi Crt word M com (by omega) hw
  · exact forbid_h4_a7 lo hi Crt word M com (by omega) hw

/-! ### 2. Tier-1 Non-Affine Helper Shrinking -/

def naU : Fin 5 → ℕ := ![7069, 8401, 11216, 20374, 59968]

private def naCover (k : Fin 5) : List ℕ :=
  match k.val with
  | 0 => [2277, 2280, 2290]
  | 1 => [2277, 2280, 2290]
  | 2 => [2277, 2280, 2290]
  | 3 => [2277, 2280, 2290]
  | 4 => [2277, 2280, 2289, 2290]
  | _ => [2290]

private theorem tri_na (k : Fin 5) :
    Cover (Triangular ⟨bankAt k (naU k), helperReserve k, 3, 2, 257561 + 128780, 2⟩) 2290 2277 (naCover k) := by
  fin_cases k <;> exact Compact.triangleCover (by decide +kernel)

theorem shr_na (k : Fin 5) {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (h2 : 2 ≤ jetDegree G)
    (hw : 257561 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hs : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core k (naU k) 2 257561 1 (naCover k)
    (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
    (by fin_cases k <;> decide) (by fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel))
    (tri_na k) lo hi Crt word phys com h2 hw hs

/-! ### 3. K3 Avoidance Bank -/

abbrev bankK3 : P1_7.Bank := ⟨⟨3629,5047,1126,76730⟩,1467231441256448,18226904912059⟩
theorem bankK3_ok : P3_7_1.BankOK bankK3 :=
  bank_ok 3629 5047 1126 76730 1467231441256448 18226904912059 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def req_avoid_K3_a2 : Request := ⟨bankK3, 50, 2, 1, 257561, 21⟩
theorem avoid_K3_a2 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 257561 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 41 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179691 h 50 - 1), ¬ G ∣ Q :=
  avoiding_of_rect_cover req_avoid_K3_a2 9337 [2287, 2290] bankK3_ok rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by dsimp only [req_avoid_K3_a2]; omega)
private def req_avoid_K3_a3 : Request := ⟨bankK3, 50, 3, 1, 386342, 20⟩
theorem avoid_K3_a3 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 39 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179691 h 50 - 1), ¬ G ∣ Q :=
  avoiding_of_rect_cover req_avoid_K3_a3 9337 [2282, 2290] bankK3_ok rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by dsimp only [req_avoid_K3_a3]; omega)
private def req_avoid_K3_a4 : Request := ⟨bankK3, 50, 4, 1, 515123, 31⟩
theorem avoid_K3_a4 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179691 h 50 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K3_a4 [2280, 2290] bankK3_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_avoid_K3_a5 : Request := ⟨bankK3, 50, 5, 1, 643904, 17⟩
theorem avoid_K3_a5 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 17 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179691 h 50 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K3_a5 [2277, 2280, 2289, 2290] bankK3_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_avoid_K3_a6 : Request := ⟨bankK3, 50, 6, 1, 772685, 1⟩
theorem avoid_K3_a6 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179691 h 50 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K3_a6 [2290] bankK3_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_avoid_K3_a7 : Request := ⟨bankK3, 50, 7, 1, 901466, 1⟩
theorem avoid_K3_a7 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 7 ≤ jetDegree G) (hw : 901466 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179691 h 50 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K3_a7 [2290] bankK3_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_avoid_K3_a2_49 : Request := ⟨bankK3, 76, 2, 1, 257561, 25⟩
theorem avoid_K3_a2_49 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 257561 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 49 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179691 h 76 - 1), ¬ G ∣ Q :=
  avoiding_of_rect_cover req_avoid_K3_a2_49 9337 [2280, 2290] bankK3_ok rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by dsimp only [req_avoid_K3_a2_49]; omega)


end
end Koala6974.Band74M.HelperForbid

end Band74M
