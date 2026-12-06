import ProximityPrize.SubmissionLower.Band73_BankRealAxis
import ProximityPrize.SubmissionLower.Band73_Helper5
import ProximityPrize.SubmissionLower.Band73_PairBanks
import ProximityPrize.SubmissionLower.Z6969Pack0556_73
import ProximityPrize.SubmissionLower.Z6969PoleFast_73

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Koala6972.Band2283.HelperForbid
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969
open PhysicalWindow
open Koala6972.Band2283.Helper5
  (bankAt helperBank helperReserve helperU helperCutoff bankAt_ok helper_bank_ok
   auxBank1At aux1U aux1Reserve auxBank1
   aux1Cutoff auxBank1At_ok)
open Koala6972.Band2283.RectSource (avoiding_of_cover)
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
    (hJ : req.shape.J < 131071 - 2371) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179701 2292 req.reserve)
    (hcov : Cover (Triangular req) 2371 2292 ends)
    {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371)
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
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179701 2292 h req.reserve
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
    (hJ : req.shape.J < 131071 - 2371) (hU : req.shape.U < K1.p)
    (hsh : short ≤ req.shape.U)
    (hwide : req.shape.B * (131071 - 2292) ≤ req.top 2371)
    (hnz : 0 < req.top 2371)
    (hcov : Cover (Rectangle req short) 2371 2292 ends)
    {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371)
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
    (hJ : small.shape.J < 131071 - 2371) (hU : small.shape.U < K1.p)
    (hres : 2 * r ≤ small.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard small 179701 2292 r)
    (hcov : Cover (Triangular ⟨small, r, deg + 1, 2, wt + 128699, sd + 1⟩) 2371 2292 ends)
    {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (evaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179701 h r - 1)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179701 h r - 1)) G ∧
    (∃ H ∈ evaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179701 h r - 1), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179701 h r - 1)) Q₁ →
      PrefixRows.Common (evaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179701 h r - 1)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  obtain ⟨a, b, ha, hb, hble, htri⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := Lower6960.HelperSource.width_at_height small 179701 2292 h r lo (hi.trans (by decide)) hres hw
  have hcut : (⟨small, r, deg + 1, 2, wt + 128699, sd + 1⟩ : Request).top h - 1 =
      Lower6960.HelperSource.cutoffCount big.shape 179701 h r - 1 := by
    change Lower6960.HelperSource.cutoffCount small.shape 179701 h r - 1 = _
    simp only [Lower6960.HelperSource.cutoffCount, hm]
  have hsub : evaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179701 h r - 1) ≤
      evaluated Crt word big.shape (Lower6960.HelperSource.cutoffCount big.shape 179701 h r - 1) :=
    fun Q hQ => K1_14_1.evaluated_mono Crt word hm hB hJeq hu le_rfl hQ
  have hcom : PrefixRows.Common (evaluated Crt word small.shape (Lower6960.HelperSource.cutoffCount big.shape 179701 h r - 1)) G :=
    ⟨common.1, common.2.1, common.2.2.1, fun Q hQ => common.2.2.2 Q (hsub hQ)⟩
  have hnz := Lower6960.Prefix6969KnownHelper.restricted_nonzero
    ⟨small, r, deg + 1, 2, wt + 128699, sd + 1⟩
    hp hl ha hb (hJ.trans_le (by omega)) (by dsimp; omega) htri hsmallOk hwide Crt word
  have huniq := Lower6960.Prefix6969KnownHelper.known_unique small r
    deg wt sd 128699 hp hl ha hb (hJ.trans_le (by omega)) hsmallOk hU hwide htri
    Crt word phys (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hcom)
    jd wd ud (by omega)
  refine ⟨hcom, ?_, ?_⟩
  · simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hnz
  · intro Q₁ Q₂ hQ₁ hQ₂ hcop
    exact huniq Q₁ Q₂ (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hQ₁)
      (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hQ₂) hcop

theorem shrink_core (k : Fin 5) (u deg wt sd : ℕ) (ends : List ℕ)
    (hu : u ≤ helperU k) (hJ : (bankAt k u).shape.J < 131071 - 2371)
    (hU : (bankAt k u).shape.U < K1.p)
    (hres : 2 * helperReserve k ≤ (bankAt k u).shape.B)
    (hw : Lower6960.HelperSource.WidthGuard (bankAt k u) 179701 2292 (helperReserve k))
    (hcov : Cover (Triangular ⟨bankAt k u, helperReserve k, deg + 1, 2, wt + 128699, sd + 1⟩) 2371 2292 ends)
    {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371)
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

/-! ### 1. Exact `forbid_a1` (`s ≤ 56` for affine primes) and `forbid_helper` (`forb[5][8]`) -/

private def req_fh0_a1 : Request := ⟨helperBank 0, helperReserve 0, 1, 1, 128699, 29⟩
theorem forbid_h0_a1 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128699 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 57 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh0_a1 900 [2295, 2311, 2371] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh0_a1]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh0_a2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 257399, 28⟩
theorem forbid_h0_a2 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257399 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 55 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh0_a2 900 [2292, 2296, 2312, 2371] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh0_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh0_a3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 386099, 27⟩
theorem forbid_h0_a3 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386099 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 53 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh0_a3 1000 [2304, 2356, 2371] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh0_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh0_a4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 514799, 26⟩
theorem forbid_h0_a4 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514799 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh0_a4 900 [2293, 2301, 2333, 2371] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh0_a4]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh0_a5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 643499, 43⟩
theorem forbid_h0_a5 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643499 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 43 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh0_a5 [2294, 2306, 2354, 2371] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh0_a6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 772199, 25⟩
theorem forbid_h0_a6 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772199 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh0_a6 [2296, 2316, 2371] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh0_a7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 900899, 2⟩
theorem forbid_h0_a7 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 900899 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 2 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh0_a7 [2297, 2321, 2371] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh1_a1 : Request := ⟨helperBank 1, helperReserve 1, 1, 1, 128699, 29⟩
theorem forbid_h1_a1 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128699 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 57 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh1_a1 1100 [2292, 2296, 2311, 2368, 2371] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh1_a1]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh1_a2 : Request := ⟨helperBank 1, helperReserve 1, 2, 1, 257399, 28⟩
theorem forbid_h1_a2 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257399 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 55 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh1_a2 1200 [2294, 2306, 2351, 2371] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh1_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh1_a3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 386099, 27⟩
theorem forbid_h1_a3 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386099 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 53 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh1_a3 1200 [2299, 2329, 2371] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh1_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh1_a4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 514799, 26⟩
theorem forbid_h1_a4 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514799 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh1_a4 1100 [2295, 2310, 2367, 2371] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh1_a4]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh1_a5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 643499, 43⟩
theorem forbid_h1_a5 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643499 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 43 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh1_a5 [2294, 2305, 2347, 2371] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh1_a6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 772199, 26⟩
theorem forbid_h1_a6 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772199 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh1_a6 [2300, 2334, 2371] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh1_a7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 900899, 3⟩
theorem forbid_h1_a7 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 900899 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 3 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh1_a7 [2296, 2315, 2371] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh2_a1 : Request := ⟨helperBank 2, helperReserve 2, 1, 1, 128699, 29⟩
theorem forbid_h2_a1 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128699 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 57 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh2_a1 1600 [2292, 2296, 2310, 2359, 2371] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh2_a1]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh2_a2 : Request := ⟨helperBank 2, helperReserve 2, 2, 1, 257399, 28⟩
theorem forbid_h2_a2 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257399 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 55 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh2_a2 1600 [2294, 2304, 2339, 2371] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh2_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh2_a3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 386099, 27⟩
theorem forbid_h2_a3 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386099 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 53 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh2_a3 1600 [2298, 2322, 2371] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh2_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh2_a4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 514799, 26⟩
theorem forbid_h2_a4 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514799 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh2_a4 1600 [2305, 2354, 2371] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh2_a4]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh2_a5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 643499, 43⟩
theorem forbid_h2_a5 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643499 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 43 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh2_a5 [2296, 2313, 2371] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh2_a6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 772199, 25⟩
theorem forbid_h2_a6 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772199 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh2_a6 [2293, 2300, 2325, 2371] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh2_a7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 900899, 3⟩
theorem forbid_h2_a7 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 900899 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 3 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh2_a7 [2297, 2318, 2371] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh3_a1 : Request := ⟨helperBank 3, helperReserve 3, 1, 1, 128699, 29⟩
theorem forbid_h3_a1 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128699 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 57 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh3_a1 2700 [2293, 2300, 2322, 2371] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh3_a1]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh3_a2 : Request := ⟨helperBank 3, helperReserve 3, 2, 1, 257399, 28⟩
theorem forbid_h3_a2 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257399 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 55 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh3_a2 2700 [2292, 2295, 2305, 2337, 2371] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh3_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh3_a3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 386099, 27⟩
theorem forbid_h3_a3 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386099 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 53 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh3_a3 2700 [2293, 2299, 2318, 2371] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh3_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh3_a4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 514799, 26⟩
theorem forbid_h3_a4 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514799 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh3_a4 2700 [2295, 2308, 2350, 2371] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh3_a4]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh3_a5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 643499, 43⟩
theorem forbid_h3_a5 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643499 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 43 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh3_a5 [2299, 2325, 2371] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh3_a6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 772199, 25⟩
theorem forbid_h3_a6 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772199 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh3_a6 [2293, 2299, 2318, 2371] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh3_a7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 900899, 3⟩
theorem forbid_h3_a7 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 900899 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 3 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh3_a7 [2293, 2299, 2318, 2371] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh4_a1 : Request := ⟨helperBank 4, helperReserve 4, 1, 1, 128699, 29⟩
theorem forbid_h4_a1 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128699 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 57 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh4_a1 6300 [2293, 2299, 2317, 2371] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh4_a1]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh4_a2 : Request := ⟨helperBank 4, helperReserve 4, 2, 1, 257399, 28⟩
theorem forbid_h4_a2 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257399 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 55 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh4_a2 6300 [2292, 2295, 2304, 2331, 2371] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh4_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh4_a3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 386099, 27⟩
theorem forbid_h4_a3 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386099 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 53 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh4_a3 6300 [2292, 2295, 2304, 2332, 2371] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh4_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh4_a4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 514799, 26⟩
theorem forbid_h4_a4 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514799 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_fh4_a4 6300 [2295, 2307, 2344, 2371] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_fh4_a4]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_fh4_a5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 643499, 43⟩
theorem forbid_h4_a5 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643499 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 43 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh4_a5 [2298, 2319, 2371] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh4_a6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 772199, 25⟩
theorem forbid_h4_a6 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772199 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh4_a6 [2292, 2295, 2304, 2331, 2371] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_fh4_a7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 900899, 3⟩
theorem forbid_h4_a7 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 900899 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 3 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_fh4_a7 [2293, 2299, 2317, 2371] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)


def forbidCutoff (k : Fin 5) (a : ℕ) : ℕ :=
  match k, a with
  | ⟨0, _⟩, 2 => 55 | ⟨0, _⟩, 3 => 53 | ⟨0, _⟩, 4 => 51 | ⟨0, _⟩, 5 => 43 | ⟨0, _⟩, 6 => 25 | ⟨0, _⟩, 7 => 2
  | ⟨1, _⟩, 2 => 55 | ⟨1, _⟩, 3 => 53 | ⟨1, _⟩, 4 => 51 | ⟨1, _⟩, 5 => 43 | ⟨1, _⟩, 6 => 26 | ⟨1, _⟩, 7 => 3
  | ⟨2, _⟩, 2 => 55 | ⟨2, _⟩, 3 => 53 | ⟨2, _⟩, 4 => 51 | ⟨2, _⟩, 5 => 43 | ⟨2, _⟩, 6 => 25 | ⟨2, _⟩, 7 => 3
  | ⟨3, _⟩, 2 => 55 | ⟨3, _⟩, 3 => 53 | ⟨3, _⟩, 4 => 51 | ⟨3, _⟩, 5 => 43 | ⟨3, _⟩, 6 => 25 | ⟨3, _⟩, 7 => 3
  | ⟨4, _⟩, 2 => 55 | ⟨4, _⟩, 3 => 53 | ⟨4, _⟩, 4 => 51 | ⟨4, _⟩, 5 => 43 | ⟨4, _⟩, 6 => 25 | ⟨4, _⟩, 7 => 3
  | _, _ => 57

abbrev affineCap (k : Fin 5) : ℕ :=
  match k.val with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 56 | _ => 56

theorem forbid_a1_k {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128699 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G ≤ affineCap k := by
  by_contra hlt
  fin_cases k
  · exact forbid_h0_a1 lo hi Crt word M com hd hw (by simp only [affineCap] at hlt; omega)
  · exact forbid_h1_a1 lo hi Crt word M com hd hw (by simp only [affineCap] at hlt; omega)
  · exact forbid_h2_a1 lo hi Crt word M com hd hw (by simp only [affineCap] at hlt; omega)
  · exact forbid_h3_a1 lo hi Crt word M com hd hw (by simp only [affineCap] at hlt; omega)
  · exact forbid_h4_a1 lo hi Crt word M com hd hw (by simp only [affineCap] at hlt; omega)

theorem forbid_a1 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (hd : 1 ≤ jetDegree G) (hw : 128699 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
    seedDegree G ≤ 56 :=
  (forbid_a1_k lo hi Crt word M k com hd hw).trans (by fin_cases k <;> decide)

theorem forbid_helper {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (h2 : 2 ≤ jetDegree G) (h7 : jetDegree G ≤ 7)
    (hw : jetDegree G * 128700 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) :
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

/-! ### 2. Tier-1 Non-Affine Helper Shrinking (`naU = ![5966, 7176, 9382, 17772, 40206]`) -/

def naU : Fin 5 → ℕ := ![6373, 7466, 9907, 18073, 41756]

private theorem tri_na (k : Fin 5) :
    Cover (Triangular ⟨bankAt k (naU k), helperReserve k, 3, 2, 257399 + 128699, 2⟩) 2371 2292 [2292, 2295, 2304, 2331, 2371] := by
  fin_cases k <;> exact Compact.triangleCover (by decide +kernel)

theorem shr_na (k : Fin 5) {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (h2 : 2 ≤ jetDegree G)
    (hw : 257399 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hs : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt k (naU k)).shape (helperCutoff k h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core k (naU k) 2 257399 1 [2292, 2295, 2304, 2331, 2371]
    (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
    (by fin_cases k <;> decide) (by fin_cases k <;> (unfold Lower6960.HelperSource.WidthGuard; decide +kernel))
    (tri_na k) lo hi Crt word phys com h2 hw hs


abbrev bankK2 : P1_7.Bank := ⟨⟨680,945,211,22000⟩,9707508465664,22577384923⟩
theorem bankK2_ok : P3_7_1.BankOK bankK2 := bank_ok 680 945 211 22000 9707508465664 22577384923 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankK3 : P1_7.Bank := ⟨⟨1400,1946,434,30000⟩,84356519690240,403800779713⟩
theorem bankK3_ok : P3_7_1.BankOK bankK3 := bank_ok 1400 1946 434 30000 84356519690240 403800779713 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def req_avoid_K3_a2 : Request := ⟨bankK3, 18, 2, 1, 257399, 21⟩
theorem avoid_K3_a2 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 257399 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 41 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179701 h 18 - 1), ¬ G ∣ Q :=
  avoiding_of_rect_cover req_avoid_K3_a2 4000 [2323, 2371] bankK3_ok rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by dsimp only [req_avoid_K3_a2]; omega)

private def req_avoid_K3_a3 : Request := ⟨bankK3, 18, 3, 1, 386099, 20⟩
theorem avoid_K3_a3 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386099 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 39 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179701 h 18 - 1), ¬ G ∣ Q :=
  avoiding_of_rect_cover req_avoid_K3_a3 4000 [2323, 2371] bankK3_ok rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by dsimp only [req_avoid_K3_a3]; omega)

private def req_avoid_K3_a4 : Request := ⟨bankK3, 18, 4, 1, 514799, 31⟩
theorem avoid_K3_a4 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514799 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179701 h 18 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K3_a4 [2299, 2324, 2371] bankK3_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_avoid_K3_a5 : Request := ⟨bankK3, 18, 5, 1, 643499, 17⟩
theorem avoid_K3_a5 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643499 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 17 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179701 h 18 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K3_a5 [2298, 2320, 2371] bankK3_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_avoid_K3_a6 : Request := ⟨bankK3, 18, 6, 1, 772199, 1⟩
theorem avoid_K3_a6 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772199 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179701 h 18 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K3_a6 [2326, 2371] bankK3_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_avoid_K3_a7 : Request := ⟨bankK3, 18, 7, 1, 900899, 1⟩
theorem avoid_K3_a7 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 7 ≤ jetDegree G) (hw : 900899 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179701 h 18 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K3_a7 [2371] bankK3_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

/-! ### 4. Mid-Reserve Pair-Avoidance Banks (`reqP4_20`, `reqP5_20`) -/

def reqP4_20 : Request := ⟨Research6969.TransitionBanks.bank146 78000, 20, 4, 2, 514798, 2⟩
def reqP5_20 : Request := ⟨Research6969.TransitionBanks.bank141 73000, 20, 5, 2, 643498, 40⟩

theorem tri_P4_20 : Cover (Triangular reqP4_20) 2371 2292 [2301, 2336, 2371] := Compact.triangleCover (by decide +kernel)
theorem tri_P5_20 : Cover (Triangular reqP5_20) 2371 2292 [2300, 2332, 2371] := Compact.triangleCover (by decide +kernel)

theorem avoiding_P4_20 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : 4 ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : 514798 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : 2 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word reqP4_20.shape (reqP4_20.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word reqP4_20.shape (reqP4_20.top h - 1), ¬ G₂ ∣ Q) :=
  Koala6972.Band2283.PairBanks.avoiding_either_cover reqP4_20 [2301, 2336, 2371]
    (Research6969.TransitionBanks.rank146 78000) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) tri_P4_20
    lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hdeg hwt hseed

theorem avoiding_P5_20 {h : ℕ} (lo : 2292 ≤ h) (hi : h ≤ 2371)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : 5 ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : 643498 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : 40 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word reqP5_20.shape (reqP5_20.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word reqP5_20.shape (reqP5_20.top h - 1), ¬ G₂ ∣ Q) :=
  Koala6972.Band2283.PairBanks.avoiding_either_cover reqP5_20 [2300, 2332, 2371]
    (Research6969.TransitionBanks.rank141 73000) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) tri_P5_20
    lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hdeg hwt hseed

end
end Koala6972.Band2283.HelperForbid
