import ProximityPrize.SubmissionLower.Band2295_BankRealAxis
import ProximityPrize.SubmissionLower.Band2295_Helper5
import ProximityPrize.SubmissionLower.Band2295_PairBanks
import ProximityPrize.SubmissionLower.Z6969Pack0556
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-!
# Helper Self-Forbidding, MainHead Shrinking, Universal Pencil Kills & Mid Pair Banks (`Band2295_HelperForbid`)

Exports four verified toolkits on `[2295, 2325]`:
1. **Self-forbidding of `H_0..H_4`**: exact `(k, a, s_kill)` contradictions when `Common (evaluated H_k) G`.
2. **`MainHead` shrinking of `H_0..H_4`**: `Prefix6969KnownHelper.known_unique` + `nonzero` on shrunk `bankAt k u`.
3. **Universal Pencil Kill banks**: `bankK2 (680, 945, 211, 22000 @ r=6)` and `bankK3 (1400, 1946, 434, 30000 @ r=20)`
   with certified avoiding polynomials for every heavy `(a, s)`.
4. **Mid-reserve pair banks**: `reqP4_20 (bank146 38831 @ r=20)` and `reqP5_20 (bank141 27897 @ r=20)`.
-/

namespace Koala6971.Band2295.HelperForbid
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969
open PhysicalWindow
open Koala6971.Band2295.Helper5 (bankAt helperBank helperReserve helperU helperCutoff bankAt_ok helper_bank_ok)
open Koala6971.Band2295.RectSource (avoiding_of_cover)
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

/-- Generic triangular avoidance from `PhysicalWindow.Cover Triangular 2325 2295 ends`. -/
theorem avoiding_of_tri_cover (req : Request) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - 2325) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179720 2295 req.reserve)
    (hcov : Cover (Triangular req) 2325 2295 ends)
    {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325)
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
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179720 2295 h req.reserve
    lo (hi.trans (by decide)) hres hw
  have hnz : 0 < req.top h := (Nat.zero_le _).trans_lt hwide
  have hpos := triangle_positive req hp ha hb (hJ.trans_le (by omega)) (by omega) htri
  by_contra all
  push Not at all
  exact HelperAvoidance.triangle_contradiction hp hl Crt word req.bank M irr.ne_zero
    hdeg (hsl ▸ sl) hwt hseed hr.moment.2 hnz hwide.le hr.nodes hr.moment.1 hpos fun W hW P hP => by
      apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr sl us hU _ P hP
      rw [RectangularHelperShift.all_axes]; exact all


/-- Wrapper around `Band2295.RectSource.avoiding_of_cover` on `[2295, 2325]`. -/
theorem avoiding_of_rect_cover (req : Request) (short : ℕ) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - 2325) (hU : req.shape.U < K1.p)
    (hsh : short ≤ req.shape.U)
    (hwide : req.shape.B * (131071 - 2295) ≤ req.top 2325)
    (hnz : 0 < req.top 2325)
    (hcov : Cover (Rectangle req short) 2325 2295 ends)
    {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hdeg : req.jet ≤ jetDegree G)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hseed : 2 * req.seed - 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G ∣ Q :=
  avoiding_of_cover hcov lo hi (by omega) (by omega) hJ hwide hnz hsh (by omega) hr hU
    Crt word M irr sl us hdeg (by omega) hwt hseed

/-- Generic `MainHead` shrinking from `Cover Triangular 2325 2295 ends` on `bankAt k u`. -/
theorem shrink_core (k : Fin 5) (u deg wt sd : ℕ) (ends : List ℕ)
    (hu : u ≤ helperU k) (hJ : (bankAt k u).shape.J < 131071 - 2325)
    (hU : (bankAt k u).shape.U < K1.p)
    (hres : 2 * helperReserve k ≤ (bankAt k u).shape.B)
    (hw : Lower6960.HelperSource.WidthGuard (bankAt k u) 179720 2295 (helperReserve k))
    (hcov : Cover (Triangular ⟨bankAt k u, helperReserve k, deg + 1, 2, wt + 128745, sd + 1⟩) 2325 2295 ends)
    {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325)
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
  obtain ⟨a, b, ha, hb, hble, htri⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := Lower6960.HelperSource.width_at_height (bankAt k u) 179720 2295 h (helperReserve k)
    lo (hi.trans (by decide)) hres hw
  have hcut : (⟨bankAt k u, helperReserve k, deg + 1, 2, wt + 128745, sd + 1⟩ : Request).top h - 1 =
      helperCutoff k h := by
    fin_cases k <;> rfl
  have hsub : evaluated Crt word (bankAt k u).shape (helperCutoff k h) ≤
      evaluated Crt word (helperBank k).shape (helperCutoff k h) := by
    intro Q hQ
    have hm : (bankAt k u).shape.m = (helperBank k).shape.m := by fin_cases k <;> rfl
    have hB : (bankAt k u).shape.B = (helperBank k).shape.B := by fin_cases k <;> rfl
    have hJeq : (bankAt k u).shape.J = (helperBank k).shape.J := by fin_cases k <;> rfl
    have hUle : (bankAt k u).shape.U ≤ (helperBank k).shape.U := by fin_cases k <;> exact hu
    exact K1_14_1.evaluated_mono Crt word (by rw [hm]) (by rw [hB]) (by rw [hJeq]) hUle le_rfl hQ
  have hcom : PrefixRows.Common (evaluated Crt word (bankAt k u).shape (helperCutoff k h)) G :=
    ⟨common.1, common.2.1, common.2.2.1, fun Q hQ => common.2.2.2 Q (hsub hQ)⟩
  have hnz := Lower6960.Prefix6969KnownHelper.restricted_nonzero
    ⟨bankAt k u, helperReserve k, deg + 1, 2, wt + 128745, sd + 1⟩
    hp hl ha hb (hJ.trans_le (by omega)) (by dsimp; omega) htri (bankAt_ok k u) hwide Crt word
  have huniq := Lower6960.Prefix6969KnownHelper.known_unique (bankAt k u) (helperReserve k)
    deg wt sd 128745 hp hl ha hb (hJ.trans_le (by omega)) (bankAt_ok k u) hU hwide htri
    Crt word phys (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hcom)
    jd wd ud (by omega)
  refine ⟨hcom, ?_, ?_⟩
  · simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hnz
  · simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using huniq

/-! ### 1. Self-Forbidding of `H_0..H_4` -/

private def req_forbid_h0_a2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 300677, 26⟩
theorem forbid_h0_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 300677 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h0_a2 1000 [2303, 2325] (helper_bank_ok 0) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h0_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h0_a3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 386237, 51⟩
theorem forbid_h0_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h0_a3 [2304, 2325] (helper_bank_ok 0) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h0_a4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 514983, 44⟩
theorem forbid_h0_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 44 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h0_a4 [2303, 2325] (helper_bank_ok 0) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h0_a5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 643729, 35⟩
theorem forbid_h0_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h0_a5 [2303, 2325] (helper_bank_ok 0) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h0_a6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 772475, 23⟩
theorem forbid_h0_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 23 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h0_a6 [2305, 2325] (helper_bank_ok 0) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h0_a7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 901221, 7⟩
theorem forbid_h0_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 7 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h0_a7 [2300, 2323, 2325] (helper_bank_ok 0) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h1_a2 : Request := ⟨helperBank 1, helperReserve 1, 2, 1, 300677, 26⟩
theorem forbid_h1_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 300677 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h1_a2 1000 [2309, 2325] (helper_bank_ok 1) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h1_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h1_a3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 386237, 25⟩
theorem forbid_h1_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 49 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h1_a3 1000 [2301, 2325] (helper_bank_ok 1) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h1_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h1_a4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 514983, 43⟩
theorem forbid_h1_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 43 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h1_a4 [2305, 2325] (helper_bank_ok 1) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h1_a5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 643729, 33⟩
theorem forbid_h1_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 33 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h1_a5 [2303, 2325] (helper_bank_ok 1) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h1_a6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 772475, 19⟩
theorem forbid_h1_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 19 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h1_a6 [2296, 2303, 2325] (helper_bank_ok 1) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h1_a7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 901221, 2⟩
theorem forbid_h1_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 2 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h1_a7 [2297, 2308, 2325] (helper_bank_ok 1) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h2_a2 : Request := ⟨helperBank 2, helperReserve 2, 2, 1, 300677, 26⟩
theorem forbid_h2_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 300677 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h2_a2 2000 [2306, 2325] (helper_bank_ok 2) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h2_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h2_a3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 386237, 25⟩
theorem forbid_h2_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 49 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h2_a3 2000 [2311, 2325] (helper_bank_ok 2) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h2_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h2_a4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 514983, 43⟩
theorem forbid_h2_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 43 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h2_a4 [2304, 2325] (helper_bank_ok 2) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h2_a5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 643729, 33⟩
theorem forbid_h2_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 33 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h2_a5 [2299, 2315, 2325] (helper_bank_ok 2) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h2_a6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 772475, 20⟩
theorem forbid_h2_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h2_a6 [2299, 2316, 2325] (helper_bank_ok 2) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h2_a7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 901221, 3⟩
theorem forbid_h2_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 3 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h2_a7 [2296, 2303, 2325] (helper_bank_ok 2) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h3_a2 : Request := ⟨helperBank 3, helperReserve 3, 2, 1, 302646, 44⟩
theorem forbid_h3_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 302646 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 44 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h3_a2 [2300, 2318, 2325] (helper_bank_ok 3) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h3_a3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 386237, 41⟩
theorem forbid_h3_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 41 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h3_a3 [2301, 2322, 2325] (helper_bank_ok 3) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h3_a4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 514983, 35⟩
theorem forbid_h3_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h3_a4 [2297, 2306, 2325] (helper_bank_ok 3) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h3_a5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 643729, 28⟩
theorem forbid_h3_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 28 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h3_a5 [2303, 2325] (helper_bank_ok 3) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h3_a6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 772475, 18⟩
theorem forbid_h3_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 18 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h3_a6 [2304, 2325] (helper_bank_ok 3) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h3_a7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 901221, 5⟩
theorem forbid_h3_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 5 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h3_a7 [2302, 2325] (helper_bank_ok 3) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h4_a2 : Request := ⟨helperBank 4, helperReserve 4, 2, 1, 301837, 24⟩
theorem forbid_h4_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 301837 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 47 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h4_a2 7000 [2305, 2325] (helper_bank_ok 4) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h4_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h4_a3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 386237, 23⟩
theorem forbid_h4_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 45 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h4_a3 7000 [2296, 2302, 2320, 2325] (helper_bank_ok 4) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h4_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h4_a4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 514983, 39⟩
theorem forbid_h4_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 39 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h4_a4 [2303, 2325] (helper_bank_ok 4) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h4_a5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 643729, 30⟩
theorem forbid_h4_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 30 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h4_a5 [2300, 2317, 2325] (helper_bank_ok 4) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h4_a6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 772475, 18⟩
theorem forbid_h4_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 18 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h4_a6 [2298, 2310, 2325] (helper_bank_ok 4) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h4_a7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 901221, 3⟩
theorem forbid_h4_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 3 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h4_a7 [2299, 2314, 2325] (helper_bank_ok 4) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

/-! ### 2. `MainHead` Shrinking of `H_0..H_4` -/

theorem shr_t1_0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 0 5450).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 5450).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 5450).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 5450).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 5450 2 257491 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_t1_1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 1 6570).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 6570).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 6570).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 6570).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 6570 2 257491 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_t1_2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 2 8585).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 8585).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 8585).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 8585).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 8585 2 257491 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_t1_3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 3 16620).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 16620).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 16620).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 16620).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 16620 2 257491 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_t1_4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 4 37290).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 37290).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 37290).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 37290).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 37290 2 257491 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s30_0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 30 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 0 3700).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3700).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 3700).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3700).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3700 2 257491 30 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s30_1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 30 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 1 4300).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4300).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 4300).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4300).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4300 2 257491 30 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s30_2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 30 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 2 5700).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5700).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 5700).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5700).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5700 2 257491 30 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s30_3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 30 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 3 11300).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11300).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 11300).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11300).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11300 2 257491 30 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s30_4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 30 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 4 24600).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 24600).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 24600).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 24600).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 24600 2 257491 30 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s25_0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 0 3720).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3720).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 3720).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3720).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3720 3 386237 25 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s25_1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 1 4320).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4320).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 4320).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4320).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4320 3 386237 25 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s25_2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 2 5700).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5700).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 5700).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5700).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5700 3 386237 25 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s25_3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 3 11500).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11500).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 11500).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11500).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11500 3 386237 25 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s25_4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 4 25000).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25000).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 25000).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25000).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25000 3 386237 25 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a4s21_0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 21 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 0 3700).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3700).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 3700).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3700).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3700 4 514983 21 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a4s21_1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 21 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 1 4300).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4300).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 4300).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4300).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4300 4 514983 21 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a4s21_2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 21 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 2 5700).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5700).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 5700).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5700).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5700 4 514983 21 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a4s21_3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 21 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 3 11500).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11500).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 11500).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11500).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11500 4 514983 21 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a4s21_4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 21 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 4 25000).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25000).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 25000).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25000).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25000 4 514983 21 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a5s10_0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 0 3850).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3850).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 3850).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3850).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3850 5 643729 10 [2315, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a5s10_1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 1 4500).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4500).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 4500).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4500).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4500 5 643729 10 [2318, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a5s10_2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 2 5950).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 5950).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 5950).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 5950).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 5950 5 643729 10 [2322, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a5s10_3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 3 12200).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 12200).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 12200).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 12200).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 12200 5 643729 10 [2320, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a5s10_4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 14 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 4 25000).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 25000).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 25000).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 25000).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 25000 5 643729 14 [2314, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_h4_a4s35 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 35 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 4 20400).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 20400).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 20400).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 20400).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 20400 4 514983 35 [2297, 2306, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_h4_a4s38 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 38 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 4 19750).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 19750).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 19750).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 19750).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 19750 4 514983 38 [2296, 2302, 2320, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_h4_a3s40 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 40 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 4 19900).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 19900).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 19900).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 19900).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 19900 3 386237 40 [2296, 2301, 2316, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_h4_a5s25 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 4 21800).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 21800).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 21800).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 21800).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 21800 5 643729 25 [2296, 2302, 2320, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_h0_a2s20 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 20 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 4250 2 257491 20 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_h1_a2s20 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 20 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 5000 2 257491 20 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_h0_a3s15 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 15 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 4250 3 386237 15 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_h1_a3s15 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 15 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 5000 3 386237 15 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_h0_a4s10 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 4250).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 4250 4 514983 10 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_h1_a4s10 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 5000).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 5000 4 514983 10 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s1_0 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 0 5000).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 5000).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 5000).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 5000).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 5000 3 386237 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s1_1 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 1 5950).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 5950).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 5950).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 5950).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 5950 3 386237 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s1_2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 2 7800).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 7800).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 7800).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 7800).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 7800 3 386237 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s1_3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 3 15400).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 15400).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 15400).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 15400).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 15400 3 386237 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s1_4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G):
    PrefixRows.Common (evaluated Crt word (bankAt 4 34100).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 34100).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 34100).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 34100).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 34100 3 386237 1 [2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

/-! ### 3. Universal Pencil Kill Banks (`bankK2 @ r=6`, `bankK3 @ r=20`) -/

abbrev bankK2 : P1_7.Bank := ⟨⟨680,945,211,22000⟩,9707508465664,22577384923⟩
theorem bankK2_ok : P3_7_1.BankOK bankK2 := bank_ok 680 945 211 22000 9707508465664 22577384923 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankK3 : P1_7.Bank := ⟨⟨1400,1946,434,30000⟩,84356519690240,403800779713⟩
theorem bankK3_ok : P3_7_1.BankOK bankK3 := bank_ok 1400 1946 434 30000 84356519690240 403800779713 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def req_avoid_K2_a2 : Request := ⟨bankK2, 6, 2, 1, 302113, 23⟩
theorem avoid_K2_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 302113 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 46 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK2.shape (Lower6960.HelperSource.cutoffCount bankK2.shape 179720 h 6 - 1), ¬ G ∣ Q :=
  avoiding_of_rect_cover req_avoid_K2_a2 2000 [2325] bankK2_ok rfl (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by dsimp only [req_avoid_K2_a2]; omega)

private def req_avoid_K2_a3 : Request := ⟨bankK2, 6, 3, 1, 386237, 18⟩
theorem avoid_K2_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK2.shape (Lower6960.HelperSource.cutoffCount bankK2.shape 179720 h 6 - 1), ¬ G ∣ Q :=
  avoiding_of_rect_cover req_avoid_K2_a3 2000 [2310, 2325] bankK2_ok rfl (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by dsimp only [req_avoid_K2_a3]; omega)

private def req_avoid_K2_a4 : Request := ⟨bankK2, 6, 4, 1, 514983, 27⟩
theorem avoid_K2_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 27 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK2.shape (Lower6960.HelperSource.cutoffCount bankK2.shape 179720 h 6 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K2_a4 [2298, 2311, 2325] bankK2_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_avoid_K2_a5 : Request := ⟨bankK2, 6, 5, 1, 643729, 3⟩
theorem avoid_K2_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 3 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK2.shape (Lower6960.HelperSource.cutoffCount bankK2.shape 179720 h 6 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K2_a5 [2299, 2315, 2325] bankK2_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_avoid_K2_a6 : Request := ⟨bankK2, 6, 6, 1, 772475, 1⟩
theorem avoid_K2_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK2.shape (Lower6960.HelperSource.cutoffCount bankK2.shape 179720 h 6 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K2_a6 [2325] bankK2_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_avoid_K2_a7 : Request := ⟨bankK2, 6, 7, 1, 901221, 1⟩
theorem avoid_K2_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 7 ≤ jetDegree G) (hw : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK2.shape (Lower6960.HelperSource.cutoffCount bankK2.shape 179720 h 6 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K2_a7 [2325] bankK2_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_avoid_K3_a2 : Request := ⟨bankK3, 20, 2, 1, 303401, 21⟩
theorem avoid_K3_a2 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 303401 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 41 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179720 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_rect_cover req_avoid_K3_a2 4000 [2325] bankK3_ok rfl (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by dsimp only [req_avoid_K3_a2]; omega)

private def req_avoid_K3_a3 : Request := ⟨bankK3, 20, 3, 1, 386237, 37⟩
theorem avoid_K3_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 37 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179720 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K3_a3 [2300, 2318, 2325] bankK3_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_avoid_K3_a4 : Request := ⟨bankK3, 20, 4, 1, 514983, 26⟩
theorem avoid_K3_a4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179720 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K3_a4 [2295, 2298, 2307, 2325] bankK3_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_avoid_K3_a5 : Request := ⟨bankK3, 20, 5, 1, 643729, 12⟩
theorem avoid_K3_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 12 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179720 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K3_a5 [2302, 2325] bankK3_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_avoid_K3_a6 : Request := ⟨bankK3, 20, 6, 1, 772475, 1⟩
theorem avoid_K3_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179720 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K3_a6 [2325] bankK3_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_avoid_K3_a7 : Request := ⟨bankK3, 20, 7, 1, 901221, 1⟩
theorem avoid_K3_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 7 ≤ jetDegree G) (hw : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word bankK3.shape (Lower6960.HelperSource.cutoffCount bankK3.shape 179720 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_avoid_K3_a7 [2325] bankK3_ok rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

/-! ### 4. Mid-Reserve Pair-Avoidance Banks (`reqP4_20`, `reqP5_20`) -/

def reqP4_20 : Request := ⟨Research6969.TransitionBanks.bank146 38831, 20, 4, 2, 514982, 2⟩
def reqP5_20 : Request := ⟨Research6969.TransitionBanks.bank141 27897, 20, 5, 2, 643728, 40⟩

theorem tri_P4_20 : Triangular reqP4_20 2295 2325 := triangular_of_fast _ _ _ (by decide +kernel)
theorem tri_P5_20 : Triangular reqP5_20 2295 2325 := triangular_of_fast _ _ _ (by decide +kernel)

theorem avoiding_P4_20 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : 4 ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : 514982 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : 2 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word reqP4_20.shape (reqP4_20.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word reqP4_20.shape (reqP4_20.top h - 1), ¬ G₂ ∣ Q) :=
  Koala6971.Band2295.PairBanks.avoiding_either reqP4_20
    (Research6969.TransitionBanks.rank146 38831) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) tri_P4_20
    lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hdeg hwt hseed

theorem avoiding_P5_20 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : 5 ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : 643728 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : 40 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word reqP5_20.shape (reqP5_20.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word reqP5_20.shape (reqP5_20.top h - 1), ¬ G₂ ∣ Q) :=
  Koala6971.Band2295.PairBanks.avoiding_either reqP5_20
    (Research6969.TransitionBanks.rank141 27897) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) tri_P5_20
    lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hdeg hwt hseed

end
end Koala6971.Band2295.HelperForbid
