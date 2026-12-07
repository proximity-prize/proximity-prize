import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band2316_BankRealAxis
import ProximityPrize.SubmissionLower.Band2316_Helper5
import ProximityPrize.SubmissionLower.Band2316_PairBanks
import ProximityPrize.SubmissionLower.Z6969Pack0556
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Koala6972.Band2316.HelperForbid
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969
open PhysicalWindow
open Koala6972.Band2316.Helper5 (bankAt helperBank helperReserve helperU helperCutoff bankAt_ok helper_bank_ok)
open Koala6972.Band2316.RectSource (avoiding_of_cover)
open Research6966
open scoped Classical

theorem avoiding_of_tri_cover (req : Request) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - 2350) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179711 2316 req.reserve)
    (hcov : Cover (Triangular req) 2350 2316 ends)
    {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350)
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
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179711 2316 h req.reserve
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
    (hJ : req.shape.J < 131071 - 2350) (hU : req.shape.U < K1.p)
    (hsh : short ≤ req.shape.U)
    (hwide : req.shape.B * (131071 - 2316) ≤ req.top 2350)
    (hnz : 0 < req.top 2350)
    (hcov : Cover (Rectangle req short) 2350 2316 ends)
    {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hdeg : req.jet ≤ jetDegree G)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hseed : 2 * req.seed - 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G ∣ Q :=
  avoiding_of_cover hcov lo hi (by omega) (by omega) hJ hwide hnz hsh (by omega) hr hU
    Crt word M irr sl us hdeg (by omega) hwt hseed

theorem shrink_core (k : Fin 5) (u deg wt sd : ℕ) (ends : List ℕ)
    (hu : u ≤ helperU k) (hJ : (bankAt k u).shape.J < 131071 - 2350)
    (hU : (bankAt k u).shape.U < K1.p)
    (hres : 2 * helperReserve k ≤ (bankAt k u).shape.B)
    (hw : Lower6960.HelperSource.WidthGuard (bankAt k u) 179711 2316 (helperReserve k))
    (hcov : Cover (Triangular ⟨bankAt k u, helperReserve k, deg + 1, 2, wt + 128720, sd + 1⟩) 2350 2316 ends)
    {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350)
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
  have hwide := Lower6960.HelperSource.width_at_height (bankAt k u) 179711 2316 h (helperReserve k)
    lo (hi.trans (by decide)) hres hw
  have hcut : (⟨bankAt k u, helperReserve k, deg + 1, 2, wt + 128720, sd + 1⟩ : Request).top h - 1 =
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
    ⟨bankAt k u, helperReserve k, deg + 1, 2, wt + 128720, sd + 1⟩
    hp hl ha hb (hJ.trans_le (by omega)) (by dsimp; omega) htri (bankAt_ok k u) hwide Crt word
  have huniq := Lower6960.Prefix6969KnownHelper.known_unique (bankAt k u) (helperReserve k)
    deg wt sd 128720 hp hl ha hb (hJ.trans_le (by omega)) (bankAt_ok k u) hU hwide htri
    Crt word phys (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hcom)
    jd wd ud (by omega)
  refine ⟨hcom, ?_, ?_⟩
  · simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hnz
  · intro Q₁ Q₂ hQ₁ hQ₂ hcop
    exact huniq Q₁ Q₂ (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hQ₁)
      (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hQ₂) hcop

def forbidCutoff (k : Fin 5) (a : ℕ) : ℕ :=
  match k.val, a with
  | 0, 2 => 51 | 0, 3 => 49 | 0, 4 => 44 | 0, 5 => 34 | 0, 6 => 21 | 0, 7 => 5
  | 1, 2 => 51 | 1, 3 => 51 | 1, 4 => 44 | 1, 5 => 34 | 1, 6 => 21 | 1, 7 => 4
  | 2, 2 => 53 | 2, 3 => 51 | 2, 4 => 44 | 2, 5 => 35 | 2, 6 => 21 | 2, 7 => 4
  | 3, 2 => 55 | 3, 3 => 51 | 3, 4 => 44 | 3, 5 => 34 | 3, 6 => 21 | 3, 7 => 4
  | 4, 2 => 51 | 4, 3 => 49 | 4, 4 => 44 | 4, 5 => 35 | 4, 6 => 22 | 4, 7 => 6
  | _, _ => 57

private def req_forbid_h0_a2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 257441, 26⟩
theorem forbid_h0_a2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h0_a2 1000 [2333, 2350] (helper_bank_ok 0) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h0_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h0_a3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 386162, 25⟩
theorem forbid_h0_a3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 49 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h0_a3 1000 [2337, 2350] (helper_bank_ok 0) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h0_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h0_a4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 514883, 44⟩
theorem forbid_h0_a4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 44 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h0_a4 [2325, 2350] (helper_bank_ok 0) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h0_a5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 643604, 34⟩
theorem forbid_h0_a5 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 34 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h0_a5 [2318, 2330, 2350] (helper_bank_ok 0) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h0_a6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 772325, 21⟩
theorem forbid_h0_a6 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772325 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 21 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h0_a6 [2318, 2329, 2350] (helper_bank_ok 0) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h0_a7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 901046, 5⟩
theorem forbid_h0_a7 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 901046 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 5 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h0_a7 [2323, 2350] (helper_bank_ok 0) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h1_a2 : Request := ⟨helperBank 1, helperReserve 1, 2, 1, 257441, 26⟩
theorem forbid_h1_a2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h1_a2 1200 [2335, 2350] (helper_bank_ok 1) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h1_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h1_a3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 386162, 26⟩
theorem forbid_h1_a3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h1_a3 1200 [2350] (helper_bank_ok 1) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h1_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h1_a4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 514883, 44⟩
theorem forbid_h1_a4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 44 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h1_a4 [2318, 2328, 2350] (helper_bank_ok 1) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h1_a5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 643604, 34⟩
theorem forbid_h1_a5 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 34 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h1_a5 [2317, 2325, 2350] (helper_bank_ok 1) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h1_a6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 772325, 21⟩
theorem forbid_h1_a6 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772325 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 21 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h1_a6 [2323, 2350] (helper_bank_ok 1) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h1_a7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 901046, 4⟩
theorem forbid_h1_a7 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 901046 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 4 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h1_a7 [2324, 2350] (helper_bank_ok 1) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h2_a2 : Request := ⟨helperBank 2, helperReserve 2, 2, 1, 257441, 27⟩
theorem forbid_h2_a2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 53 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h2_a2 1500 [2350] (helper_bank_ok 2) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h2_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h2_a3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 386162, 26⟩
theorem forbid_h2_a3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h2_a3 1500 [2350] (helper_bank_ok 2) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h2_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h2_a4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 514883, 44⟩
theorem forbid_h2_a4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 44 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h2_a4 [2317, 2324, 2347, 2350] (helper_bank_ok 2) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h2_a5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 643604, 35⟩
theorem forbid_h2_a5 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h2_a5 [2327, 2350] (helper_bank_ok 2) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h2_a6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 772325, 21⟩
theorem forbid_h2_a6 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772325 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 21 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h2_a6 [2318, 2328, 2350] (helper_bank_ok 2) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h2_a7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 901046, 4⟩
theorem forbid_h2_a7 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 901046 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 4 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h2_a7 [2318, 2328, 2350] (helper_bank_ok 2) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h3_a2 : Request := ⟨helperBank 3, helperReserve 3, 2, 1, 257441, 28⟩
theorem forbid_h3_a2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 55 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h3_a2 3000 [2350] (helper_bank_ok 3) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h3_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h3_a3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 386162, 51⟩
theorem forbid_h3_a3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h3_a3 [2317, 2323, 2342, 2350] (helper_bank_ok 3) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h3_a4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 514883, 44⟩
theorem forbid_h3_a4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 44 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h3_a4 [2323, 2347, 2350] (helper_bank_ok 3) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h3_a5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 643604, 34⟩
theorem forbid_h3_a5 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 34 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h3_a5 [2321, 2339, 2350] (helper_bank_ok 3) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h3_a6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 772325, 21⟩
theorem forbid_h3_a6 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772325 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 21 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h3_a6 [2324, 2350] (helper_bank_ok 3) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h3_a7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 901046, 4⟩
theorem forbid_h3_a7 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 901046 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 4 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h3_a7 [2323, 2348, 2350] (helper_bank_ok 3) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h4_a2 : Request := ⟨helperBank 4, helperReserve 4, 2, 1, 257441, 26⟩
theorem forbid_h4_a2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 2 ≤ jetDegree G) (hw : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 51 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h4_a2 7000 [2318, 2327, 2350] (helper_bank_ok 4) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h4_a2]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h4_a3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 386162, 25⟩
theorem forbid_h4_a3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 49 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_rect_cover req_forbid_h4_a3 7000 [2322, 2343, 2350] (helper_bank_ok 4) rfl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw (by dsimp only [req_forbid_h4_a3]; omega)
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h4_a4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 514883, 44⟩
theorem forbid_h4_a4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 44 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h4_a4 [2317, 2323, 2341, 2350] (helper_bank_ok 4) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h4_a5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 643604, 35⟩
theorem forbid_h4_a5 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 5 ≤ jetDegree G) (hw : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h4_a5 [2323, 2346, 2350] (helper_bank_ok 4) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h4_a6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 772325, 22⟩
theorem forbid_h4_a6 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 6 ≤ jetDegree G) (hw : 772325 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 22 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h4_a6 [2321, 2338, 2350] (helper_bank_ok 4) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

private def req_forbid_h4_a7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 901046, 6⟩
theorem forbid_h4_a7 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (hd : 7 ≤ jetDegree G) (hw : 901046 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) : False := by
  obtain ⟨Q, hQ, hnd⟩ := avoiding_of_tri_cover req_forbid_h4_a7 [2323, 2346, 2350] (helper_bank_ok 4) rfl
    (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M com.1 com.2.1 com.2.2.1 hd hw hs
  exact hnd (com.2.2.2 Q hQ)

theorem forbid_helper {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (k : Fin 5)
    (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (hd2 : 2 ≤ jetDegree G) (hd7 : jetDegree G ≤ 7)
    (hw : jetDegree G * 128721 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw) :
    seedDegree G < forbidCutoff k (jetDegree G) := by
  by_contra hge
  push Not at hge
  have ha : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨ jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
  rcases ha with ha | ha | ha | ha | ha | ha <;>
    (fin_cases k <;> simp only [forbidCutoff, ha] at hge hw)
  · exact forbid_h0_a2 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h1_a2 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h2_a2 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h3_a2 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h4_a2 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h0_a3 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h1_a3 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h2_a3 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h3_a3 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h4_a3 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h0_a4 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h1_a4 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h2_a4 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h3_a4 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h4_a4 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h0_a5 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h1_a5 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h2_a5 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h3_a5 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h4_a5 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h0_a6 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h1_a6 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h2_a6 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h3_a6 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h4_a6 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h0_a7 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h1_a7 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h2_a7 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h3_a7 lo hi Crt word phys com (by omega) hw hge
  · exact forbid_h4_a7 lo hi Crt word phys com (by omega) hw hge

theorem shr_t1_0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 5316).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 5316).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 5316).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 5316).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 5316 2 257441 1 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_t1_1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 6412).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 6412).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 6412).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 6412).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 6412 2 257441 1 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_t1_2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 8457).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 8457).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 8457).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 8457).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 8457 2 257441 1 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_t1_3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 15797).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 15797).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 15797).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 15797).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 15797 2 257441 1 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_t1_4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 36650).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 36650).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 36650).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 36650).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 36650 2 257441 1 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s25_0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3791).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3791).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 3791).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3791).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3791 2 257441 25 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s25_1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4536).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4536).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 4536).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4536).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4536 2 257441 25 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s25_2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6008).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6008).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 6008).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6008).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6008 2 257441 25 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s25_3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11178).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11178).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 11178).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11178).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11178 2 257441 25 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a2s25_4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 26311).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 26311).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 26311).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 26311).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 26311 2 257441 25 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s1_0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 4826).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 4826).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 4826).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 4826).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 4826 3 386162 1 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s1_1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 5795).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 5795).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 5795).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 5795).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 5795 3 386162 1 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s1_2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 7655).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 7655).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 7655).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 7655).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 7655 3 386162 1 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s1_3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 14279).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 14279).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 14279).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 14279).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 14279 3 386162 1 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s1_4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 33284).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 33284).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 33284).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 33284).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 33284 3 386162 1 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s9_0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 9 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 4373).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 4373).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 4373).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 4373).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 4373 3 386162 9 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s9_1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 9 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 5241).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 5241).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 5241).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 5241).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 5241 3 386162 9 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s9_2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 9 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6930).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6930).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 6930).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6930).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6930 3 386162 9 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s9_3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 9 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 12914).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 12914).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 12914).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 12914).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 12914 3 386162 9 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s9_4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 9 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 30213).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 30213).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 30213).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 30213).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 30213 3 386162 9 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s15_0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 15 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 4049).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 4049).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 4049).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 4049).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 4049 3 386162 15 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s15_1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 15 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4844).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4844).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 4844).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4844).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4844 3 386162 15 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s15_2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 15 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6411).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6411).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 6411).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6411).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6411 3 386162 15 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s15_3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 15 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11938).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11938).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 11938).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11938).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11938 3 386162 15 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_a3s15_4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 15 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 28016).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 28016).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 28016).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 28016).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 28016 3 386162 15 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_0_a2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3996 2 257441 25 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_0_a3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 16 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3996 3 386162 16 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_0_a4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3996 4 514883 10 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_0_a5 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 8 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3996 5 643604 8 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_0_a6 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772325 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 5 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3996 6 772325 5 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_0_a7 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901046 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 0 3996).shape (helperCutoff 0 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 0 3996 7 901046 1 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_1_a2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4780 2 257441 25 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_1_a3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 16 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4780 3 386162 16 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_1_a4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4780 4 514883 10 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_1_a5 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 8 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4780 5 643604 8 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_1_a6 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772325 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 5 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4780 6 772325 5 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_1_a7 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 1).shape (helperCutoff 1 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901046 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 1 4780).shape (helperCutoff 1 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 1 4780 7 901046 1 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_2_a2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6328 2 257441 25 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_2_a3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 16 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6328 3 386162 16 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_2_a4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6328 4 514883 10 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_2_a5 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 8 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6328 5 643604 8 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_2_a6 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772325 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 5 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6328 6 772325 5 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_2_a7 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 2).shape (helperCutoff 2 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901046 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 2 6328).shape (helperCutoff 2 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 2 6328 7 901046 1 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_3_a2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11780 2 257441 25 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_3_a3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 16 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11780 3 386162 16 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_3_a4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11780 4 514883 10 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_3_a5 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 8 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11780 5 643604 8 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_3_a6 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772325 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 5 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11780 6 772325 5 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_3_a7 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 3).shape (helperCutoff 3 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901046 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 3 11780).shape (helperCutoff 3 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 3 11780 7 901046 1 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_4_a2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 2 ≤ jetDegree G) (wd : 257441 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 27660 2 257441 25 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_4_a3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 16 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 27660 3 386162 16 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_4_a4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 4 ≤ jetDegree G) (wd : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 10 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 27660 4 514883 10 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_4_a5 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 8 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 27660 5 643604 8 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_4_a6 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772325 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 5 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 27660 6 772325 5 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_hvy_4_a7 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank 4).shape (helperCutoff 4 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901046 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt 4 27660).shape (helperCutoff 4 h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) :=
  shrink_core 4 27660 7 901046 1 [2350] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

end
end Koala6972.Band2316.HelperForbid
