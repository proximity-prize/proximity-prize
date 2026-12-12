import ProximityPrize.SubmissionLower.Band2351_ZPack0556
import ProximityPrize.SubmissionLower.Band2351_ZPack0558
import ProximityPrize.SubmissionLower.Band2351_ZPack0641
import ProximityPrize.SubmissionLower.Band2351_ZPack0642
import ProximityPrize.SubmissionLower.Band2351_ZPoleFast
import ProximityPrize.SubmissionLower.Band2351_ZOpt6972FastCover

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-!
# High-Reserve Pair-Avoidance Banks on `[2371, 2428]` (`Band2351_PairBanks`)

Proves 4 high-reserve `m = 10,000` pair-avoidance banks on `[2371, 2428]` (`A = 179662`):
- **General Non-Affine Pair (`jet = 4, slope = 2, wt = 514570, seed = 2`):**
  - `pairW4`: `bankP4 218000` `(10000, 13900, 3200, 218000)` at `r = 375`
  - `pairD4`: `bankP4 544000` `(10000, 13900, 3200, 544000)` at `r = 522`
- **`PairEdge5` Deep Pair (`bankP5 = (10000, 13850, 3100)`):**
  - `bankWDeep`: `bankP5 158000` at `r = 450`
  - `bankDDeep`: `bankP5 428000` at `r = 580`
-/

namespace Koala6976.Band2351.PairBanks
open B2351
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_mul seedDegree_mul)
open Research6969
open Research6966
open PhysicalWindow (Request Triangular Cover covered)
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

abbrev bankP4 (u : ℕ) : P1_7.Bank :=
  ⟨⟨10000, 13900, 3200, u⟩, 31399029558476800, 1073404255105596⟩

theorem bankP4_ok (u : ℕ) : P3_7_1.BankOK (bankP4 u) :=
  bank_ok 10000 13900 3200 u 31399029558476800 1073404255105596
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankP5 (u : ℕ) : P1_7.Bank :=
  ⟨⟨10000, 13850, 3100, u⟩, 30653846349414400, 1035185050038724⟩

theorem bankP5_ok (u : ℕ) : P3_7_1.BankOK (bankP5 u) :=
  bank_ok 10000 13850 3100 u 30653846349414400 1035185050038724
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def reqW4 : Request := ⟨bankP4 218000, 375, 4, 2, 514570, 2⟩
def reqD4 : Request := ⟨bankP4 544000, 521, 4, 2, 514570, 2⟩

def bankWDeep : P1_7.Bank := bankP5 158000
def bankDDeep : P1_7.Bank := bankP5 428000
abbrev resWDeep : ℕ := 451
abbrev resDDeep : ℕ := 579

def PairEdge5 (a₁ s₁ a₂ s₂ : ℕ) : Prop :=
  (4 ≤ a₁ + a₂ ∧ 50 ≤ s₁ + s₂) ∨
  (5 ≤ a₁ + a₂ ∧ 45 ≤ s₁ + s₂) ∨
  (6 ≤ a₁ + a₂ ∧ 40 ≤ s₁ + s₂) ∨
  (7 ≤ a₁ + a₂ ∧ 21 ≤ s₁ + s₂) ∨
  (8 ≤ a₁ + a₂ ∧ 19 ≤ s₁ + s₂) ∨
  (9 ≤ a₁ + a₂ ∧ 2 ≤ s₁ + s₂)

theorem avoiding_either_cover (req : Request) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 2)
    (hJ : req.shape.J < 131071 - 2428) (hU : req.shape.U < K1.p)
    (hw : _root_.Lower6960.HelperSource.WidthGuard req.bank 179662 2371 req.reserve)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hcov : Cover (Triangular req) 2428 2371 ends)
    {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : req.jet ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : req.weight ≤
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : req.seed ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G₂ ∣ Q) := by
  obtain ⟨a, b, ha, hb, hble, htri⟩ := covered hcov lo hi
  by_contra hboth
  push Not at hboth
  obtain ⟨all₁, all₂⟩ := hboth
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide : req.shape.B * (131071 - h) < req.top h :=
    _root_.Lower6960.HelperSource.width_at_height req.bank 179662 2371 h req.reserve
      lo (hi.trans (by decide)) hres hw
  have hnz : 0 < req.top h := (Nat.zero_le _).trans_lt hwide
  have hpos := PhysicalWindow.triangle_positive req hp ha hb (hJ.trans_le (by omega)) (by omega) htri
  have dg : req.jet ≤ jetDegree (G₁ * G₂) := by
    rw [jetDegree_mul irr₁.ne_zero irr₂.ne_zero]; exact hdeg
  have ds : req.slope ≤ (G₁ * G₂).natDegree := by
    rw [hsl, natDegree_mul irr₁.ne_zero irr₂.ne_zero]; omega
  have du : req.seed ≤ seedDegree (G₁ * G₂) := by
    rw [seedDegree_mul irr₁.ne_zero irr₂.ne_zero]; exact hseed
  have dw : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (M₁.mul M₂).raw := by
    change _ ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (M₁.raw * M₂.raw)
    rw [RawPhysicalDegree.weight_product _ _ M₁.primitive.ne_zero M₂.primitive.ne_zero]
    exact hwt
  exact HelperAvoidance.triangle_contradiction hp hl Crt word req.bank (M₁.mul M₂)
    (mul_ne_zero irr₁.ne_zero irr₂.ne_zero) dg ds dw du
    hr.moment.2 hnz hwide.le hr.nodes hr.moment.1 hpos fun W hW P hP => by
      apply _root_.Lower6960.HelperPrefix.product_power cop
      · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₁ s₁ u₁ hU _ P hP
        rw [RectangularHelperShift.all_axes]; exact all₁
      · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₂ s₂ u₂ hU _ P hP
        rw [RectangularHelperShift.all_axes]; exact all₂

theorem avoiding_W4 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : 4 ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : 514570 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : 2 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word reqW4.shape (reqW4.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word reqW4.shape (reqW4.top h - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_cover reqW4 [2372, 2378, 2395, 2428] (bankP4_ok 218000) rfl (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hdeg hwt hseed

theorem avoiding_D4 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : 4 ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : 514570 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : 2 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word reqD4.shape (reqD4.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word reqD4.shape (reqD4.top h - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_cover reqD4 [2372, 2378, 2395, 2428] (bankP4_ok 544000) rfl (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hdeg hwt hseed

private def reqWD_4 : Request := ⟨bankWDeep, resWDeep, 4, 2, 514570, 50⟩
private def reqWD_5 : Request := ⟨bankWDeep, resWDeep, 5, 2, 643213, 45⟩
private def reqWD_6 : Request := ⟨bankWDeep, resWDeep, 6, 2, 771856, 40⟩
private def reqWD_7 : Request := ⟨bankWDeep, resWDeep, 7, 2, 900499, 21⟩
private def reqWD_8 : Request := ⟨bankWDeep, resWDeep, 8, 2, 1029142, 19⟩
private def reqWD_9 : Request := ⟨bankWDeep, resWDeep, 9, 2, 1157785, 2⟩

private def reqDD_4 : Request := ⟨bankDDeep, resDDeep, 4, 2, 514570, 50⟩
private def reqDD_5 : Request := ⟨bankDDeep, resDDeep, 5, 2, 643213, 45⟩
private def reqDD_6 : Request := ⟨bankDDeep, resDDeep, 6, 2, 771856, 40⟩
private def reqDD_7 : Request := ⟨bankDDeep, resDDeep, 7, 2, 900499, 21⟩
private def reqDD_8 : Request := ⟨bankDDeep, resDDeep, 8, 2, 1029142, 19⟩
private def reqDD_9 : Request := ⟨bankDDeep, resDDeep, 9, 2, 1157785, 2⟩

private theorem pair_wt_le_gen (C : ℕ) (hC : 1 ≤ C) {a₁ a₂ w₁ w₂ k : ℕ}
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hw₁ : a₁ * C - 1 ≤ w₁) (hw₂ : a₂ * C - 1 ≤ w₂)
    (hk : k ≤ a₁ + a₂) : k * C - 2 ≤ w₁ + w₂ := by
  have h1 : 1 ≤ a₁ * C := hC.trans (Nat.le_mul_of_pos_left C ha₁)
  have h2 : 1 ≤ a₂ * C := hC.trans (Nat.le_mul_of_pos_left C ha₂)
  have hm : k * C ≤ a₁ * C + a₂ * C := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right C hk
  omega

private theorem pair_wt_le {a₁ a₂ w₁ w₂ k : ℕ}
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hw₁ : a₁ * 128643 - 1 ≤ w₁) (hw₂ : a₂ * 128643 - 1 ≤ w₂)
    (hk : k ≤ a₁ + a₂) : k * 128643 - 2 ≤ w₁ + w₂ :=
  pair_wt_le_gen 128643 (by decide) ha₁ ha₂ hw₁ hw₂ hk

theorem avoiding_WDeep {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128643 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128643 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 1 ≤ jetDegree G₁) (ha₂ : 1 ≤ jetDegree G₂)
    (hedge : PairEdge5 (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word bankWDeep.shape (_root_.Lower6960.HelperSource.cutoffCount bankWDeep.shape 179662 h resWDeep - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankWDeep.shape (_root_.Lower6960.HelperSource.cutoffCount bankWDeep.shape 179662 h resWDeep - 1), ¬ G₂ ∣ Q) := by
  rcases hedge with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩
  · exact avoiding_either_cover reqWD_4 [2409, 2428] (bankP5_ok 158000) rfl (by decide) (by decide)
      (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWD_5 [2417, 2428] (bankP5_ok 158000) rfl (by decide) (by decide)
      (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWD_6 [2428] (bankP5_ok 158000) rfl (by decide) (by decide)
      (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWD_7 [2371, 2374, 2383, 2409, 2428] (bankP5_ok 158000) rfl (by decide) (by decide)
      (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWD_8 [2410, 2428] (bankP5_ok 158000) rfl (by decide) (by decide)
      (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWD_9 [2384, 2425, 2428] (bankP5_ok 158000) rfl (by decide) (by decide)
      (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs

theorem avoiding_DDeep {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128643 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128643 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 1 ≤ jetDegree G₁) (ha₂ : 1 ≤ jetDegree G₂)
    (hedge : PairEdge5 (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word bankDDeep.shape (_root_.Lower6960.HelperSource.cutoffCount bankDDeep.shape 179662 h resDDeep - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankDDeep.shape (_root_.Lower6960.HelperSource.cutoffCount bankDDeep.shape 179662 h resDDeep - 1), ¬ G₂ ∣ Q) := by
  rcases hedge with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩
  · exact avoiding_either_cover reqDD_4 [2372, 2378, 2396, 2428] (bankP5_ok 428000) rfl (by decide) (by decide)
      (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDD_5 [2410, 2428] (bankP5_ok 428000) rfl (by decide) (by decide)
      (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDD_6 [2428] (bankP5_ok 428000) rfl (by decide) (by decide)
      (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDD_7 [2428] (bankP5_ok 428000) rfl (by decide) (by decide)
      (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDD_8 [2428] (bankP5_ok 428000) rfl (by decide) (by decide)
      (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDD_9 [2428] (bankP5_ok 428000) rfl (by decide) (by decide)
      (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs

end
end Koala6976.Band2351.PairBanks
