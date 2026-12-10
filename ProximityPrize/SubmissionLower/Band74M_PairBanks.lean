import ProximityPrize.SubmissionLower.Z6969Pack0556_74
import ProximityPrize.SubmissionLower.Z6969Pack0558_74
import ProximityPrize.SubmissionLower.Z6969Pack0641_74
import ProximityPrize.SubmissionLower.Z6969Pack0642_74
import ProximityPrize.SubmissionLower.Z6969PoleFast_74

namespace Band74M

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-!
# High-Reserve Pair-Avoidance Banks (`Band74M_PairBanks`, bridge band [2277, 2290])

- `w4`, `d4`: `(22000, 30536, 6776, 525337)` at `r = 836`
- `wd`, `dd`: `(22000, 30536, 6776, 409837)` at `r = 1012`
-/

namespace Koala6974.Band74M.PairBanks
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_mul seedDegree_mul)
open Research6969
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

abbrev bankR_22000_30536_6776 (u : ℕ) : P1_7.Bank := ⟨⟨22000,30536,6776,u⟩,324719306886610944,24288890115541889⟩
theorem bankR_22000_30536_6776_ok (u : ℕ) : P3_7_1.BankOK (bankR_22000_30536_6776 u) :=
  bank_ok 22000 30536 6776 u 324719306886610944 24288890115541889 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def reqW4 : PhysicalWindow.Request := ⟨bankR_22000_30536_6776 525337, 836, 4, 2, 515122, 2⟩
def reqD4 : PhysicalWindow.Request := ⟨bankR_22000_30536_6776 525337, 836, 4, 2, 515122, 2⟩

theorem tri_W4 : PhysicalWindow.Cover (PhysicalWindow.Triangular reqW4) 2290 2277 [2277, 2280, 2289, 2290] :=
  PhysicalWindow.Compact.triangleCover (by decide +kernel)

theorem tri_D4 : PhysicalWindow.Cover (PhysicalWindow.Triangular reqD4) 2290 2277 [2277, 2280, 2289, 2290] :=
  PhysicalWindow.Compact.triangleCover (by decide +kernel)

theorem avoiding_either (req : PhysicalWindow.Request)
    (hr : P3_7_1.BankOK req.bank)
    (hsl : req.slope = 2)
    (hJ : req.shape.J < 131071 - 2290)
    (hU : req.shape.U < K1.p)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179691 2277 req.reserve)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (htri : PhysicalWindow.Triangular req 2277 2290)
    {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet}
    (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂)
    (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree)
    (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : req.jet ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : req.seed ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G₂ ∣ Q) := by
  by_contra hboth
  push Not at hboth
  obtain ⟨all₁, all₂⟩ := hboth
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide : req.shape.B * (131071 - h) < req.top h :=
    Lower6960.HelperSource.width_at_height req.bank 179691 2277 h req.reserve
      lo (hi.trans (by decide)) hres hw
  have hnz : 0 < req.top h := (Nat.zero_le _).trans_lt hwide
  have hpos := PhysicalWindow.triangle_positive req hp lo hi hJ (by omega) htri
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
      apply Lower6960.HelperPrefix.product_power cop
      · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₁ s₁ u₁ hU _ P hP
        rw [RectangularHelperShift.all_axes]; exact all₁
      · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₂ s₂ u₂ hU _ P hP
        rw [RectangularHelperShift.all_axes]; exact all₂

theorem avoiding_either_cover (req : PhysicalWindow.Request) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank)
    (hsl : req.slope = 2)
    (hJ : req.shape.J < 131071 - 2290)
    (hU : req.shape.U < K1.p)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179691 2277 req.reserve)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hcov : PhysicalWindow.Cover (PhysicalWindow.Triangular req) 2290 2277 ends)
    {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet}
    (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂)
    (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree)
    (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : req.jet ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : req.seed ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G₂ ∣ Q) := by
  obtain ⟨a, b, ha, hb, hble, htri⟩ := PhysicalWindow.covered hcov lo hi
  by_contra hboth
  push Not at hboth
  obtain ⟨all₁, all₂⟩ := hboth
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide : req.shape.B * (131071 - h) < req.top h :=
    Lower6960.HelperSource.width_at_height req.bank 179691 2277 h req.reserve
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
      apply Lower6960.HelperPrefix.product_power cop
      · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₁ s₁ u₁ hU _ P hP
        rw [RectangularHelperShift.all_axes]; exact all₁
      · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₂ s₂ u₂ hU _ P hP
        rw [RectangularHelperShift.all_axes]; exact all₂

open PhysicalWindow PhysicalWindow.Compact

def bankWDeep : P1_7.Bank := bankR_22000_30536_6776 409837
def bankDDeep : P1_7.Bank := bankR_22000_30536_6776 409837
abbrev resWDeep : ℕ := 1012
abbrev resDDeep : ℕ := 1012

def PairEdge5 (a₁ s₁ a₂ s₂ : ℕ) : Prop :=
  (4 ≤ a₁ + a₂ ∧ 50 ≤ s₁ + s₂) ∨
  (5 ≤ a₁ + a₂ ∧ 45 ≤ s₁ + s₂) ∨
  (6 ≤ a₁ + a₂ ∧ 40 ≤ s₁ + s₂) ∨
  (7 ≤ a₁ + a₂ ∧ 21 ≤ s₁ + s₂) ∨
  (8 ≤ a₁ + a₂ ∧ 19 ≤ s₁ + s₂) ∨
  (9 ≤ a₁ + a₂ ∧ 2 ≤ s₁ + s₂)

private def reqWD_4 : Request := ⟨bankWDeep, resWDeep, 4, 2, 515122, 50⟩
private def reqWD_5 : Request := ⟨bankWDeep, resWDeep, 5, 2, 643903, 45⟩
private def reqWD_6 : Request := ⟨bankWDeep, resWDeep, 6, 2, 772684, 40⟩
private def reqWD_7 : Request := ⟨bankWDeep, resWDeep, 7, 2, 901465, 21⟩
private def reqWD_8 : Request := ⟨bankWDeep, resWDeep, 8, 2, 1030246, 19⟩
private def reqWD_9 : Request := ⟨bankWDeep, resWDeep, 9, 2, 1159027, 2⟩

private def reqDD_4 : Request := ⟨bankDDeep, resDDeep, 4, 2, 515122, 50⟩
private def reqDD_5 : Request := ⟨bankDDeep, resDDeep, 5, 2, 643903, 45⟩
private def reqDD_6 : Request := ⟨bankDDeep, resDDeep, 6, 2, 772684, 40⟩
private def reqDD_7 : Request := ⟨bankDDeep, resDDeep, 7, 2, 901465, 21⟩
private def reqDD_8 : Request := ⟨bankDDeep, resDDeep, 8, 2, 1030246, 19⟩
private def reqDD_9 : Request := ⟨bankDDeep, resDDeep, 9, 2, 1159027, 2⟩

theorem avoiding_W4 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : 4 ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : 515122 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : 2 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word reqW4.shape (reqW4.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word reqW4.shape (reqW4.top h - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_cover reqW4 [2277, 2280, 2289, 2290] (bankR_22000_30536_6776_ok 525337) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) tri_W4
    lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hdeg hwt hseed

theorem avoiding_D4 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : 4 ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : 515122 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : 2 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word reqD4.shape (reqD4.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word reqD4.shape (reqD4.top h - 1), ¬ G₂ ∣ Q) :=
  avoiding_either_cover reqD4 [2277, 2280, 2289, 2290] (bankR_22000_30536_6776_ok 525337) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) tri_D4
    lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hdeg hwt hseed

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
    (hw₁ : a₁ * 128781 - 1 ≤ w₁) (hw₂ : a₂ * 128781 - 1 ≤ w₂)
    (hk : k ≤ a₁ + a₂) : k * 128781 - 2 ≤ w₁ + w₂ :=
  pair_wt_le_gen 128781 (by decide) ha₁ ha₂ hw₁ hw₂ hk

theorem avoiding_WDeep {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128781 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128781 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 1 ≤ jetDegree G₁) (ha₂ : 1 ≤ jetDegree G₂)
    (hedge : PairEdge5 (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word bankWDeep.shape (Lower6960.HelperSource.cutoffCount bankWDeep.shape 179691 h resWDeep - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankWDeep.shape (Lower6960.HelperSource.cutoffCount bankWDeep.shape 179691 h resWDeep - 1), ¬ G₂ ∣ Q) := by
  rcases hedge with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩
  · exact avoiding_either_cover reqWD_4 [2287, 2290] (bankR_22000_30536_6776_ok 409837) rfl (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWD_5 [2290] (bankR_22000_30536_6776_ok 409837) rfl (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWD_6 [2290] (bankR_22000_30536_6776_ok 409837) rfl (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWD_7 [2277, 2280, 2289, 2290] (bankR_22000_30536_6776_ok 409837) rfl (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWD_8 [2290] (bankR_22000_30536_6776_ok 409837) rfl (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWD_9 [2290] (bankR_22000_30536_6776_ok 409837) rfl (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs

theorem avoiding_DDeep {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128781 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128781 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 1 ≤ jetDegree G₁) (ha₂ : 1 ≤ jetDegree G₂)
    (hedge : PairEdge5 (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word bankDDeep.shape (Lower6960.HelperSource.cutoffCount bankDDeep.shape 179691 h resDDeep - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankDDeep.shape (Lower6960.HelperSource.cutoffCount bankDDeep.shape 179691 h resDDeep - 1), ¬ G₂ ∣ Q) := by
  rcases hedge with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩
  · exact avoiding_either_cover reqDD_4 [2287, 2290] (bankR_22000_30536_6776_ok 409837) rfl (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDD_5 [2290] (bankR_22000_30536_6776_ok 409837) rfl (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDD_6 [2290] (bankR_22000_30536_6776_ok 409837) rfl (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDD_7 [2277, 2280, 2289, 2290] (bankR_22000_30536_6776_ok 409837) rfl (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDD_8 [2290] (bankR_22000_30536_6776_ok 409837) rfl (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDD_9 [2290] (bankR_22000_30536_6776_ok 409837) rfl (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide)
      (triangleCover (by decide +kernel)) lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂
      hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs

end
end Koala6974.Band74M.PairBanks

end Band74M
