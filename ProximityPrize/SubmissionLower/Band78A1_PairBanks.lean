import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band78A1_Banks
import ProximityPrize.SubmissionLower.Z6969Pack0642

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace Koala6978.Band78A1.PairBanks
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_mul seedDegree_mul)
open Research6969 Research6966
open PhysicalWindow PhysicalWindow.Compact
open Koala6978.Band78A1.Banks
open scoped Classical

theorem avoiding_either_cover (req : Request) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 2)
    (hJ : req.shape.J < 131071 - 2511) (hU : req.shape.U < K1.p)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179613 2368 req.reserve)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hcov : Cover (Triangular req) 2511 2368 ends)
    {h : ℕ} (lo : 2368 ≤ h) (hi : h ≤ 2511)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : req.jet ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : req.seed ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G₂ ∣ Q) := by
  obtain ⟨a, b, ha, hb, _, htri⟩ := covered hcov lo hi
  by_contra hboth
  push Not at hboth
  obtain ⟨all₁, all₂⟩ := hboth
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide : req.shape.B * (131071 - h) < req.top h :=
    Lower6960.HelperSource.width_at_height req.bank 179613 2368 h req.reserve lo (by omega) hres hw
  have hnz : 0 < req.top h := (Nat.zero_le _).trans_lt hwide
  have hpos := triangle_positive req hp ha hb (hJ.trans_le (by omega)) (by omega) htri
  have dg : req.jet ≤ jetDegree (G₁ * G₂) := by rw [jetDegree_mul irr₁.ne_zero irr₂.ne_zero]; exact hdeg
  have ds : req.slope ≤ (G₁ * G₂).natDegree := by rw [hsl, natDegree_mul irr₁.ne_zero irr₂.ne_zero]; omega
  have du : req.seed ≤ seedDegree (G₁ * G₂) := by rw [seedDegree_mul irr₁.ne_zero irr₂.ne_zero]; exact hseed
  have dw : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (M₁.mul M₂).raw := by
    change _ ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (M₁.raw * M₂.raw)
    rw [RawPhysicalDegree.weight_product _ _ M₁.primitive.ne_zero M₂.primitive.ne_zero]; exact hwt
  exact HelperAvoidance.triangle_contradiction hp hl Crt word req.bank (M₁.mul M₂)
    (mul_ne_zero irr₁.ne_zero irr₂.ne_zero) dg ds dw du hr.moment.2 hnz hwide.le hr.nodes hr.moment.1 hpos
    fun W hW P hP => by
      apply Lower6960.HelperPrefix.product_power cop
      · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₁ s₁ u₁ hU _ P hP
        rw [RectangularHelperShift.all_axes]; exact all₁
      · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₂ s₂ u₂ hU _ P hP
        rw [RectangularHelperShift.all_axes]; exact all₂

abbrev bankS_6800_9480_2086 (u : ℕ) : P1_7.Bank := ⟨⟨6800, 9480, 2086, u⟩, 9564204231819264, 224290280194115⟩
theorem bankS_6800_9480_2086_ok (u : ℕ) : P3_7_1.BankOK (bankS_6800_9480_2086 u) := bank_ok_fast 6800 9480 2086 u 9564204231819264 224290280194115 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def bankWDeep : P1_7.Bank := bankS_6800_9480_2086 135000
abbrev resWDeep : ℕ := 211
def PairEdge5 (a₁ s₁ a₂ s₂ : ℕ) : Prop :=
  (4 ≤ a₁ + a₂ ∧ 20 ≤ s₁ + s₂) ∨ (5 ≤ a₁ + a₂ ∧ 17 ≤ s₁ + s₂) ∨ (6 ≤ a₁ + a₂ ∧ 14 ≤ s₁ + s₂) ∨
  (7 ≤ a₁ + a₂ ∧ 12 ≤ s₁ + s₂) ∨ (8 ≤ a₁ + a₂ ∧ 10 ≤ s₁ + s₂) ∨ (9 ≤ a₁ + a₂ ∧ 2 ≤ s₁ + s₂)

private def reqWB_4 : Request := ⟨bankWDeep, resWDeep, 4, 2, 514238, 20⟩
private theorem covWB_4 : Cover (Triangular reqWB_4) 2511 2368 [2370, 2380, 2411, 2511] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqWB_5 : Request := ⟨bankWDeep, resWDeep, 5, 2, 642798, 17⟩
private theorem covWB_5 : Cover (Triangular reqWB_5) 2511 2368 [2407, 2511] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqWB_6 : Request := ⟨bankWDeep, resWDeep, 6, 2, 771358, 14⟩
private theorem covWB_6 : Cover (Triangular reqWB_6) 2511 2368 [2448, 2511] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqWB_7 : Request := ⟨bankWDeep, resWDeep, 7, 2, 899918, 12⟩
private theorem covWB_7 : Cover (Triangular reqWB_7) 2511 2368 [2499, 2511] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqWB_8 : Request := ⟨bankWDeep, resWDeep, 8, 2, 1028478, 10⟩
private theorem covWB_8 : Cover (Triangular reqWB_8) 2511 2368 [2511] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqWB_9 : Request := ⟨bankWDeep, resWDeep, 9, 2, 1157038, 2⟩
private theorem covWB_9 : Cover (Triangular reqWB_9) 2511 2368 [2511] := Opt6972FastCover.triangleCover (by decide +kernel)
abbrev bankS_6800_9477_2086 (u : ℕ) : P1_7.Bank := ⟨⟨6800, 9477, 2086, u⟩, 9564204231819264, 224061787025592⟩
theorem bankS_6800_9477_2086_ok (u : ℕ) : P3_7_1.BankOK (bankS_6800_9477_2086 u) := bank_ok_fast 6800 9477 2086 u 9564204231819264 224061787025592 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def bankDDeep : P1_7.Bank := bankS_6800_9477_2086 122600
abbrev resDDeep : ℕ := 270
def PairEdge5D (a₁ s₁ a₂ s₂ : ℕ) : Prop :=
  (4 ≤ a₁ + a₂ ∧ 57 ≤ s₁ + s₂) ∨ (5 ≤ a₁ + a₂ ∧ 49 ≤ s₁ + s₂) ∨ (6 ≤ a₁ + a₂ ∧ 42 ≤ s₁ + s₂) ∨
  (7 ≤ a₁ + a₂ ∧ 35 ≤ s₁ + s₂) ∨ (8 ≤ a₁ + a₂ ∧ 28 ≤ s₁ + s₂) ∨ (9 ≤ a₁ + a₂ ∧ 22 ≤ s₁ + s₂)

private def reqDB_4 : Request := ⟨bankDDeep, resDDeep, 4, 2, 514238, 57⟩
private theorem covDB_4 : Cover (Triangular reqDB_4) 2511 2368 [2374, 2396, 2467, 2511] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqDB_5 : Request := ⟨bankDDeep, resDDeep, 5, 2, 642798, 49⟩
private theorem covDB_5 : Cover (Triangular reqDB_5) 2511 2368 [2370, 2379, 2408, 2501, 2511] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqDB_6 : Request := ⟨bankDDeep, resDDeep, 6, 2, 771358, 42⟩
private theorem covDB_6 : Cover (Triangular reqDB_6) 2511 2368 [2375, 2401, 2484, 2511] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqDB_7 : Request := ⟨bankDDeep, resDDeep, 7, 2, 899918, 35⟩
private theorem covDB_7 : Cover (Triangular reqDB_7) 2511 2368 [2386, 2447, 2511] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqDB_8 : Request := ⟨bankDDeep, resDDeep, 8, 2, 1028478, 28⟩
private theorem covDB_8 : Cover (Triangular reqDB_8) 2511 2368 [2401, 2511] := Opt6972FastCover.triangleCover (by decide +kernel)
private def reqDB_9 : Request := ⟨bankDDeep, resDDeep, 9, 2, 1157038, 22⟩
private theorem covDB_9 : Cover (Triangular reqDB_9) 2511 2368 [2427, 2511] := Opt6972FastCover.triangleCover (by decide +kernel)
private theorem pair_wt_le_gen (C : ℕ) (hC : 1 ≤ C) {a₁ a₂ w₁ w₂ k : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hw₁ : a₁ * C - 1 ≤ w₁) (hw₂ : a₂ * C - 1 ≤ w₂) (hk : k ≤ a₁ + a₂) :
    k * C - 2 ≤ w₁ + w₂ := by
  have h1 : 1 ≤ a₁ * C := hC.trans (Nat.le_mul_of_pos_left C ha₁)
  have h2 : 1 ≤ a₂ * C := hC.trans (Nat.le_mul_of_pos_left C ha₂)
  have hm : k * C ≤ a₁ * C + a₂ * C := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right C hk
  omega

private theorem pair_wt_le {a₁ a₂ w₁ w₂ k : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hw₁ : a₁ * 128560 - 1 ≤ w₁) (hw₂ : a₂ * 128560 - 1 ≤ w₂) (hk : k ≤ a₁ + a₂) :
    k * 128560 - 2 ≤ w₁ + w₂ :=
  pair_wt_le_gen 128560 (by decide) ha₁ ha₂ hw₁ hw₂ hk

theorem avoiding_WDeep {h : ℕ} (lo : 2368 ≤ h) (hi : h ≤ 2511)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128560 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128560 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 1 ≤ jetDegree G₁) (ha₂ : 1 ≤ jetDegree G₂)
    (hedge : PairEdge5 (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word bankWDeep.shape (Lower6960.HelperSource.cutoffCount bankWDeep.shape 179613 h resWDeep - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankWDeep.shape (Lower6960.HelperSource.cutoffCount bankWDeep.shape 179613 h resWDeep - 1), ¬ G₂ ∣ Q) := by
  rcases hedge with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩
  · exact avoiding_either_cover reqWB_4 _ (bankS_6800_9480_2086_ok 135000) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_4 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWB_5 _ (bankS_6800_9480_2086_ok 135000) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_5 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWB_6 _ (bankS_6800_9480_2086_ok 135000) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWB_7 _ (bankS_6800_9480_2086_ok 135000) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWB_8 _ (bankS_6800_9480_2086_ok 135000) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWB_9 _ (bankS_6800_9480_2086_ok 135000) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs

theorem avoiding_DDeep {h : ℕ} (lo : 2368 ≤ h) (hi : h ≤ 2511)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128560 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128560 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 1 ≤ jetDegree G₁) (ha₂ : 1 ≤ jetDegree G₂)
    (hedge : PairEdge5D (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word bankDDeep.shape (Lower6960.HelperSource.cutoffCount bankDDeep.shape 179613 h resDDeep - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankDDeep.shape (Lower6960.HelperSource.cutoffCount bankDDeep.shape 179613 h resDDeep - 1), ¬ G₂ ∣ Q) := by
  rcases hedge with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩
  · exact avoiding_either_cover reqDB_4 _ (bankS_6800_9477_2086_ok 122600) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_4 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDB_5 _ (bankS_6800_9477_2086_ok 122600) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_5 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDB_6 _ (bankS_6800_9477_2086_ok 122600) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDB_7 _ (bankS_6800_9477_2086_ok 122600) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDB_8 _ (bankS_6800_9477_2086_ok 122600) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDB_9 _ (bankS_6800_9477_2086_ok 122600) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs

end
end Koala6978.Band78A1.PairBanks
