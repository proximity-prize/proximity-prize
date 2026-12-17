import ProximityPrize.SubmissionLower.Oct86Cover
import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band78A1_Banks
import ProximityPrize.SubmissionLower.Z6969Pack0642

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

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

theorem avoiding_either_cover (req : Request) (x y:ℕ) (xy:x≤y) (yu:y≤req.shape.U) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 2)
    (hJ : req.shape.J < 131071 - 2703) (hU : req.shape.U < K1.p)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179497 2401 req.reserve)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hcov : Cover (Oct86.Check req x y) 2703 2401 ends)
    {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 2703)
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
    Lower6960.HelperSource.width_at_height req.bank 179497 2401 h req.reserve lo (by omega) hres hw
  have hnz : 0 < req.top h := (Nat.zero_le _).trans_lt hwide
  have hpos := Oct86.positive req x y hp ha hb (hJ.trans_le (by omega)) (by omega) htri
  have dg : req.jet ≤ jetDegree (G₁ * G₂) := by rw [jetDegree_mul irr₁.ne_zero irr₂.ne_zero]; exact hdeg
  have ds : req.slope ≤ (G₁ * G₂).natDegree := by rw [hsl, natDegree_mul irr₁.ne_zero irr₂.ne_zero]; omega
  have du : req.seed ≤ seedDegree (G₁ * G₂) := by rw [seedDegree_mul irr₁.ne_zero irr₂.ne_zero]; exact hseed
  have dw : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (M₁.mul M₂).raw := by
    change _ ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (M₁.raw * M₂.raw)
    rw [RawPhysicalDegree.weight_product _ _ M₁.primitive.ne_zero M₂.primitive.ne_zero]; exact hwt
  apply Oct86.contradiction req x y xy yu hp hl Crt word (M₁.mul M₂)
    (mul_ne_zero irr₁.ne_zero irr₂.ne_zero) du dg ds dw hr.moment.2 hnz hwide.le hr.nodes.le hr.moment.1 hpos
  intro i W hW P hP
  apply Lower6960.HelperPrefix.product_power cop
  · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₁ s₁ u₁ hU _ P hP
    exact fun Q mem => all₁ _ (KoalaRect.rectEvaluated_le Crt word _ _ _ mem)
  · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₂ s₂ u₂ hU _ P hP
    exact fun Q mem => all₂ _ (KoalaRect.rectEvaluated_le Crt word _ _ _ mem)

abbrev bankS_11869_16495_3645 (u : ℕ) : P1_7.Bank := ⟨⟨11869, 16495, 3645, u⟩, 50886089656238080, 2061843628002373⟩
theorem bankS_11869_16495_3645_ok (u : ℕ) : P3_7_1.BankOK (bankS_11869_16495_3645 u) := bank_ok_fast 11869 16495 3645 u 50886089656238080 2061843628002373 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def bankWDeep : P1_7.Bank := bankS_11869_16495_3645 332290
abbrev resWDeep : ℕ := 237
def PairEdge5 (a₁ s₁ a₂ s₂ : ℕ) : Prop :=
  (4 ≤ a₁ + a₂ ∧ 20 ≤ s₁ + s₂) ∨ (5 ≤ a₁ + a₂ ∧ 17 ≤ s₁ + s₂) ∨ (6 ≤ a₁ + a₂ ∧ 14 ≤ s₁ + s₂) ∨
  (7 ≤ a₁ + a₂ ∧ 12 ≤ s₁ + s₂) ∨ (8 ≤ a₁ + a₂ ∧ 10 ≤ s₁ + s₂) ∨ (9 ≤ a₁ + a₂ ∧ 2 ≤ s₁ + s₂)

private def reqWB_4 : Request := ⟨bankWDeep, resWDeep, 4, 2, 513470, 20⟩
private theorem covWB_4 : Cover (Oct86.Check reqWB_4 235511 235511) 2703 2401 [2401, 2405, 2420, 2478, 2701, 2703] := Oct86.cover (by decide +kernel)
private def reqWB_5 : Request := ⟨bankWDeep, resWDeep, 5, 2, 641838, 17⟩
private theorem covWB_5 : Cover (Oct86.Check reqWB_5 234012 236579) 2703 2401 [2459, 2691, 2703] := Oct86.cover (by decide +kernel)
private def reqWB_6 : Request := ⟨bankWDeep, resWDeep, 6, 2, 770206, 14⟩
private theorem covWB_6 : Cover (Oct86.Check reqWB_6 235158 235158) 2703 2401 [2523, 2703] := Oct86.cover (by decide +kernel)
private def reqWB_7 : Request := ⟨bankWDeep, resWDeep, 7, 2, 898574, 12⟩
private theorem covWB_7 : Cover (Oct86.Check reqWB_7 235085 235085) 2703 2401 [2596, 2703] := Oct86.cover (by decide +kernel)
private def reqWB_8 : Request := ⟨bankWDeep, resWDeep, 8, 2, 1026942, 10⟩
private theorem covWB_8 : Cover (Oct86.Check reqWB_8 235035 235035) 2703 2401 [2675, 2703] := Oct86.cover (by decide +kernel)
private def reqWB_9 : Request := ⟨bankWDeep, resWDeep, 9, 2, 1155310, 2⟩
private theorem covWB_9 : Cover (Oct86.Check reqWB_9 234967 234967) 2703 2401 [2703] := Oct86.cover (by decide +kernel)
abbrev bankS_9741_13532_3016 (u : ℕ) : P1_7.Bank := ⟨⟨9741, 13532, 3016, u⟩, 28307140039671808, 940243487464708⟩
theorem bankS_9741_13532_3016_ok (u : ℕ) : P3_7_1.BankOK (bankS_9741_13532_3016 u) := bank_ok_fast 9741 13532 3016 u 28307140039671808 940243487464708 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def bankDDeep : P1_7.Bank := bankS_9741_13532_3016 169822
abbrev resDDeep : ℕ := 218
def PairEdge5D (a₁ s₁ a₂ s₂ : ℕ) : Prop :=
  (4 ≤ a₁ + a₂ ∧ 57 ≤ s₁ + s₂) ∨ (5 ≤ a₁ + a₂ ∧ 49 ≤ s₁ + s₂) ∨ (6 ≤ a₁ + a₂ ∧ 42 ≤ s₁ + s₂) ∨
  (7 ≤ a₁ + a₂ ∧ 35 ≤ s₁ + s₂) ∨ (8 ≤ a₁ + a₂ ∧ 28 ≤ s₁ + s₂) ∨ (9 ≤ a₁ + a₂ ∧ 22 ≤ s₁ + s₂)

private def reqDB_4 : Request := ⟨bankDDeep, resDDeep, 4, 2, 513470, 57⟩
private theorem covDB_4 : Cover (Oct86.Check reqDB_4 125874 128974) 2703 2401 [2402, 2409, 2436, 2540, 2703] := Oct86.cover (by decide +kernel)
private def reqDB_5 : Request := ⟨bankDDeep, resDDeep, 5, 2, 641838, 49⟩
private theorem covDB_5 : Cover (Oct86.Check reqDB_5 122758 124936) 2703 2401 [2401, 2405, 2420, 2478, 2700, 2703] := Oct86.cover (by decide +kernel)
private def reqDB_6 : Request := ⟨bankDDeep, resDDeep, 6, 2, 770206, 42⟩
private theorem covDB_6 : Cover (Oct86.Check reqDB_6 122149 122149) 2703 2401 [2413, 2463, 2656, 2703] := Oct86.cover (by decide +kernel)
private def reqDB_7 : Request := ⟨bankDDeep, resDDeep, 7, 2, 898574, 35⟩
private theorem covDB_7 : Cover (Oct86.Check reqDB_7 120526 121830) 2703 2401 [2432, 2556, 2703] := Oct86.cover (by decide +kernel)
private def reqDB_8 : Request := ⟨bankDDeep, resDDeep, 8, 2, 1026942, 28⟩
private theorem covDB_8 : Cover (Oct86.Check reqDB_8 120626 120626) 2703 2401 [2457, 2681, 2703] := Oct86.cover (by decide +kernel)
private def reqDB_9 : Request := ⟨bankDDeep, resDDeep, 9, 2, 1155310, 22⟩
private theorem covDB_9 : Cover (Oct86.Check reqDB_9 120343 120343) 2703 2401 [2495, 2703] := Oct86.cover (by decide +kernel)
private theorem pair_wt_le_gen (C : ℕ) (hC : 1 ≤ C) {a₁ a₂ w₁ w₂ k : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hw₁ : a₁ * C - 1 ≤ w₁) (hw₂ : a₂ * C - 1 ≤ w₂) (hk : k ≤ a₁ + a₂) :
    k * C - 2 ≤ w₁ + w₂ := by
  have h1 : 1 ≤ a₁ * C := hC.trans (Nat.le_mul_of_pos_left C ha₁)
  have h2 : 1 ≤ a₂ * C := hC.trans (Nat.le_mul_of_pos_left C ha₂)
  have hm : k * C ≤ a₁ * C + a₂ * C := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right C hk
  omega

private theorem pair_wt_le {a₁ a₂ w₁ w₂ k : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hw₁ : a₁ * 128368 - 1 ≤ w₁) (hw₂ : a₂ * 128368 - 1 ≤ w₂) (hk : k ≤ a₁ + a₂) :
    k * 128368 - 2 ≤ w₁ + w₂ :=
  pair_wt_le_gen 128368 (by decide) ha₁ ha₂ hw₁ hw₂ hk

theorem avoiding_WDeep {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 2703)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 1 ≤ jetDegree G₁) (ha₂ : 1 ≤ jetDegree G₂)
    (hedge : PairEdge5 (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word bankWDeep.shape (Lower6960.HelperSource.cutoffCount bankWDeep.shape 179497 h resWDeep - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankWDeep.shape (Lower6960.HelperSource.cutoffCount bankWDeep.shape 179497 h resWDeep - 1), ¬ G₂ ∣ Q) := by
  rcases hedge with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩
  · exact avoiding_either_cover reqWB_4 235511 235511 (by decide) (by decide) _ (bankS_11869_16495_3645_ok 332290) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_4 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWB_5 234012 236579 (by decide) (by decide) _ (bankS_11869_16495_3645_ok 332290) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_5 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWB_6 235158 235158 (by decide) (by decide) _ (bankS_11869_16495_3645_ok 332290) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWB_7 235085 235085 (by decide) (by decide) _ (bankS_11869_16495_3645_ok 332290) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWB_8 235035 235035 (by decide) (by decide) _ (bankS_11869_16495_3645_ok 332290) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWB_9 234967 234967 (by decide) (by decide) _ (bankS_11869_16495_3645_ok 332290) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs

theorem avoiding_DDeep {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 2703)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 1 ≤ jetDegree G₁) (ha₂ : 1 ≤ jetDegree G₂)
    (hedge : PairEdge5D (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word bankDDeep.shape (Lower6960.HelperSource.cutoffCount bankDDeep.shape 179497 h resDDeep - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankDDeep.shape (Lower6960.HelperSource.cutoffCount bankDDeep.shape 179497 h resDDeep - 1), ¬ G₂ ∣ Q) := by
  rcases hedge with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩
  · exact avoiding_either_cover reqDB_4 125874 128974 (by decide) (by decide) _ (bankS_9741_13532_3016_ok 169822) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_4 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDB_5 122758 124936 (by decide) (by decide) _ (bankS_9741_13532_3016_ok 169822) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_5 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDB_6 122149 122149 (by decide) (by decide) _ (bankS_9741_13532_3016_ok 169822) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDB_7 120526 121830 (by decide) (by decide) _ (bankS_9741_13532_3016_ok 169822) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDB_8 120626 120626 (by decide) (by decide) _ (bankS_9741_13532_3016_ok 169822) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDB_9 120343 120343 (by decide) (by decide) _ (bankS_9741_13532_3016_ok 169822) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs

end
end Koala6978.Band78A1.PairBanks
