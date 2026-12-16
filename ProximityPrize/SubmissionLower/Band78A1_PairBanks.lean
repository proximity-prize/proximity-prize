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
    (hJ : req.shape.J < 131071 - 2599) (hU : req.shape.U < K1.p)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179545 2404 req.reserve)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hcov : Cover (Oct86.Check req x y) 2599 2404 ends)
    {h : ℕ} (lo : 2404 ≤ h) (hi : h ≤ 2599)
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
    Lower6960.HelperSource.width_at_height req.bank 179545 2404 h req.reserve lo (by omega) hres hw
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

abbrev bankS_8189_11376_2520 (u : ℕ) : P1_7.Bank := ⟨⟨8189, 11376, 2520, u⟩, 16741716783267840, 467447906632703⟩
theorem bankS_8189_11376_2520_ok (u : ℕ) : P3_7_1.BankOK (bankS_8189_11376_2520 u) := bank_ok_fast 8189 11376 2520 u 16741716783267840 467447906632703 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def bankWDeep : P1_7.Bank := bankS_8189_11376_2520 212842
abbrev resWDeep : ℕ := 237
def PairEdge5 (a₁ s₁ a₂ s₂ : ℕ) : Prop :=
  (4 ≤ a₁ + a₂ ∧ 20 ≤ s₁ + s₂) ∨ (5 ≤ a₁ + a₂ ∧ 17 ≤ s₁ + s₂) ∨ (6 ≤ a₁ + a₂ ∧ 14 ≤ s₁ + s₂) ∨
  (7 ≤ a₁ + a₂ ∧ 12 ≤ s₁ + s₂) ∨ (8 ≤ a₁ + a₂ ∧ 10 ≤ s₁ + s₂) ∨ (9 ≤ a₁ + a₂ ∧ 2 ≤ s₁ + s₂)

private def reqWB_4 : Request := ⟨bankWDeep, resWDeep, 4, 2, 513886, 20⟩
private theorem covWB_4 : Cover (Oct86.Check reqWB_4 150882 150882) 2599 2404 [2404, 2407, 2418, 2456, 2589, 2599] := Oct86.cover (by decide +kernel)
private def reqWB_5 : Request := ⟨bankWDeep, resWDeep, 5, 2, 642358, 17⟩
private theorem covWB_5 : Cover (Oct86.Check reqWB_5 149906 151558) 2599 2404 [2456, 2599] := Oct86.cover (by decide +kernel)
private def reqWB_6 : Request := ⟨bankWDeep, resWDeep, 6, 2, 770830, 14⟩
private theorem covWB_6 : Cover (Oct86.Check reqWB_6 150636 150636) 2599 2404 [2512, 2599] := Oct86.cover (by decide +kernel)
private def reqWB_7 : Request := ⟨bankWDeep, resWDeep, 7, 2, 899302, 12⟩
private theorem covWB_7 : Cover (Oct86.Check reqWB_7 150586 150586) 2599 2404 [2577, 2599] := Oct86.cover (by decide +kernel)
private def reqWB_8 : Request := ⟨bankWDeep, resWDeep, 8, 2, 1027774, 10⟩
private theorem covWB_8 : Cover (Oct86.Check reqWB_8 150551 150551) 2599 2404 [2599] := Oct86.cover (by decide +kernel)
private def reqWB_9 : Request := ⟨bankWDeep, resWDeep, 9, 2, 1156246, 2⟩
private theorem covWB_9 : Cover (Oct86.Check reqWB_9 150504 150504) 2599 2404 [2599] := Oct86.cover (by decide +kernel)
abbrev bankS_6960_9666_2156 (u : ℕ) : P1_7.Bank := ⟨⟨6960, 9666, 2156, u⟩, 10331354160431104, 244988067506151⟩
theorem bankS_6960_9666_2156_ok (u : ℕ) : P3_7_1.BankOK (bankS_6960_9666_2156 u) := bank_ok_fast 6960 9666 2156 u 10331354160431104 244988067506151 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def bankDDeep : P1_7.Bank := bankS_6960_9666_2156 113518
abbrev resDDeep : ℕ := 218
def PairEdge5D (a₁ s₁ a₂ s₂ : ℕ) : Prop :=
  (4 ≤ a₁ + a₂ ∧ 57 ≤ s₁ + s₂) ∨ (5 ≤ a₁ + a₂ ∧ 49 ≤ s₁ + s₂) ∨ (6 ≤ a₁ + a₂ ∧ 42 ≤ s₁ + s₂) ∨
  (7 ≤ a₁ + a₂ ∧ 35 ≤ s₁ + s₂) ∨ (8 ≤ a₁ + a₂ ∧ 28 ≤ s₁ + s₂) ∨ (9 ≤ a₁ + a₂ ∧ 22 ≤ s₁ + s₂)

private def reqDB_4 : Request := ⟨bankDDeep, resDDeep, 4, 2, 513886, 57⟩
private theorem covDB_4 : Cover (Oct86.Check reqDB_4 84447 86409) 2599 2404 [2409, 2430, 2503, 2599] := Oct86.cover (by decide +kernel)
private def reqDB_5 : Request := ⟨bankDDeep, resDDeep, 5, 2, 642358, 49⟩
private theorem covDB_5 : Cover (Oct86.Check reqDB_5 82226 83679) 2599 2404 [2404, 2407, 2418, 2456, 2589, 2599] := Oct86.cover (by decide +kernel)
private def reqDB_6 : Request := ⟨bankDDeep, resDDeep, 6, 2, 770830, 42⟩
private theorem covDB_6 : Cover (Oct86.Check reqDB_6 81745 81745) 2599 2404 [2411, 2439, 2537, 2599] := Oct86.cover (by decide +kernel)
private def reqDB_7 : Request := ⟨bankDDeep, resDDeep, 7, 2, 899302, 35⟩
private theorem covDB_7 : Cover (Oct86.Check reqDB_7 80616 81489) 2599 2404 [2425, 2502, 2599] := Oct86.cover (by decide +kernel)
private def reqDB_8 : Request := ⟨bankDDeep, resDDeep, 8, 2, 1027774, 28⟩
private theorem covDB_8 : Cover (Oct86.Check reqDB_8 80658 80658) 2599 2404 [2445, 2594, 2599] := Oct86.cover (by decide +kernel)
private def reqDB_9 : Request := ⟨bankDDeep, resDDeep, 9, 2, 1156246, 22⟩
private theorem covDB_9 : Cover (Oct86.Check reqDB_9 80456 80456) 2599 2404 [2476, 2599] := Oct86.cover (by decide +kernel)
private theorem pair_wt_le_gen (C : ℕ) (hC : 1 ≤ C) {a₁ a₂ w₁ w₂ k : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hw₁ : a₁ * C - 1 ≤ w₁) (hw₂ : a₂ * C - 1 ≤ w₂) (hk : k ≤ a₁ + a₂) :
    k * C - 2 ≤ w₁ + w₂ := by
  have h1 : 1 ≤ a₁ * C := hC.trans (Nat.le_mul_of_pos_left C ha₁)
  have h2 : 1 ≤ a₂ * C := hC.trans (Nat.le_mul_of_pos_left C ha₂)
  have hm : k * C ≤ a₁ * C + a₂ * C := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right C hk
  omega

private theorem pair_wt_le {a₁ a₂ w₁ w₂ k : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hw₁ : a₁ * 128472 - 1 ≤ w₁) (hw₂ : a₂ * 128472 - 1 ≤ w₂) (hk : k ≤ a₁ + a₂) :
    k * 128472 - 2 ≤ w₁ + w₂ :=
  pair_wt_le_gen 128472 (by decide) ha₁ ha₂ hw₁ hw₂ hk

theorem avoiding_WDeep {h : ℕ} (lo : 2404 ≤ h) (hi : h ≤ 2599)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128472 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128472 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 1 ≤ jetDegree G₁) (ha₂ : 1 ≤ jetDegree G₂)
    (hedge : PairEdge5 (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word bankWDeep.shape (Lower6960.HelperSource.cutoffCount bankWDeep.shape 179545 h resWDeep - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankWDeep.shape (Lower6960.HelperSource.cutoffCount bankWDeep.shape 179545 h resWDeep - 1), ¬ G₂ ∣ Q) := by
  rcases hedge with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩
  · exact avoiding_either_cover reqWB_4 150882 150882 (by decide) (by decide) _ (bankS_8189_11376_2520_ok 212842) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_4 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWB_5 149906 151558 (by decide) (by decide) _ (bankS_8189_11376_2520_ok 212842) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_5 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWB_6 150636 150636 (by decide) (by decide) _ (bankS_8189_11376_2520_ok 212842) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWB_7 150586 150586 (by decide) (by decide) _ (bankS_8189_11376_2520_ok 212842) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWB_8 150551 150551 (by decide) (by decide) _ (bankS_8189_11376_2520_ok 212842) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqWB_9 150504 150504 (by decide) (by decide) _ (bankS_8189_11376_2520_ok 212842) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covWB_9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs

theorem avoiding_DDeep {h : ℕ} (lo : 2404 ≤ h) (hi : h ≤ 2599)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128472 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128472 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 1 ≤ jetDegree G₁) (ha₂ : 1 ≤ jetDegree G₂)
    (hedge : PairEdge5D (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word bankDDeep.shape (Lower6960.HelperSource.cutoffCount bankDDeep.shape 179545 h resDDeep - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word bankDDeep.shape (Lower6960.HelperSource.cutoffCount bankDDeep.shape 179545 h resDDeep - 1), ¬ G₂ ∣ Q) := by
  rcases hedge with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩
  · exact avoiding_either_cover reqDB_4 84447 86409 (by decide) (by decide) _ (bankS_6960_9666_2156_ok 113518) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_4 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDB_5 82226 83679 (by decide) (by decide) _ (bankS_6960_9666_2156_ok 113518) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_5 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDB_6 81745 81745 (by decide) (by decide) _ (bankS_6960_9666_2156_ok 113518) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDB_7 80616 81489 (by decide) (by decide) _ (bankS_6960_9666_2156_ok 113518) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDB_8 80658 80658 (by decide) (by decide) _ (bankS_6960_9666_2156_ok 113518) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs
  · exact avoiding_either_cover reqDB_9 80456 80456 (by decide) (by decide) _ (bankS_6960_9666_2156_ok 113518) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covDB_9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (pair_wt_le ha₁ ha₂ hw₁ hw₂ hd) hs

end
end Koala6978.Band78A1.PairBanks
