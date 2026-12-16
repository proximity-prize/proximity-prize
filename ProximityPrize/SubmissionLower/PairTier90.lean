import ProximityPrize.SubmissionLower.Band78A1_PairBanks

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

private theorem tier_wt90_gen (C : ℕ) (hC : 1 ≤ C) {a₁ a₂ w₁ w₂ k : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hw₁ : a₁ * C - 1 ≤ w₁) (hw₂ : a₂ * C - 1 ≤ w₂) (hk : k ≤ a₁ + a₂) :
    k * C - 2 ≤ w₁ + w₂ := by
  have h1 : 1 ≤ a₁ * C := hC.trans (Nat.le_mul_of_pos_left C ha₁)
  have h2 : 1 ≤ a₂ * C := hC.trans (Nat.le_mul_of_pos_left C ha₂)
  have hm : k * C ≤ a₁ * C + a₂ * C := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right C hk
  omega

private theorem tier_wt90 {a₁ a₂ w₁ w₂ k : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hw₁ : a₁ * 128452 - 1 ≤ w₁) (hw₂ : a₂ * 128452 - 1 ≤ w₂) (hk : k ≤ a₁ + a₂) :
    k * 128452 - 2 ≤ w₁ + w₂ :=
  tier_wt90_gen 128452 (by decide) ha₁ ha₂ hw₁ hw₂ hk


def unitsW90 (a : ℕ) : ℕ := if a ≤ 2 then 251056 else if a ≤ 3 then 210101 else if a ≤ 4 then 182433 else if a ≤ 5 then 160519 else if a ≤ 6 then 143759 else 136298
def bankW90 (a : ℕ) : P1_7.Bank := bankS_8188_11376_2515 (unitsW90 a)

private theorem shrinkNatW90 {a c : ℕ} (h : a ≤ c ∨ 7 ≤ c) :
    unitsW90 c ≤ unitsW90 a := by
  unfold unitsW90
  split_ifs <;> omega
private theorem shrinkW90 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {a c : ℕ} (ho : a ≤ c ∨ 7 ≤ c) :
    evaluated Crt word (bankW90 c).shape (Lower6960.HelperSource.cutoffCount (bankW90 c).shape 179536 h resWDeep - 1) ≤
    evaluated Crt word (bankW90 a).shape (Lower6960.HelperSource.cutoffCount (bankW90 a).shape 179536 h resWDeep - 1) := by
  exact K1_14_1.evaluated_mono Crt word (s:=(bankW90 c).shape) (s':=(bankW90 a).shape)
    rfl rfl rfl (shrinkNatW90 ho) le_rfl

private def reqZW90_4 : Request := ⟨bankW90 2, resWDeep, 4, 2, 513806, 20⟩
private theorem covZW90_4 : Cover (Oct86.Check reqZW90_4 177901 177901) 2619 2402 [2402, 2406, 2420, 2470, 2619] := Oct86.cover (by decide +kernel)

private def reqZW90_5 : Request := ⟨bankW90 3, resWDeep, 5, 2, 642258, 17⟩
private theorem covZW90_5 : Cover (Oct86.Check reqZW90_5 147981 149605) 2619 2402 [2402, 2406, 2420, 2470, 2619] := Oct86.cover (by decide +kernel)

private def reqZW90_6 : Request := ⟨bankW90 4, resWDeep, 6, 2, 770710, 14⟩
private theorem covZW90_6 : Cover (Oct86.Check reqZW90_6 129133 129133) 2619 2402 [2402, 2406, 2420, 2470, 2619] := Oct86.cover (by decide +kernel)

private def reqZW90_7 : Request := ⟨bankW90 5, resWDeep, 7, 2, 899162, 12⟩
private theorem covZW90_7 : Cover (Oct86.Check reqZW90_7 113588 113588) 2619 2402 [2402, 2406, 2420, 2470, 2619] := Oct86.cover (by decide +kernel)

private def reqZW90_8 : Request := ⟨bankW90 6, resWDeep, 8, 2, 1027614, 10⟩
private theorem covZW90_8 : Cover (Oct86.Check reqZW90_8 101702 101702) 2619 2402 [2402, 2406, 2420, 2470, 2619] := Oct86.cover (by decide +kernel)

private def reqZW90_9 : Request := ⟨bankW90 7, resWDeep, 9, 2, 1156066, 2⟩
private theorem covZW90_9 : Cover (Oct86.Check reqZW90_9 96379 96379) 2619 2402 [2402, 2406, 2420, 2470, 2619] := Oct86.cover (by decide +kernel)

private theorem coverW90 {x y b c : ℕ} (h1 : 2 ≤ x) (h2 : 2 ≤ y)
    (he : PairEdge5 x b y c) :
    (4 ≤ x + y ∧ 20 ≤ b + c ∧ (x ≤ 2 ∨ 7 ≤ 2) ∧ (y ≤ 2 ∨ 7 ≤ 2)) ∨
    (5 ≤ x + y ∧ 17 ≤ b + c ∧ (x ≤ 3 ∨ 7 ≤ 3) ∧ (y ≤ 3 ∨ 7 ≤ 3)) ∨
    (6 ≤ x + y ∧ 14 ≤ b + c ∧ (x ≤ 4 ∨ 7 ≤ 4) ∧ (y ≤ 4 ∨ 7 ≤ 4)) ∨
    (7 ≤ x + y ∧ 12 ≤ b + c ∧ (x ≤ 5 ∨ 7 ≤ 5) ∧ (y ≤ 5 ∨ 7 ≤ 5)) ∨
    (8 ≤ x + y ∧ 10 ≤ b + c ∧ (x ≤ 6 ∨ 7 ≤ 6) ∧ (y ≤ 6 ∨ 7 ≤ 6)) ∨
    (9 ≤ x + y ∧ 2 ≤ b + c ∧ (x ≤ 7 ∨ 7 ≤ 7) ∧ (y ≤ 7 ∨ 7 ≤ 7)) := by
  by_cases hh9 : 9 ≤ x + y
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, ?_, by omega, by omega⟩)))))
    rcases he with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  by_cases hh8 : 8 ≤ x + y
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, ?_, by omega, by omega⟩)))))
    rcases he with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  by_cases hh7 : 7 ≤ x + y
  · refine Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, ?_, by omega, by omega⟩))))
    rcases he with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  by_cases hh6 : 6 ≤ x + y
  · refine Or.inr (Or.inr (Or.inl (⟨by omega, ?_, by omega, by omega⟩)))
    rcases he with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  by_cases hh5 : 5 ≤ x + y
  · refine Or.inr (Or.inl (⟨by omega, ?_, by omega, by omega⟩))
    rcases he with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  refine Or.inl (⟨by omega, ?_, by omega, by omega⟩)
  rcases he with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem avoiding_W90 {h : ℕ} (lo : 2402 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 2 ≤ jetDegree G₁) (ha₂ : 2 ≤ jetDegree G₂)
    (hedge : PairEdge5 (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word (bankW90 (jetDegree G₁)).shape (Lower6960.HelperSource.cutoffCount (bankW90 (jetDegree G₁)).shape 179536 h resWDeep - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word (bankW90 (jetDegree G₂)).shape (Lower6960.HelperSource.cutoffCount (bankW90 (jetDegree G₂)).shape 179536 h resWDeep - 1), ¬ G₂ ∣ Q) := by
  have h1 : 1 ≤ jetDegree G₁ := Nat.le_trans (by decide : 1 ≤ 2) ha₁
  have h2 : 1 ≤ jetDegree G₂ := Nat.le_trans (by decide : 1 ≤ 2) ha₂
  rcases coverW90 ha₁ ha₂ hedge with ⟨hd,hs,xa,ya⟩ | ⟨hd,hs,xa,ya⟩ | ⟨hd,hs,xa,ya⟩ | ⟨hd,hs,xa,ya⟩ | ⟨hd,hs,xa,ya⟩ | ⟨hd,hs,xa,ya⟩
  · rcases avoiding_either_cover reqZW90_4 177901 177901 (by decide) (by decide) _ (bankS_8188_11376_2515_ok 251056) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZW90_4 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (tier_wt90 h1 h2 hw₁ hw₂ hd) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkW90 Crt word (a:=jetDegree G₁) (c:=2) xa hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkW90 Crt word (a:=jetDegree G₂) (c:=2) ya hQ, hg⟩
  · rcases avoiding_either_cover reqZW90_5 147981 149605 (by decide) (by decide) _ (bankS_8188_11376_2515_ok 210101) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZW90_5 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (tier_wt90 h1 h2 hw₁ hw₂ hd) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkW90 Crt word (a:=jetDegree G₁) (c:=3) xa hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkW90 Crt word (a:=jetDegree G₂) (c:=3) ya hQ, hg⟩
  · rcases avoiding_either_cover reqZW90_6 129133 129133 (by decide) (by decide) _ (bankS_8188_11376_2515_ok 182433) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZW90_6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (tier_wt90 h1 h2 hw₁ hw₂ hd) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkW90 Crt word (a:=jetDegree G₁) (c:=4) xa hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkW90 Crt word (a:=jetDegree G₂) (c:=4) ya hQ, hg⟩
  · rcases avoiding_either_cover reqZW90_7 113588 113588 (by decide) (by decide) _ (bankS_8188_11376_2515_ok 160519) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZW90_7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (tier_wt90 h1 h2 hw₁ hw₂ hd) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkW90 Crt word (a:=jetDegree G₁) (c:=5) xa hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkW90 Crt word (a:=jetDegree G₂) (c:=5) ya hQ, hg⟩
  · rcases avoiding_either_cover reqZW90_8 101702 101702 (by decide) (by decide) _ (bankS_8188_11376_2515_ok 143759) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZW90_8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (tier_wt90 h1 h2 hw₁ hw₂ hd) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkW90 Crt word (a:=jetDegree G₁) (c:=6) xa hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkW90 Crt word (a:=jetDegree G₂) (c:=6) ya hQ, hg⟩
  · rcases avoiding_either_cover reqZW90_9 96379 96379 (by decide) (by decide) _ (bankS_8188_11376_2515_ok 136298) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZW90_9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (tier_wt90 h1 h2 hw₁ hw₂ hd) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkW90 Crt word (a:=jetDegree G₁) (c:=7) xa hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkW90 Crt word (a:=jetDegree G₂) (c:=7) ya hQ, hg⟩

def unitsD90 (a : ℕ) : ℕ := if a ≤ 2 then 134136 else if a ≤ 3 then 131585 else if a ≤ 4 then 125951 else if a ≤ 5 then 120406 else if a ≤ 6 then 114927 else 108574
def bankD90 (a : ℕ) : P1_7.Bank := bankS_6960_9666_2156 (unitsD90 a)

private theorem shrinkNatD90 {a c : ℕ} (h : a ≤ c ∨ 7 ≤ c) :
    unitsD90 c ≤ unitsD90 a := by
  unfold unitsD90
  split_ifs <;> omega
private theorem shrinkD90 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {a c : ℕ} (ho : a ≤ c ∨ 7 ≤ c) :
    evaluated Crt word (bankD90 c).shape (Lower6960.HelperSource.cutoffCount (bankD90 c).shape 179536 h resDDeep - 1) ≤
    evaluated Crt word (bankD90 a).shape (Lower6960.HelperSource.cutoffCount (bankD90 a).shape 179536 h resDDeep - 1) := by
  exact K1_14_1.evaluated_mono Crt word (s:=(bankD90 c).shape) (s':=(bankD90 a).shape)
    rfl rfl rfl (shrinkNatD90 ho) le_rfl

private def reqZD90_4 : Request := ⟨bankD90 2, resDDeep, 4, 2, 513806, 57⟩
private theorem covZD90_4 : Cover (Oct86.Check reqZD90_4 98957 101466) 2619 2402 [2402, 2406, 2420, 2470, 2619] := Oct86.cover (by decide +kernel)

private def reqZD90_5 : Request := ⟨bankD90 3, resDDeep, 5, 2, 642258, 49⟩
private theorem covZD90_5 : Cover (Oct86.Check reqZD90_5 94911 96614) 2619 2402 [2402, 2406, 2420, 2470, 2619] := Oct86.cover (by decide +kernel)

private def reqZD90_6 : Request := ⟨bankD90 4, resDDeep, 6, 2, 770710, 42⟩
private theorem covZD90_6 : Cover (Oct86.Check reqZD90_6 90544 90544) 2619 2402 [2402, 2406, 2420, 2470, 2619] := Oct86.cover (by decide +kernel)

private def reqZD90_7 : Request := ⟨bankD90 5, resDDeep, 7, 2, 899162, 35⟩
private theorem covZD90_7 : Cover (Oct86.Check reqZD90_7 85461 86388) 2619 2402 [2402, 2406, 2420, 2470, 2619] := Oct86.cover (by decide +kernel)

private def reqZD90_8 : Request := ⟨bankD90 6, resDDeep, 8, 2, 1027614, 28⟩
private theorem covZD90_8 : Cover (Oct86.Check reqZD90_8 81654 81654) 2619 2402 [2402, 2406, 2420, 2470, 2619] := Oct86.cover (by decide +kernel)

private def reqZD90_9 : Request := ⟨bankD90 7, resDDeep, 9, 2, 1156066, 22⟩
private theorem covZD90_9 : Cover (Oct86.Check reqZD90_9 76960 76960) 2619 2402 [2402, 2406, 2420, 2470, 2619] := Oct86.cover (by decide +kernel)

private theorem coverD90 {x y b c : ℕ} (h1 : 2 ≤ x) (h2 : 2 ≤ y)
    (he : PairEdge5D x b y c) :
    (4 ≤ x + y ∧ 57 ≤ b + c ∧ (x ≤ 2 ∨ 7 ≤ 2) ∧ (y ≤ 2 ∨ 7 ≤ 2)) ∨
    (5 ≤ x + y ∧ 49 ≤ b + c ∧ (x ≤ 3 ∨ 7 ≤ 3) ∧ (y ≤ 3 ∨ 7 ≤ 3)) ∨
    (6 ≤ x + y ∧ 42 ≤ b + c ∧ (x ≤ 4 ∨ 7 ≤ 4) ∧ (y ≤ 4 ∨ 7 ≤ 4)) ∨
    (7 ≤ x + y ∧ 35 ≤ b + c ∧ (x ≤ 5 ∨ 7 ≤ 5) ∧ (y ≤ 5 ∨ 7 ≤ 5)) ∨
    (8 ≤ x + y ∧ 28 ≤ b + c ∧ (x ≤ 6 ∨ 7 ≤ 6) ∧ (y ≤ 6 ∨ 7 ≤ 6)) ∨
    (9 ≤ x + y ∧ 22 ≤ b + c ∧ (x ≤ 7 ∨ 7 ≤ 7) ∧ (y ≤ 7 ∨ 7 ≤ 7)) := by
  by_cases hh9 : 9 ≤ x + y
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, ?_, by omega, by omega⟩)))))
    rcases he with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  by_cases hh8 : 8 ≤ x + y
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, ?_, by omega, by omega⟩)))))
    rcases he with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  by_cases hh7 : 7 ≤ x + y
  · refine Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, ?_, by omega, by omega⟩))))
    rcases he with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  by_cases hh6 : 6 ≤ x + y
  · refine Or.inr (Or.inr (Or.inl (⟨by omega, ?_, by omega, by omega⟩)))
    rcases he with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  by_cases hh5 : 5 ≤ x + y
  · refine Or.inr (Or.inl (⟨by omega, ?_, by omega, by omega⟩))
    rcases he with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  refine Or.inl (⟨by omega, ?_, by omega, by omega⟩)
  rcases he with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem avoiding_D90 {h : ℕ} (lo : 2402 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 2 ≤ jetDegree G₁) (ha₂ : 2 ≤ jetDegree G₂)
    (hedge : PairEdge5D (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word (bankD90 (jetDegree G₁)).shape (Lower6960.HelperSource.cutoffCount (bankD90 (jetDegree G₁)).shape 179536 h resDDeep - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word (bankD90 (jetDegree G₂)).shape (Lower6960.HelperSource.cutoffCount (bankD90 (jetDegree G₂)).shape 179536 h resDDeep - 1), ¬ G₂ ∣ Q) := by
  have h1 : 1 ≤ jetDegree G₁ := Nat.le_trans (by decide : 1 ≤ 2) ha₁
  have h2 : 1 ≤ jetDegree G₂ := Nat.le_trans (by decide : 1 ≤ 2) ha₂
  rcases coverD90 ha₁ ha₂ hedge with ⟨hd,hs,xa,ya⟩ | ⟨hd,hs,xa,ya⟩ | ⟨hd,hs,xa,ya⟩ | ⟨hd,hs,xa,ya⟩ | ⟨hd,hs,xa,ya⟩ | ⟨hd,hs,xa,ya⟩
  · rcases avoiding_either_cover reqZD90_4 98957 101466 (by decide) (by decide) _ (bankS_6960_9666_2156_ok 134136) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZD90_4 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (tier_wt90 h1 h2 hw₁ hw₂ hd) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkD90 Crt word (a:=jetDegree G₁) (c:=2) xa hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkD90 Crt word (a:=jetDegree G₂) (c:=2) ya hQ, hg⟩
  · rcases avoiding_either_cover reqZD90_5 94911 96614 (by decide) (by decide) _ (bankS_6960_9666_2156_ok 131585) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZD90_5 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (tier_wt90 h1 h2 hw₁ hw₂ hd) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkD90 Crt word (a:=jetDegree G₁) (c:=3) xa hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkD90 Crt word (a:=jetDegree G₂) (c:=3) ya hQ, hg⟩
  · rcases avoiding_either_cover reqZD90_6 90544 90544 (by decide) (by decide) _ (bankS_6960_9666_2156_ok 125951) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZD90_6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (tier_wt90 h1 h2 hw₁ hw₂ hd) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkD90 Crt word (a:=jetDegree G₁) (c:=4) xa hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkD90 Crt word (a:=jetDegree G₂) (c:=4) ya hQ, hg⟩
  · rcases avoiding_either_cover reqZD90_7 85461 86388 (by decide) (by decide) _ (bankS_6960_9666_2156_ok 120406) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZD90_7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (tier_wt90 h1 h2 hw₁ hw₂ hd) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkD90 Crt word (a:=jetDegree G₁) (c:=5) xa hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkD90 Crt word (a:=jetDegree G₂) (c:=5) ya hQ, hg⟩
  · rcases avoiding_either_cover reqZD90_8 81654 81654 (by decide) (by decide) _ (bankS_6960_9666_2156_ok 114927) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZD90_8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (tier_wt90 h1 h2 hw₁ hw₂ hd) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkD90 Crt word (a:=jetDegree G₁) (c:=6) xa hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkD90 Crt word (a:=jetDegree G₂) (c:=6) ya hQ, hg⟩
  · rcases avoiding_either_cover reqZD90_9 76960 76960 (by decide) (by decide) _ (bankS_6960_9666_2156_ok 108574) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZD90_9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd (tier_wt90 h1 h2 hw₁ hw₂ hd) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkD90 Crt word (a:=jetDegree G₁) (c:=7) xa hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkD90 Crt word (a:=jetDegree G₂) (c:=7) ya hQ, hg⟩

end
end Koala6978.Band78A1.PairBanks
