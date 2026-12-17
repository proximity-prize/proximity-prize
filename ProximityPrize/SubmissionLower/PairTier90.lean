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
    (hw₁ : a₁ * 128412 - 1 ≤ w₁) (hw₂ : a₂ * 128412 - 1 ≤ w₂) (hk : k ≤ a₁ + a₂) :
    k * 128412 - 2 ≤ w₁ + w₂ :=
  tier_wt90_gen 128412 (by decide) ha₁ ha₂ hw₁ hw₂ hk


def unitsW90 (a : ℕ) : ℕ := if a ≤ 2 then 341188 else if a ≤ 3 then 265249 else if a ≤ 4 then 220189 else if a ≤ 5 then 187937 else if a ≤ 6 then 164665 else 153566
def bankW90 (a : ℕ) : P1_7.Bank := bankS_8187_11376_2515 (unitsW90 a)

private theorem shrinkNatW90 {a c : ℕ} (h : a ≤ c ∨ 7 ≤ c) :
    unitsW90 c ≤ unitsW90 a := by
  unfold unitsW90
  split_ifs <;> omega
private theorem shrinkW90 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {a c : ℕ} (ho : a ≤ c ∨ 7 ≤ c) :
    evaluated Crt word (bankW90 c).shape (Lower6960.HelperSource.cutoffCount (bankW90 c).shape 179516 h resWDeep - 1) ≤
    evaluated Crt word (bankW90 a).shape (Lower6960.HelperSource.cutoffCount (bankW90 a).shape 179516 h resWDeep - 1) := by
  exact K1_14_1.evaluated_mono Crt word (s:=(bankW90 c).shape) (s':=(bankW90 a).shape)
    rfl rfl rfl (shrinkNatW90 ho) le_rfl

private def reqZW90_4 : Request := ⟨bankW90 2, resWDeep, 4, 2, 513646, 20⟩
private theorem covZW90_4 : Cover (Oct86.Check reqZW90_4 241635 241635) 2659 2415 [2426, 2470, 2631, 2659] := Oct86.cover (by decide +kernel)

private def reqZW90_5 : Request := ⟨bankW90 3, resWDeep, 5, 2, 642058, 17⟩
private theorem covZW90_5 : Cover (Oct86.Check reqZW90_5 186762 188814) 2659 2415 [2426, 2470, 2631, 2659] := Oct86.cover (by decide +kernel)

private def reqZW90_6 : Request := ⟨bankW90 4, resWDeep, 6, 2, 770470, 14⟩
private theorem covZW90_6 : Cover (Oct86.Check reqZW90_6 155831 155831) 2659 2415 [2426, 2470, 2631, 2659] := Oct86.cover (by decide +kernel)

private def reqZW90_7 : Request := ⟨bankW90 5, resWDeep, 7, 2, 898882, 12⟩
private theorem covZW90_7 : Cover (Oct86.Check reqZW90_7 132975 132975) 2659 2415 [2426, 2470, 2631, 2659] := Oct86.cover (by decide +kernel)

private def reqZW90_8 : Request := ⟨bankW90 6, resWDeep, 8, 2, 1027294, 10⟩
private theorem covZW90_8 : Cover (Oct86.Check reqZW90_8 116484 116484) 2659 2415 [2426, 2470, 2631, 2659] := Oct86.cover (by decide +kernel)

private def reqZW90_9 : Request := ⟨bankW90 7, resWDeep, 9, 2, 1155706, 2⟩
private theorem covZW90_9 : Cover (Oct86.Check reqZW90_9 108589 108589) 2659 2415 [2426, 2470, 2631, 2659] := Oct86.cover (by decide +kernel)

theorem avoiding_W90 {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 2659)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 2 ≤ jetDegree G₁) (ha₂ : 2 ≤ jetDegree G₂)
    (hedge : PairEdge5 (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word (bankW90 (jetDegree G₁)).shape (Lower6960.HelperSource.cutoffCount (bankW90 (jetDegree G₁)).shape 179516 h resWDeep - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word (bankW90 (jetDegree G₂)).shape (Lower6960.HelperSource.cutoffCount (bankW90 (jetDegree G₂)).shape 179516 h resWDeep - 1), ¬ G₂ ∣ Q) := by
  have h1 : 1 ≤ jetDegree G₁ := by omega
  have h2 : 1 ≤ jetDegree G₂ := by omega
  by_cases hd9 : 9 ≤ jetDegree G₁ + jetDegree G₂
  · have hs : 2 ≤ seedDegree G₁ + seedDegree G₂ := by
      rcases hedge with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rcases avoiding_either_cover reqZW90_9 108589 108589 (by decide) (by decide) _ (bankS_8187_11376_2515_ok 153566) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZW90_9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd9 (tier_wt90 h1 h2 hw₁ hw₂ hd9) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkW90 Crt word (a:=jetDegree G₁) (c:=7) (by omega) hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkW90 Crt word (a:=jetDegree G₂) (c:=7) (by omega) hQ, hg⟩
  by_cases hd8 : 8 ≤ jetDegree G₁ + jetDegree G₂
  · have hs : 10 ≤ seedDegree G₁ + seedDegree G₂ := by
      rcases hedge with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rcases avoiding_either_cover reqZW90_8 116484 116484 (by decide) (by decide) _ (bankS_8187_11376_2515_ok 164665) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZW90_8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd8 (tier_wt90 h1 h2 hw₁ hw₂ hd8) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkW90 Crt word (a:=jetDegree G₁) (c:=6) (by omega) hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkW90 Crt word (a:=jetDegree G₂) (c:=6) (by omega) hQ, hg⟩
  by_cases hd7 : 7 ≤ jetDegree G₁ + jetDegree G₂
  · have hs : 12 ≤ seedDegree G₁ + seedDegree G₂ := by
      rcases hedge with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rcases avoiding_either_cover reqZW90_7 132975 132975 (by decide) (by decide) _ (bankS_8187_11376_2515_ok 187937) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZW90_7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd7 (tier_wt90 h1 h2 hw₁ hw₂ hd7) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkW90 Crt word (a:=jetDegree G₁) (c:=5) (by omega) hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkW90 Crt word (a:=jetDegree G₂) (c:=5) (by omega) hQ, hg⟩
  by_cases hd6 : 6 ≤ jetDegree G₁ + jetDegree G₂
  · have hs : 14 ≤ seedDegree G₁ + seedDegree G₂ := by
      rcases hedge with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rcases avoiding_either_cover reqZW90_6 155831 155831 (by decide) (by decide) _ (bankS_8187_11376_2515_ok 220189) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZW90_6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd6 (tier_wt90 h1 h2 hw₁ hw₂ hd6) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkW90 Crt word (a:=jetDegree G₁) (c:=4) (by omega) hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkW90 Crt word (a:=jetDegree G₂) (c:=4) (by omega) hQ, hg⟩
  by_cases hd5 : 5 ≤ jetDegree G₁ + jetDegree G₂
  · have hs : 17 ≤ seedDegree G₁ + seedDegree G₂ := by
      rcases hedge with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rcases avoiding_either_cover reqZW90_5 186762 188814 (by decide) (by decide) _ (bankS_8187_11376_2515_ok 265249) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZW90_5 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd5 (tier_wt90 h1 h2 hw₁ hw₂ hd5) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkW90 Crt word (a:=jetDegree G₁) (c:=3) (by omega) hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkW90 Crt word (a:=jetDegree G₂) (c:=3) (by omega) hQ, hg⟩
  have hd4 : 4 ≤ jetDegree G₁ + jetDegree G₂ := by omega
  have hs : 20 ≤ seedDegree G₁ + seedDegree G₂ := by
    rcases hedge with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  rcases avoiding_either_cover reqZW90_4 241635 241635 (by decide) (by decide) _ (bankS_8187_11376_2515_ok 341188) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZW90_4 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd4 (tier_wt90 h1 h2 hw₁ hw₂ hd4) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
  · exact Or.inl ⟨Q, shrinkW90 Crt word (a:=jetDegree G₁) (c:=2) (by omega) hQ, hg⟩
  · exact Or.inr ⟨Q, shrinkW90 Crt word (a:=jetDegree G₂) (c:=2) (by omega) hQ, hg⟩

def unitsD90 (a : ℕ) : ℕ := if a ≤ 2 then 196137 else if a ≤ 3 then 173513 else if a ≤ 4 then 156540 else if a ≤ 5 then 144048 else if a ≤ 6 then 133862 else 123970
def bankD90 (a : ℕ) : P1_7.Bank := bankS_6959_9666_2152 (unitsD90 a)

private theorem shrinkNatD90 {a c : ℕ} (h : a ≤ c ∨ 7 ≤ c) :
    unitsD90 c ≤ unitsD90 a := by
  unfold unitsD90
  split_ifs <;> omega
private theorem shrinkD90 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {a c : ℕ} (ho : a ≤ c ∨ 7 ≤ c) :
    evaluated Crt word (bankD90 c).shape (Lower6960.HelperSource.cutoffCount (bankD90 c).shape 179516 h resDDeep - 1) ≤
    evaluated Crt word (bankD90 a).shape (Lower6960.HelperSource.cutoffCount (bankD90 a).shape 179516 h resDDeep - 1) := by
  exact K1_14_1.evaluated_mono Crt word (s:=(bankD90 c).shape) (s':=(bankD90 a).shape)
    rfl rfl rfl (shrinkNatD90 ho) le_rfl

private def reqZD90_4 : Request := ⟨bankD90 2, resDDeep, 4, 2, 513646, 57⟩
private theorem covZD90_4 : Cover (Oct86.Check reqZD90_4 142371 146167) 2659 2415 [2426, 2470, 2631, 2659] := Oct86.cover (by decide +kernel)

private def reqZD90_5 : Request := ⟨bankD90 3, resDDeep, 5, 2, 642058, 49⟩
private theorem covZD90_5 : Cover (Oct86.Check reqZD90_5 124308 126577) 2659 2415 [2426, 2470, 2631, 2659] := Oct86.cover (by decide +kernel)

private def reqZD90_6 : Request := ⟨bankD90 4, resDDeep, 6, 2, 770470, 42⟩
private theorem covZD90_6 : Cover (Oct86.Check reqZD90_6 112178 112178) 2659 2415 [2426, 2470, 2631, 2659] := Oct86.cover (by decide +kernel)

private def reqZD90_7 : Request := ⟨bankD90 5, resDDeep, 7, 2, 898882, 35⟩
private theorem covZD90_7 : Cover (Oct86.Check reqZD90_7 102087 103195) 2659 2415 [2426, 2470, 2631, 2659] := Oct86.cover (by decide +kernel)

private def reqZD90_8 : Request := ⟨bankD90 6, resDDeep, 8, 2, 1027294, 28⟩
private theorem covZD90_8 : Cover (Oct86.Check reqZD90_8 95042 95042) 2659 2415 [2426, 2470, 2631, 2659] := Oct86.cover (by decide +kernel)

private def reqZD90_9 : Request := ⟨bankD90 7, resDDeep, 9, 2, 1155706, 22⟩
private theorem covZD90_9 : Cover (Oct86.Check reqZD90_9 87846 87846) 2659 2415 [2426, 2470, 2631, 2659] := Oct86.cover (by decide +kernel)

theorem avoiding_D90 {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 2659)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 2 ≤ jetDegree G₁) (ha₂ : 2 ≤ jetDegree G₂)
    (hedge : PairEdge5D (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word (bankD90 (jetDegree G₁)).shape (Lower6960.HelperSource.cutoffCount (bankD90 (jetDegree G₁)).shape 179516 h resDDeep - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word (bankD90 (jetDegree G₂)).shape (Lower6960.HelperSource.cutoffCount (bankD90 (jetDegree G₂)).shape 179516 h resDDeep - 1), ¬ G₂ ∣ Q) := by
  have h1 : 1 ≤ jetDegree G₁ := by omega
  have h2 : 1 ≤ jetDegree G₂ := by omega
  by_cases hd9 : 9 ≤ jetDegree G₁ + jetDegree G₂
  · have hs : 22 ≤ seedDegree G₁ + seedDegree G₂ := by
      rcases hedge with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rcases avoiding_either_cover reqZD90_9 87846 87846 (by decide) (by decide) _ (bankS_6959_9666_2152_ok 123970) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZD90_9 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd9 (tier_wt90 h1 h2 hw₁ hw₂ hd9) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkD90 Crt word (a:=jetDegree G₁) (c:=7) (by omega) hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkD90 Crt word (a:=jetDegree G₂) (c:=7) (by omega) hQ, hg⟩
  by_cases hd8 : 8 ≤ jetDegree G₁ + jetDegree G₂
  · have hs : 28 ≤ seedDegree G₁ + seedDegree G₂ := by
      rcases hedge with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rcases avoiding_either_cover reqZD90_8 95042 95042 (by decide) (by decide) _ (bankS_6959_9666_2152_ok 133862) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZD90_8 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd8 (tier_wt90 h1 h2 hw₁ hw₂ hd8) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkD90 Crt word (a:=jetDegree G₁) (c:=6) (by omega) hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkD90 Crt word (a:=jetDegree G₂) (c:=6) (by omega) hQ, hg⟩
  by_cases hd7 : 7 ≤ jetDegree G₁ + jetDegree G₂
  · have hs : 35 ≤ seedDegree G₁ + seedDegree G₂ := by
      rcases hedge with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rcases avoiding_either_cover reqZD90_7 102087 103195 (by decide) (by decide) _ (bankS_6959_9666_2152_ok 144048) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZD90_7 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd7 (tier_wt90 h1 h2 hw₁ hw₂ hd7) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkD90 Crt word (a:=jetDegree G₁) (c:=5) (by omega) hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkD90 Crt word (a:=jetDegree G₂) (c:=5) (by omega) hQ, hg⟩
  by_cases hd6 : 6 ≤ jetDegree G₁ + jetDegree G₂
  · have hs : 42 ≤ seedDegree G₁ + seedDegree G₂ := by
      rcases hedge with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rcases avoiding_either_cover reqZD90_6 112178 112178 (by decide) (by decide) _ (bankS_6959_9666_2152_ok 156540) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZD90_6 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd6 (tier_wt90 h1 h2 hw₁ hw₂ hd6) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkD90 Crt word (a:=jetDegree G₁) (c:=4) (by omega) hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkD90 Crt word (a:=jetDegree G₂) (c:=4) (by omega) hQ, hg⟩
  by_cases hd5 : 5 ≤ jetDegree G₁ + jetDegree G₂
  · have hs : 49 ≤ seedDegree G₁ + seedDegree G₂ := by
      rcases hedge with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rcases avoiding_either_cover reqZD90_5 124308 126577 (by decide) (by decide) _ (bankS_6959_9666_2152_ok 173513) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZD90_5 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd5 (tier_wt90 h1 h2 hw₁ hw₂ hd5) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
    · exact Or.inl ⟨Q, shrinkD90 Crt word (a:=jetDegree G₁) (c:=3) (by omega) hQ, hg⟩
    · exact Or.inr ⟨Q, shrinkD90 Crt word (a:=jetDegree G₂) (c:=3) (by omega) hQ, hg⟩
  have hd4 : 4 ≤ jetDegree G₁ + jetDegree G₂ := by omega
  have hs : 57 ≤ seedDegree G₁ + seedDegree G₂ := by
    rcases hedge with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  rcases avoiding_either_cover reqZD90_4 142371 146167 (by decide) (by decide) _ (bankS_6959_9666_2152_ok 196137) rfl (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) covZD90_4 lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd4 (tier_wt90 h1 h2 hw₁ hw₂ hd4) hs with ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
  · exact Or.inl ⟨Q, shrinkD90 Crt word (a:=jetDegree G₁) (c:=2) (by omega) hQ, hg⟩
  · exact Or.inr ⟨Q, shrinkD90 Crt word (a:=jetDegree G₂) (c:=2) (by omega) hQ, hg⟩

end
end Koala6978.Band78A1.PairBanks
