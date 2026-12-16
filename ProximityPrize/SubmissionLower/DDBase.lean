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

abbrev bankS_6960_9666_2156 (u : ℕ) : P1_7.Bank := ⟨⟨6960, 9666, 2156, u⟩, 10331354160431104, 244988067506151⟩
theorem bankS_6960_9666_2156_ok (u : ℕ) : P3_7_1.BankOK (bankS_6960_9666_2156 u) := bank_ok_fast 6960 9666 2156 u 10331354160431104 244988067506151 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tier_wtDD_gen (C : ℕ) (hC : 1 ≤ C) {a₁ a₂ w₁ w₂ k : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hw₁ : a₁ * C - 1 ≤ w₁) (hw₂ : a₂ * C - 1 ≤ w₂) (hk : k ≤ a₁ + a₂) :
    k * C - 2 ≤ w₁ + w₂ := by
  have h1 : 1 ≤ a₁ * C := hC.trans (Nat.le_mul_of_pos_left C ha₁)
  have h2 : 1 ≤ a₂ * C := hC.trans (Nat.le_mul_of_pos_left C ha₂)
  have hm : k * C ≤ a₁ * C + a₂ * C := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right C hk
  omega

private theorem tier_wtDD {a₁ a₂ w₁ w₂ k : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hw₁ : a₁ * 128452 - 1 ≤ w₁) (hw₂ : a₂ * 128452 - 1 ≤ w₂) (hk : k ≤ a₁ + a₂) :
    k * 128452 - 2 ≤ w₁ + w₂ :=
  tier_wtDD_gen 128452 (by decide) ha₁ ha₂ hw₁ hw₂ hk


private theorem avoiding_coverDD (req : Request) (x y:ℕ) (xy:x≤y) (yu:y≤req.shape.U) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 2)
    (hJ : req.shape.J < 131071 - 2619) (hU : req.shape.U < K1.p)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179516 2394 req.reserve)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hcov : Cover (Oct86.Check req x y) 2619 2394 ends)
    {h : ℕ} (lo : 2394 ≤ h) (hi : h ≤ 2619)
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
    Lower6960.HelperSource.width_at_height req.bank 179516 2394 h req.reserve lo (by omega) hres hw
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


def resDD : Fin 9 → ℕ := ![183, 199, 219, 237, 252, 266, 276, 224, 232]
def unitsTierDD : Fin 9 → Fin 6 → ℕ :=
  ![![113896, 113896, 112386, 108457, 105423, 100191],
    ![98831, 98831, 97970, 96323, 94201, 91738],
    ![97596, 97596, 97596, 96770, 95296, 93352],
    ![96760, 96760, 96760, 96709, 95918, 94556],
    ![95267, 95267, 95267, 95267, 95173, 94487],
    ![94680, 94680, 94680, 94680, 94680, 94482],
    ![95541, 95541, 95541, 95541, 95541, 95493],
    ![81306, 81306, 78586, 76342, 74433, 72774],
    ![81013, 81013, 78583, 76545, 74790, 73251]]
def seedTierDD : Fin 9 → Fin 6 → ℕ :=
  ![![64, 57, 50, 44, 37, 32],
    ![78, 73, 68, 63, 58, 53],
    ![90, 85, 80, 75, 70, 65],
    ![102, 97, 92, 87, 82, 77],
    ![114, 109, 104, 99, 94, 89],
    ![126, 121, 116, 111, 106, 101],
    ![134, 129, 124, 119, 114, 109],
    ![158, 100, 100, 100, 100, 100],
    ![158, 106, 106, 106, 106, 106]]
def tierDD (a : ℕ) : Fin 6 := ⟨min 5 a, by omega⟩
def bankDD (t : Fin 9) (a : ℕ) : P1_7.Bank :=
  bankS_6960_9666_2156 (unitsTierDD t (tierDD (a-2)))
def seedDD (t : Fin 9) (a : ℕ) : ℕ := seedTierDD t (tierDD (a-4))
def PairEdgeDD (t : Fin 9) (a₁ s₁ a₂ s₂ : ℕ) : Prop :=
  seedDD t (a₁+a₂) ≤ s₁+s₂
def reqDD (t : Fin 9) (i : Fin 6) : Request :=
  ⟨bankDD t (i.val+2), resDD t, i.val+4, 2, (i.val+4)*128452-2, seedTierDD t i⟩

def DDCert (req : Request) : Prop :=
  ∃ x y : ℕ, ∃ ends : List ℕ, x ≤ y ∧ y ≤ req.shape.U ∧
    req.shape.J < 131071 - 2619 ∧ req.shape.U < K1.p ∧
    Lower6960.HelperSource.WidthGuard req.bank 179516 2394 req.reserve ∧
    2 * req.reserve ≤ req.shape.B ∧ Cover (Oct86.Check req x y) 2619 2394 ends

private theorem units_anti : ∀ t : Fin 9, ∀ i j : Fin 6,
    i ≤ j → unitsTierDD t j ≤ unitsTierDD t i := by decide +kernel

private theorem shrinkDD {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {t : Fin 9} {a c : ℕ} (ho : a ≤ c ∨ 7 ≤ c) :
    evaluated Crt word (bankDD t c).shape (Lower6960.HelperSource.cutoffCount (bankDD t c).shape 179516 h (resDD t) - 1) ≤
    evaluated Crt word (bankDD t a).shape (Lower6960.HelperSource.cutoffCount (bankDD t a).shape 179516 h (resDD t) - 1) := by
  refine K1_14_1.evaluated_mono Crt word (s:=(bankDD t c).shape) (s':=(bankDD t a).shape)
    rfl rfl rfl (units_anti t (tierDD (a-2)) (tierDD (c-2)) ?_) le_rfl
  change min 5 (a-2) ≤ min 5 (c-2)
  omega

theorem avoiding_DD_from (t : Fin 9) (cert : ∀ i, DDCert (reqDD t i)) {h : ℕ} (lo : 2394 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hw₁ : jetDegree G₁ * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw)
    (hw₂ : jetDegree G₂ * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (ha₁ : 2 ≤ jetDegree G₁) (ha₂ : 2 ≤ jetDegree G₂)
    (hedge : PairEdgeDD t (jetDegree G₁) (seedDegree G₁) (jetDegree G₂) (seedDegree G₂)) :
    (∃ Q ∈ evaluated Crt word (bankDD t (jetDegree G₁)).shape (Lower6960.HelperSource.cutoffCount (bankDD t (jetDegree G₁)).shape 179516 h (resDD t) - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word (bankDD t (jetDegree G₂)).shape (Lower6960.HelperSource.cutoffCount (bankDD t (jetDegree G₂)).shape 179516 h (resDD t) - 1), ¬ G₂ ∣ Q) := by

  let i := tierDD (jetDegree G₁ + jetDegree G₂ - 4)
  have ii : i.val = min 5 (jetDegree G₁ + jetDegree G₂ - 4) := rfl
  have hd : i.val + 4 ≤ jetDegree G₁ + jetDegree G₂ := by omega
  have hs : seedTierDD t i ≤ seedDegree G₁ + seedDegree G₂ := hedge
  have hw := tier_wtDD (by omega : 1 ≤ jetDegree G₁) (by omega : 1 ≤ jetDegree G₂) hw₁ hw₂ hd
  obtain ⟨x,y,ends,xy,yu,hJ,hU,hW,hR,hcov⟩ := cert i
  rcases avoiding_coverDD (reqDD t i) x y xy yu ends (bankS_6960_9666_2156_ok _) rfl
      hJ hU hW hR hcov lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hd hw hs with
    ⟨Q,hQ,hg⟩ | ⟨Q,hQ,hg⟩
  · exact Or.inl ⟨Q, shrinkDD Crt word (t:=t) (a:=jetDegree G₁) (c:=i.val+2) (by omega) hQ, hg⟩
  · exact Or.inr ⟨Q, shrinkDD Crt word (t:=t) (a:=jetDegree G₂) (c:=i.val+2) (by omega) hQ, hg⟩

#print axioms avoiding_DD_from

end
end Koala6978.Band78A1.PairBanks
