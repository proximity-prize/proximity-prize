import ProximityPrize.SubmissionLower.Band78A1_ProfBridge
import ProximityPrize.SubmissionLower.Band78A1_HelperForbid

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.Slots
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966 PhysicalWindow
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape evaluated_mono MarkResidues nodeL)
open K1_14_2 (toJet UsesSeed jetMarkHom eval_toJet)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry594 (Model Family word contact_at_mark)
open DifferentialContact (Native)
open PrefixRows (Common)
open Koala6978.Band78A1.Helper5
  (bankAt helperBank helperReserve helperU helperCutoff helperSub
   helper_rect_nonzero helper_rect_not_two helper_cutoff_fit helper_rect_common_caps)
open Koala6978.Band78A1.WideData (freeShape copies)
open Koala6978.Band78A1.WideShrink
  (Profile HelperSlot Rows free_rows_with_contact native_mono)
open Koala6978.Band78A1.HelperForbid
  (forbidCutoff affineCap forbid_a1_k forbid_helper naU hvyU dpU IsHeavy IsDeep shr_na shr_heavy shr_deep)
open Koala6978.Band78A1.RescueTables
  (ProfId profNaMask profHvyMask profDpMask profKillMask)
open Koala6978.Band78A1.ProfBridge (profOf profValid)
open scoped Classical BigOperators

inductive HelperKind {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5) where
  | unit
      (hno : ∀ Q : Jet, ¬ Common (helperSub Crt word k) Q)
  | aff (G : Jet)
      (com : Common (helperSub Crt word k) G)
      (prime : Prime G) (slope : G.natDegree = 1) (jd1 : jetDegree G = 1)
      (sdCap : seedDegree G ≤ affineCap k)
  | nonaff (G : Jet) (phys : HelperPhysicalModel.Model Crt G)
      (com : Common (helperSub Crt word k) G)
      (prime : Prime G) (slope : G.natDegree = 1)
      (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7)
      (sd1 : 1 ≤ seedDegree G) (sdLt : seedDegree G < forbidCutoff k (jetDegree G))
      (wtConst : jetDegree G * 128556 - 1 ≤
        RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)

def classifyHelper {h : ℕ} (lo81 : 2400 ≤ h) (hi : h ≤ 2500) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5) : HelperKind Crt word k :=
  have lo : 2400 ≤ h := by omega
  if hex : ∃ G : Jet, Common (helperSub Crt word k) G then
    let G := Classical.choose hex
    let com : Common (helperSub Crt word k) G := Classical.choose_spec hex
    have hiAll : h ≤ 34007 := hi.trans (by decide)
    have hcaps := helper_rect_common_caps k Crt word (le_trans (by decide : 2399 ≤ 2400) lo) hiAll com.1 com.2.2.1 com.2.1 com.2.2.2
    have hprime : Prime G := Prefix6969MiddleTransfer.prime_of_irred com.1
    let phys : HelperPhysicalModel.Model Crt G :=
      Classical.choice (HelperPhysicalModel.exists_model Crt com.1 com.2.1)
    have hraw : 0 < 131071 - h := by omega
    have hlower := HelperWeightCap.weight_lower phys com.1.ne_zero (131071 - h) hraw
    have hwtConst : jetDegree G * 128556 - 1 ≤
        RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
      rw [hcaps.1] at hlower
      have hend : 128556 ≤ 131071 - h := by omega
      have hm := Nat.mul_le_mul_left (jetDegree G) hend
      rw [Nat.mul_comm (jetDegree G) (131071 - h)] at hm
      omega
    if hjd1 : jetDegree G = 1 then
      have hw1 : 128555 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
        rw [hjd1] at hwtConst; omega
      have hsdCap : seedDegree G ≤ affineCap k :=
        forbid_a1_k (le_trans (by decide : 2399 ≤ 2400) lo81) hi Crt word phys k com (by omega) hw1
      .aff G com hprime hcaps.1 hjd1 hsdCap
    else
      have hjd2 : 2 ≤ jetDegree G := by omega
      have hjd7 : jetDegree G ≤ 7 := hcaps.2.2.1
      have hsd1 : 1 ≤ seedDegree G := hcaps.2.2.2
      have hsdLt : seedDegree G < forbidCutoff k (jetDegree G) :=
        forbid_helper (le_trans (by decide : 2399 ≤ 2400) lo) hi Crt word phys k com hjd2 hjd7 hwtConst
      .nonaff G phys com hprime hcaps.1 hjd2 hjd7 hsd1 hsdLt hwtConst
  else
    .unit (fun Q hQ => hex ⟨Q, hQ⟩)

def HelperKind.isNonaff {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L} {k : Fin 5} :
    HelperKind Crt word k → Prop
  | .nonaff .. => True
  | _ => False

def HelperKind.CanonProp {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L} {k : Fin 5}
    (canonEx : Jet) : HelperKind Crt word k → Prop
  | .unit _ => canonEx = 1
  | .aff G .. => canonEx = G
  | .nonaff .. => Common (helperSub Crt word k) canonEx

theorem associated_jetAt_zero {G₁ G₂ : Jet} (h : Associated G₁ G₂) (z : K) (R : Polynomial K) :
    jetAt G₁ z R = 0 ↔ jetAt G₂ z R = 0 := by
  obtain ⟨u, rfl⟩ := h
  rw [← eval_toJet z R G₁, ← eval_toJet z R (G₁ * ↑u)]
  simp only [map_mul, mul_eq_zero]
  have hu : jetMarkHom z R (toJet (↑u : Jet)) ≠ 0 := by
    intro h0
    have h1 : jetMarkHom z R (toJet ((↑u : Jet) * ↑u⁻¹)) = 1 := by simp
    rw [map_mul, map_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  simp [hu]

theorem common_of_associated {V : Submodule K1_14.FX Jet} {G₁ G₂ : Jet}
    (h : Associated G₁ G₂) (h1 : Common V G₁) : Common V G₂ := by
  obtain ⟨u, rfl⟩ := h
  have hirr : Irreducible (G₁ * (↑u : Jet)) := by
    refine ⟨fun hu => h1.1.not_isUnit (isUnit_of_mul_isUnit_left hu), fun a b hab => ?_⟩
    have hmul : G₁ = a * (b * (↑u⁻¹ : Jet)) := by
      calc G₁ = (G₁ * ↑u) * ↑u⁻¹ := by simp
        _ = (a * b) * ↑u⁻¹ := by rw [hab]
        _ = a * (b * ↑u⁻¹) := mul_assoc _ _ _
    rcases h1.1.isUnit_or_isUnit hmul with ha | hb
    · exact Or.inl ha
    · exact Or.inr (isUnit_of_mul_isUnit_left hb)
  have hu0 : (↑u : Jet) ≠ 0 := u.ne_zero
  have hdvd21 : G₁ * (↑u : Jet) ∣ G₁ := ⟨↑u⁻¹, by simp⟩
  refine ⟨hirr, ?_, ?_, fun Q hQ => hdvd21.trans (h1.2.2.2 Q hQ)⟩
  · have hdeg := Polynomial.natDegree_mul h1.1.ne_zero hu0
    have := h1.2.1; omega
  · obtain ⟨j, i, hij⟩ := h1.2.2.1
    by_contra hno
    have h0 : seedDegree (G₁ * (u : Jet)) = 0 :=
      Nat.le_zero.mp ((K1_14_2_2_2_1.seedDegree_le (G₁ * (u : Jet)) 0).2 fun j' i' => by
        by_contra hpos; exact hno ⟨j', i', by omega⟩)
    have h0' : seedDegree G₁ = 0 := by
      have hmul := K1_14_2_2_2_1.seedDegree_mul h1.1.ne_zero hu0
      rw [h0] at hmul; omega
    have hge := (K1_14_2_2_2_1.seedDegree_le G₁ 0).1 (le_of_eq h0') j i
    omega

def hkEx {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L} {k : Fin 5} :
    HelperKind Crt word k → Jet
  | .unit _ => 1
  | .aff G .. => G
  | .nonaff G .. => G

private theorem rowCaps_mono {Q : Jet} {s s' : Shape}
    (hB : s.B ≤ s'.B) (hJ : s.J ≤ s'.J) (hU : s.U ≤ s'.U) (h : RowCaps Q s) : RowCaps Q s' :=
  fun j i hij => let h0 := h j i hij; ⟨h0.1.trans hB, h0.2.1.trans hJ, h0.2.2.trans hU⟩

private theorem timesShape_le {s s' : Shape} (c : ℕ)
    (hB : s.B ≤ s'.B) (hJ : s.J ≤ s'.J) (hU : s.U ≤ s'.U) :
    (HelperPrefix.timesShape c s).B ≤ (HelperPrefix.timesShape c s').B ∧
    (HelperPrefix.timesShape c s).J ≤ (HelperPrefix.timesShape c s').J ∧
    (HelperPrefix.timesShape c s).U ≤ (HelperPrefix.timesShape c s').U :=
  ⟨Nat.mul_le_mul_left c hB, Nat.mul_le_mul_left c hJ, Nat.mul_le_mul_left c hU⟩

def widenHelperSlot {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {P : Fin 25 → Jet}
    {s s' : Shape} {r r' : ℕ}
    (sl : HelperSlot F P s r)
    (hB : s.B ≤ s'.B) (hJ : s.J ≤ s'.J) (hU : s.U ≤ s'.U) (hr : r' ≤ r) :
    HelperSlot F P s' r' where
  V := sl.V
  out := {
    exception := sl.out.exception
    kind := sl.out.kind
    free := sl.out.free
    helper := sl.out.helper
    helper_mem := sl.out.helper_mem
    helper_ne := sl.out.helper_ne
    free_ne := sl.out.free_ne
    stripped := sl.out.stripped
    free_caps := sl.out.free_caps
    moving_caps := fun i =>
      let hts := timesShape_le (copies i) hB hJ hU
      rowCaps_mono hts.1 hts.2.1 hts.2.2 (sl.out.moving_caps i)
    no_moving := sl.out.no_moving
    contacts := sl.out.contacts
  }
  contact := fun γ hγ H hH => native_mono (Nat.add_le_add_right hr 1) (sl.contact γ hγ H hH)
  free_ax := sl.free_ax
  helper_ax := fun ax => (sl.helper_ax ax).trans (Nat.div_le_div_right hU)

structure SlotData {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) where
  hk : ∀ k : Fin 5, HelperKind Crt word k
  canon : Fin 5 → Jet
  hcanon : ∀ k : Fin 5, (hk k).CanonProp (canon k)
  nonaffSpec : ∀ k : Fin 5, (hk k).isNonaff →
    ∃ (phys : HelperPhysicalModel.Model Crt (canon k)),
      Prime (canon k) ∧ (canon k).natDegree = 1 ∧
      2 ≤ jetDegree (canon k) ∧ jetDegree (canon k) ≤ 7 ∧
      1 ≤ seedDegree (canon k) ∧ seedDegree (canon k) < forbidCutoff k (jetDegree (canon k)) ∧
      jetDegree (canon k) * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw

private def slotOfRaw {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 25 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (pax : ∀ i (ax : Fin 2), (Koala6978.ShaveS2Core.axisRowMap ax (P i)).degreeOf 0 ≤ (freeShape i).U / 2)
    (lo : 2400 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2500)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (k : Fin 5) (hk : HelperKind Crt (word M) k) (ex : Jet) (hc : hk.CanonProp ex) :
    ∃ sl : HelperSlot F P (helperBank k).shape (helperReserve k), sl.out.exception = ex := by
  cases hk with
  | unit hno =>
    rw [hc]; exact HelperSlot.ofRawUnit P nz pcaps pax k lo hi noPole residues hno
  | aff G com _ _ _ _ =>
    rw [hc]; exact HelperSlot.ofRawKnown P nz pcaps pax k lo hi noPole residues com
  | nonaff _ _ _ _ _ _ _ _ _ _ =>
    exact HelperSlot.ofRawKnown P nz pcaps pax k lo hi noPole residues hc

-- Exact per-slot shape check helper for all ProfIds
private def slotTier (pid : ProfId) (k : Fin 5) : ℕ :=
  if ((profDpMask pid >>> k.val) &&& 1) == 1 then 3
  else if ((profHvyMask pid >>> k.val) &&& 1) == 1 then 2
  else if ((profNaMask pid >>> k.val) &&& 1) == 1 then 1
  else 0

private def slotBaseU (pid : ProfId) (k : Fin 5) : ℕ :=
  match slotTier pid k with
  | 3 => dpU k
  | 2 => hvyU k
  | 1 => naU k
  | _ => helperU k

private def slotSource (pid : ProfId) (k : Fin 5) : Fin 5 :=
  if profKillMask pid == 1 && k.val == 0 then ⟨1, by decide⟩
  else if profKillMask pid == 2 && k.val == 1 then ⟨2, by decide⟩
  else k

private theorem prof_slot_fits (pid : ProfId) (k : Fin 5) :
    let s := (bankAt (slotSource pid k) (slotBaseU pid (slotSource pid k))).shape
    let s' := (profOf pid).helperShape k
    s.B ≤ s'.B ∧ s.J ≤ s'.J ∧ s.U ≤ s'.U ∧ helperReserve k ≤ helperReserve (slotSource pid k) ∧
    (((31 - profKillMask pid) >>> (slotSource pid k).val) &&& 1 = 1) := by
  cases pid <;> fin_cases k <;> decide

theorem buildRows_general {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2400 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2500)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (sd : SlotData Crt (word M)) (pid : ProfId)
    (hNa : ∀ k : Fin 5, ((profNaMask pid >>> k.val) &&& 1) = 1 → (sd.hk k).isNonaff)
    (hHvy : ∀ k : Fin 5, ((profHvyMask pid >>> k.val) &&& 1) = 1 →
      (sd.hk k).isNonaff ∧ IsHeavy (jetDegree (sd.canon k)) (seedDegree (sd.canon k)))
    (hDp : ∀ k : Fin 5, ((profDpMask pid >>> k.val) &&& 1) = 1 →
      (sd.hk k).isNonaff ∧ IsDeep (jetDegree (sd.canon k)) (seedDegree (sd.canon k))) :
    ∃ R : Rows (profOf pid) F Crt,
      ∀ k : Fin 5, ∃ k' : Fin 5,
        (((31 - profKillMask pid) >>> k'.val) &&& 1 = 1) ∧
        (R.slot k).out.exception = sd.canon k' := by
  obtain ⟨P, nz, pcaps, pax, hPcon⟩ := free_rows_with_contact F Crt lo hi noPole residues
  have hcom (k : Fin 5) (hna : (sd.hk k).isNonaff) : Common (helperSub Crt (word M) k) (sd.canon k) := by
    have hc := sd.hcanon k
    cases h : sd.hk k <;> rw [h] at hc hna
    · exact False.elim hna
    · exact False.elim hna
    · exact hc
  have mkBase : ∀ k : Fin 5, ∃ sl : HelperSlot F P (bankAt k (slotBaseU pid k)).shape (helperReserve k),
      sl.out.exception = sd.canon k := by
    intro k
    unfold slotBaseU slotTier
    by_cases h3 : (((profDpMask pid >>> k.val) &&& 1) == 1) = true
    · rw [if_pos h3]
      obtain ⟨hna, hdp⟩ := hDp k (beq_iff_eq.mp h3)
      obtain ⟨phys, _, _, _, _, sd1, _, hwt⟩ := sd.nonaffSpec k hna
      exact HelperSlot.ofShrunk P nz pcaps pax k (dpU k) (by fin_cases k <;> decide) lo hi noPole residues
        (shr_deep k (le_trans (by decide : 2399 ≤ 2400) lo) hi Crt (word M) phys (hcom k hna) sd1 hwt hdp)
    · rw [if_neg h3]
      by_cases h2 : (((profHvyMask pid >>> k.val) &&& 1) == 1) = true
      · rw [if_pos h2]
        obtain ⟨hna, hhv⟩ := hHvy k (beq_iff_eq.mp h2)
        obtain ⟨phys, _, _, _, _, sd1, _, hwt⟩ := sd.nonaffSpec k hna
        exact HelperSlot.ofShrunk P nz pcaps pax k (hvyU k) (by fin_cases k <;> decide) lo hi noPole residues
          (shr_heavy k (le_trans (by decide : 2399 ≤ 2400) lo) hi Crt (word M) phys (hcom k hna) sd1 hwt hhv)
      · rw [if_neg h2]
        by_cases h1 : (((profNaMask pid >>> k.val) &&& 1) == 1) = true
        · rw [if_pos h1]
          have hna := hNa k (beq_iff_eq.mp h1)
          obtain ⟨phys, _, _, jd2, _, sd1, _, hwt⟩ := sd.nonaffSpec k hna
          have hw2 : 257111 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
            have := Nat.mul_le_mul_right 128556 jd2; omega
          exact HelperSlot.ofShrunk P nz pcaps pax k (naU k) (by fin_cases k <;> decide) lo hi noPole residues
            (shr_na k (le_trans (by decide : 2399 ≤ 2400) lo) hi Crt (word M) phys (hcom k hna) jd2 sd1 hw2)
        · rw [if_neg h1]
          exact slotOfRaw P nz pcaps pax lo hi noPole residues k (sd.hk k) (sd.canon k) (sd.hcanon k)
  choose baseSl hbaseEx using mkBase
  let sl : ∀ k : Fin 5, HelperSlot F P ((profOf pid).helperShape k) (helperReserve k) := fun k =>
    let hfit := prof_slot_fits pid k
    widenHelperSlot (baseSl (slotSource pid k)) hfit.1 hfit.2.1 hfit.2.2.1 hfit.2.2.2.1
  refine ⟨Rows.ofSlots (profOf pid) (profValid pid) P hPcon sl, fun k => ?_⟩
  exact ⟨slotSource pid k, (prof_slot_fits pid k).2.2.2.2, hbaseEx (slotSource pid k)⟩

end
end Koala6978.Band78A1.Slots
