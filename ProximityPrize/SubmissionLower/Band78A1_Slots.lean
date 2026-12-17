import ProximityPrize.SubmissionLower.Short136
import ProximityPrize.SubmissionLower.AxisBuild88
import ProximityPrize.SubmissionLower.Axis88
import ProximityPrize.SubmissionLower.Band78A1_ProfBridge
import ProximityPrize.SubmissionLower.Band78A1_HelperForbid

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.Slots
noncomputable section
open Koala6978.Band78A1.WideData (Ext allShape allCopies axBox)

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966 PhysicalWindow
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape evaluated_mono MarkResidues nodeL)
open K1_14_2 (toJet UsesSeed jetMarkHom eval_toJet)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word contact_at_mark)
open DifferentialContact (Native)
open PrefixRows (Common)
open Koala6978.Band78A1.Helper5
  (bankAt helperBank helperReserve helperU helperCutoff helperSub
   helper_rect_nonzero helper_rect_not_two helper_cutoff_fit helper_rect_common_caps)
open Koala6978.Band78A1.WideData (freeShape copies)
open Koala6978.Band78A1.WideShrink
  (Profile AxisSlot88 HelperSlot Rows free_rows_with_contact native_mono)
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
      (wtConst : jetDegree G * 128368 - 1 ≤
        RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)

def classifyHelper {h : ℕ} (lo81 : 2401 ≤ h) (hi : h ≤ 2703) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5) : HelperKind Crt word k :=
  have lo : 2401 ≤ h := by omega
  if hex : ∃ G : Jet, Common (helperSub Crt word k) G then
    let G := Classical.choose hex
    let com : Common (helperSub Crt word k) G := Classical.choose_spec hex
    have hiAll : h ≤ 34105 := hi.trans (by decide)
    have hcaps := helper_rect_common_caps k Crt word lo hi com.1 com.2.2.1 com.2.1 com.2.2.2
    have hprime : Prime G := Prefix6969MiddleTransfer.prime_of_irred com.1
    let phys : HelperPhysicalModel.Model Crt G :=
      Classical.choice (HelperPhysicalModel.exists_model Crt com.1 com.2.1)
    have hraw : 0 < 131071 - h := by omega
    have hlower := HelperWeightCap.weight_lower phys com.1.ne_zero (131071 - h) hraw
    have hwtConst : jetDegree G * 128368 - 1 ≤
        RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
      rw [hcaps.1] at hlower
      have hend : 128368 ≤ 131071 - h := by omega
      have hm := Nat.mul_le_mul_left (jetDegree G) hend
      rw [Nat.mul_comm (jetDegree G) (131071 - h)] at hm
      omega
    if hjd1 : jetDegree G = 1 then
      have hw1 : 128367 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
        rw [hjd1] at hwtConst; omega
      have hsdCap : seedDegree G ≤ affineCap k :=
        forbid_a1_k lo81 hi Crt word phys k com (by omega) hw1
      .aff G com hprime hcaps.1 hjd1 hsdCap
    else
      have hjd2 : 2 ≤ jetDegree G := by omega
      have hjd7 : jetDegree G ≤ 7 := hcaps.2.2.1
      have hsd1 : 1 ≤ seedDegree G := hcaps.2.2.2
      have hsdLt : seedDegree G < forbidCutoff k (jetDegree G) :=
        forbid_helper lo hi Crt word phys k com hjd2 hjd7 hwtConst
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
    {P : Ext → Jet}
    {s s' : Shape} {r r' : ℕ}
    (sl : HelperSlot F P s r)
    (hB : s.B ≤ s'.B) (hJ : s.J ≤ s'.J) (hU : s.U ≤ s'.U) (hr : r' ≤ r) :
    HelperSlot F P s' r' where
  V := sl.V
  full := {
    exception := sl.full.exception
    kind := sl.full.kind
    free := sl.full.free
    helper := sl.full.helper
    helper_mem := sl.full.helper_mem
    helper_ne := sl.full.helper_ne
    free_ne := sl.full.free_ne
    stripped := sl.full.stripped
    free_caps := sl.full.free_caps
    moving_caps := fun i =>
      let hts := timesShape_le (allCopies i) hB hJ hU
      rowCaps_mono hts.1 hts.2.1 hts.2.2 (sl.full.moving_caps i)
    no_moving := sl.full.no_moving
    contacts := sl.full.contacts
  }
  contact := fun γ hγ H hH => native_mono (Nat.add_le_add_right hr 1) (sl.contact γ hγ H hH)
  free_ax := sl.free_ax
  helper_ax := fun ax => (sl.helper_ax ax).trans (Oct86.side_le hU)

structure SlotData {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) where
  hk : ∀ k : Fin 5, HelperKind Crt word k
  canon : Fin 5 → Jet
  hcanon : ∀ k : Fin 5, (hk k).CanonProp (canon k)
  nonaffSpec : ∀ k : Fin 5, (hk k).isNonaff →
    ∃ (phys : HelperPhysicalModel.Model Crt (canon k)),
      Prime (canon k) ∧ (canon k).natDegree = 1 ∧
      2 ≤ jetDegree (canon k) ∧ jetDegree (canon k) ≤ 7 ∧
      1 ≤ seedDegree (canon k) ∧ seedDegree (canon k) < forbidCutoff k (jetDegree (canon k)) ∧
      jetDegree (canon k) * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw

private def slotOfRaw {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Ext → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (allShape i))
    (pax : ∀ i (ax : Fin 2), (Koala6978.ShaveS2Core.axisRowMap ax (P i)).degreeOf 0 ≤ axBox i ax)
    (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (k : Fin 5) (hk : HelperKind Crt (word M) k) (ex : Jet) (hc : hk.CanonProp ex) :
    ∃ sl : HelperSlot F P (helperBank k).shape (helperReserve k), sl.full.exception = ex := by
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
  let m := profKillMask pid
  if k.val = 0 ∧ (m &&& 1) = 0 then ⟨0, by decide⟩
  else if k.val ≤ 1 ∧ (m &&& 2) = 0 then ⟨1, by decide⟩
  else if k.val ≤ 2 ∧ (m &&& 4) = 0 then ⟨2, by decide⟩
  else if k.val ≤ 3 ∧ (m &&& 8) = 0 then ⟨3, by decide⟩
  else ⟨4, by decide⟩

private theorem prof_slot_fits (pid : ProfId) (k : Fin 5) :
    let s := (bankAt (slotSource pid k) (slotBaseU pid (slotSource pid k))).shape
    let s' := (profOf pid).helperShape k
    s.B ≤ s'.B ∧ s.J ≤ s'.J ∧ s.U ≤ s'.U ∧ helperReserve k ≤ helperReserve (slotSource pid k) ∧
    (((31 - profKillMask pid) >>> (slotSource pid k).val) &&& 1 = 1) := by
  cases pid <;> fin_cases k <;> decide


private theorem has89 (pid:ProfId) (j:Fin 5) : (profOf pid).usesTier j →
    slotSource pid j = j ∧
    ((profOf pid).tr j).val = slotTier pid j ∧
    let a:=(profOf pid).helperShape j
    let b:=(Layer89.deck j ((profOf pid).tr j)).shape
    a.m=b.m ∧ a.B=b.B ∧ a.J=b.J ∧ a.U=b.U := by
  cases pid <;> fin_cases j <;> decide

private theorem eq89 {s t:K1_14.Shape} (b:s.m=t.m ∧ s.B=t.B ∧ s.J=t.J ∧ s.U=t.U):s=t:=by
  cases s
  cases t
  simp_all

private theorem axisLimitSource (pid:ProfId) :
    (profOf pid).xLimit =
      if ((profDpMask pid >>> (4:ℕ)) &&& 1) == 1 then 47699
      else if ((profHvyMask pid >>> (4:ℕ)) &&& 1) == 1 then 55350
      else if ((profNaMask pid >>> (4:ℕ)) &&& 1) == 1 then 63240
      else 145000 := by
  cases pid <;> decide

private theorem slotFourSource (pid:ProfId) : slotSource pid 4 = 4 := by
  cases pid <;> decide

theorem buildRows_general {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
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
      sl.full.exception = sd.canon k := by
    intro k
    unfold slotBaseU slotTier
    by_cases h3 : (((profDpMask pid >>> k.val) &&& 1) == 1) = true
    · rw [if_pos h3]
      obtain ⟨hna, hdp⟩ := hDp k (beq_iff_eq.mp h3)
      obtain ⟨phys, _, _, _, _, sd1, _, hwt⟩ := sd.nonaffSpec k hna
      exact HelperSlot.ofShrunk P nz pcaps pax k (dpU k) (by fin_cases k <;> decide) lo hi noPole residues
        (shr_deep k lo hi Crt (word M) phys (hcom k hna) sd1 hwt hdp)
    · rw [if_neg h3]
      by_cases h2 : (((profHvyMask pid >>> k.val) &&& 1) == 1) = true
      · rw [if_pos h2]
        obtain ⟨hna, hhv⟩ := hHvy k (beq_iff_eq.mp h2)
        obtain ⟨phys, _, _, _, _, sd1, _, hwt⟩ := sd.nonaffSpec k hna
        exact HelperSlot.ofShrunk P nz pcaps pax k (hvyU k) (by fin_cases k <;> decide) lo hi noPole residues
          (shr_heavy k lo hi Crt (word M) phys (hcom k hna) sd1 hwt hhv)
      · rw [if_neg h2]
        by_cases h1 : (((profNaMask pid >>> k.val) &&& 1) == 1) = true
        · rw [if_pos h1]
          have hna := hNa k (beq_iff_eq.mp h1)
          obtain ⟨phys, _, _, jd2, _, sd1, _, hwt⟩ := sd.nonaffSpec k hna
          have hw2 : 2 * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
            exact (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128368 jd2) 1).trans hwt
          exact HelperSlot.ofShrunk P nz pcaps pax k (naU k) (by fin_cases k <;> decide) lo hi noPole residues
            (shr_na k lo hi Crt (word M) phys (hcom k hna) jd2 sd1 hw2)
        · rw [if_neg h1]
          exact slotOfRaw P nz pcaps pax lo hi noPole residues k (sd.hk k) (sd.canon k) (sd.hcanon k)
  choose baseSl hbaseEx using mkBase
  let sl : ∀ k : Fin 5, HelperSlot F P ((profOf pid).helperShape k) (helperReserve k) := fun k =>
    let hfit := prof_slot_fits pid k
    widenHelperSlot (baseSl (slotSource pid k)) hfit.1 hfit.2.1 hfit.2.2.1 hfit.2.2.2.1
  have mkAxis : ∀ ax:Fin 2, ∃ a : AxisSlot88 F P ax (profOf pid).xLimit, a.full.exception = sd.canon 4 := by
    intro ax
    rw [axisLimitSource]
    by_cases h3 : (((profDpMask pid >>> (4:ℕ)) &&& 1) == 1) = true
    · rw [if_pos h3]
      obtain ⟨hna, hdp⟩ := hDp 4 (beq_iff_eq.mp h3)
      obtain ⟨phys, _, _, _, _, sd1, _, hwt⟩ := sd.nonaffSpec 4 hna
      exact AxisSlot88.ofKnown P nz pcaps pax ax 47699 lo hi noPole residues
        (Axis88.shr_deep ax lo hi Crt (word M) phys (hcom 4 hna) sd1 hwt hdp)
    · rw [if_neg h3]
      by_cases h2 : (((profHvyMask pid >>> (4:ℕ)) &&& 1) == 1) = true
      · rw [if_pos h2]
        obtain ⟨hna, hhv⟩ := hHvy 4 (beq_iff_eq.mp h2)
        obtain ⟨phys, _, _, _, _, sd1, _, hwt⟩ := sd.nonaffSpec 4 hna
        exact AxisSlot88.ofKnown P nz pcaps pax ax 55350 lo hi noPole residues
          (Axis88.shr_heavy ax lo hi Crt (word M) phys (hcom 4 hna) sd1 hwt hhv)
      · rw [if_neg h2]
        by_cases h1 : (((profNaMask pid >>> (4:ℕ)) &&& 1) == 1) = true
        · rw [if_pos h1]
          have hna := hNa 4 (beq_iff_eq.mp h1)
          obtain ⟨phys, _, _, jd2, _, sd1, _, hwt⟩ := sd.nonaffSpec 4 hna
          have hw2 : 2 * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
            exact (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128368 jd2) 1).trans hwt
          exact AxisSlot88.ofKnown P nz pcaps pax ax 63240 lo hi noPole residues
            (Axis88.shr_na ax lo hi Crt (word M) phys (hcom 4 hna) jd2 sd1 hw2)
        · rw [if_neg h1]
          obtain ⟨a,ae⟩:=slotOfRaw P nz pcaps pax lo hi noPole residues 4 (sd.hk 4) (sd.canon 4) (sd.hcanon 4)
          exact ⟨AxisSlot88.ofRaw a ax,ae⟩
  choose axis aeq using mkAxis
  have same (ax:Fin 2) : (axis ax).full.exception = (sl 4).out.exception := by
    have e:(sl 4).out.exception=sd.canon (slotSource pid 4):=hbaseEx (slotSource pid 4)
    rw [slotFourSource] at e
    exact (aeq ax).trans e.symm
  have key (j:Fin 5) (act:(profOf pid).usesTier j) :
      (profOf pid).helperShape j=(Layer89.deck j ((profOf pid).tr j)).shape ∧
      Layer89.Key Crt (word M) j ((profOf pid).tr j) (sl j).out.exception:=by
    obtain ⟨eq,tier,shape⟩:=has89 pid j act
    refine ⟨eq89 shape,?_⟩
    have exc:(sl j).out.exception=sd.canon (slotSource pid j):=hbaseEx (slotSource pid j)
    rw [exc,eq]
    unfold slotTier at tier
    split at tier
    next hd =>
      obtain ⟨hna,hdp⟩:=hDp j (beq_iff_eq.mp hd)
      obtain ⟨_,_,s,_,_,su,_⟩:=sd.nonaffSpec j hna
      rw [show (profOf pid).tr j=3 from Fin.ext tier]
      exact Layer89.deep_key (hcom j hna) s su hdp
    split at tier
    next hh =>
      obtain ⟨hna,hvy⟩:=hHvy j (beq_iff_eq.mp hh)
      obtain ⟨_,_,s,_,_,su,_⟩:=sd.nonaffSpec j hna
      rw [show (profOf pid).tr j=2 from Fin.ext tier]
      exact Layer89.heavy_key (hcom j hna) s su hvy
    split at tier
    next hp =>
      have hna:=hNa j (beq_iff_eq.mp hp)
      obtain ⟨_,_,s,b,_,su,_⟩:=sd.nonaffSpec j hna
      rw [show (profOf pid).tr j=1 from Fin.ext tier]
      exact Layer89.main_key (hcom j hna) b s su
    exact Or.inl (Fin.ext tier)
  refine ⟨Rows.ofSlots (profOf pid) (profValid pid) P hPcon sl axis same lo hi noPole residues key, fun k => ?_⟩
  exact ⟨slotSource pid k, (prof_slot_fits pid k).2.2.2.2, hbaseEx (slotSource pid k)⟩

theorem buildRows135 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (sd : SlotData Crt (word M)) (pid : ProfId)
    (bit2 : ((profDpMask pid >>> (2:Fin 5).val) &&& 1) = 1)
    {G:Jet} (physG : HelperPhysicalModel.Model Crt G)
    (comG : Common (evaluated Crt (word M) (bankAt 2 (dpU 2)).shape (helperCutoff 2 M.overhead.toNat)) G)
    (slG : G.natDegree=1) (seG : 1 ≤ seedDegree G)
    (wtG : jetDegree G * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) physG.raw)
    (deepG : IsDeep (jetDegree G) (seedDegree G))
    (hNa : ∀ k : Fin 5, k ≠ 2 → ((profNaMask pid >>> k.val) &&& 1) = 1 → (sd.hk k).isNonaff)
    (hHvy : ∀ k : Fin 5, k ≠ 2 → ((profHvyMask pid >>> k.val) &&& 1) = 1 →
      (sd.hk k).isNonaff ∧ IsHeavy (jetDegree (sd.canon k)) (seedDegree (sd.canon k)))
    (hDp : ∀ k : Fin 5, k ≠ 2 → ((profDpMask pid >>> k.val) &&& 1) = 1 →
      (sd.hk k).isNonaff ∧ IsDeep (jetDegree (sd.canon k)) (seedDegree (sd.canon k))) :
    ∃ R : Rows (profOf pid) F Crt,
      ∀ k : Fin 5, ∃ k' : Fin 5,
        (((31 - profKillMask pid) >>> k'.val) &&& 1 = 1) ∧
        (R.slot k).out.exception = (if k' = 2 then G else sd.canon k') := by
  obtain ⟨P, nz, pcaps, pax, hPcon⟩ := free_rows_with_contact F Crt lo hi noPole residues
  have hcom (k : Fin 5) (hna : (sd.hk k).isNonaff) : Common (helperSub Crt (word M) k) (sd.canon k) := by
    have hc := sd.hcanon k
    cases h : sd.hk k <;> rw [h] at hc hna
    · exact False.elim hna
    · exact False.elim hna
    · exact hc
  have mkBase : ∀ k : Fin 5, ∃ sl : HelperSlot F P (bankAt k (slotBaseU pid k)).shape (helperReserve k),
      sl.full.exception = (if k = 2 then G else sd.canon k) := by
    intro k
    unfold slotBaseU slotTier
    by_cases kt : k = 2
    · subst k
      rw [if_pos (beq_iff_eq.mpr bit2),if_pos rfl]
      exact HelperSlot.ofShrunk P nz pcaps pax 2 (dpU 2) (by decide) lo hi noPole residues
        (Koala6978.Band78A1.HelperForbid.shr_deep135 lo hi Crt (word M) physG comG seG wtG deepG)
    rw [if_neg kt]
    by_cases h3 : (((profDpMask pid >>> k.val) &&& 1) == 1) = true
    · rw [if_pos h3]
      obtain ⟨hna, hdp⟩ := hDp k kt (beq_iff_eq.mp h3)
      obtain ⟨phys, _, _, _, _, sd1, _, hwt⟩ := sd.nonaffSpec k hna
      exact HelperSlot.ofShrunk P nz pcaps pax k (dpU k) (by fin_cases k <;> decide) lo hi noPole residues
        (shr_deep k lo hi Crt (word M) phys (hcom k hna) sd1 hwt hdp)
    · rw [if_neg h3]
      by_cases h2 : (((profHvyMask pid >>> k.val) &&& 1) == 1) = true
      · rw [if_pos h2]
        obtain ⟨hna, hhv⟩ := hHvy k kt (beq_iff_eq.mp h2)
        obtain ⟨phys, _, _, _, _, sd1, _, hwt⟩ := sd.nonaffSpec k hna
        exact HelperSlot.ofShrunk P nz pcaps pax k (hvyU k) (by fin_cases k <;> decide) lo hi noPole residues
          (shr_heavy k lo hi Crt (word M) phys (hcom k hna) sd1 hwt hhv)
      · rw [if_neg h2]
        by_cases h1 : (((profNaMask pid >>> k.val) &&& 1) == 1) = true
        · rw [if_pos h1]
          have hna := hNa k kt (beq_iff_eq.mp h1)
          obtain ⟨phys, _, _, jd2, _, sd1, _, hwt⟩ := sd.nonaffSpec k hna
          have hw2 : 2 * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
            exact (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128368 jd2) 1).trans hwt
          exact HelperSlot.ofShrunk P nz pcaps pax k (naU k) (by fin_cases k <;> decide) lo hi noPole residues
            (shr_na k lo hi Crt (word M) phys (hcom k hna) jd2 sd1 hw2)
        · rw [if_neg h1]
          exact slotOfRaw P nz pcaps pax lo hi noPole residues k (sd.hk k) (sd.canon k) (sd.hcanon k)
  choose baseSl hbaseEx using mkBase
  let sl : ∀ k : Fin 5, HelperSlot F P ((profOf pid).helperShape k) (helperReserve k) := fun k =>
    let hfit := prof_slot_fits pid k
    widenHelperSlot (baseSl (slotSource pid k)) hfit.1 hfit.2.1 hfit.2.2.1 hfit.2.2.2.1
  have mkAxis : ∀ ax:Fin 2, ∃ a : AxisSlot88 F P ax (profOf pid).xLimit, a.full.exception = sd.canon 4 := by
    intro ax
    rw [axisLimitSource]
    by_cases h3 : (((profDpMask pid >>> (4:ℕ)) &&& 1) == 1) = true
    · rw [if_pos h3]
      obtain ⟨hna, hdp⟩ := hDp 4 (by decide) (beq_iff_eq.mp h3)
      obtain ⟨phys, _, _, _, _, sd1, _, hwt⟩ := sd.nonaffSpec 4 hna
      exact AxisSlot88.ofKnown P nz pcaps pax ax 47699 lo hi noPole residues
        (Axis88.shr_deep ax lo hi Crt (word M) phys (hcom 4 hna) sd1 hwt hdp)
    · rw [if_neg h3]
      by_cases h2 : (((profHvyMask pid >>> (4:ℕ)) &&& 1) == 1) = true
      · rw [if_pos h2]
        obtain ⟨hna, hhv⟩ := hHvy 4 (by decide) (beq_iff_eq.mp h2)
        obtain ⟨phys, _, _, _, _, sd1, _, hwt⟩ := sd.nonaffSpec 4 hna
        exact AxisSlot88.ofKnown P nz pcaps pax ax 55350 lo hi noPole residues
          (Axis88.shr_heavy ax lo hi Crt (word M) phys (hcom 4 hna) sd1 hwt hhv)
      · rw [if_neg h2]
        by_cases h1 : (((profNaMask pid >>> (4:ℕ)) &&& 1) == 1) = true
        · rw [if_pos h1]
          have hna := hNa 4 (by decide) (beq_iff_eq.mp h1)
          obtain ⟨phys, _, _, jd2, _, sd1, _, hwt⟩ := sd.nonaffSpec 4 hna
          have hw2 : 2 * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
            exact (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128368 jd2) 1).trans hwt
          exact AxisSlot88.ofKnown P nz pcaps pax ax 63240 lo hi noPole residues
            (Axis88.shr_na ax lo hi Crt (word M) phys (hcom 4 hna) jd2 sd1 hw2)
        · rw [if_neg h1]
          obtain ⟨a,ae⟩:=slotOfRaw P nz pcaps pax lo hi noPole residues 4 (sd.hk 4) (sd.canon 4) (sd.hcanon 4)
          exact ⟨AxisSlot88.ofRaw a ax,ae⟩
  choose axis aeq using mkAxis
  have same (ax:Fin 2) : (axis ax).full.exception = (sl 4).out.exception := by
    have e:(sl 4).out.exception=(if slotSource pid 4=2 then G else sd.canon (slotSource pid 4)):=hbaseEx (slotSource pid 4)
    rw [slotFourSource, if_neg (by decide : (4:Fin 5) ≠ 2)] at e
    exact (aeq ax).trans e.symm
  have key (j:Fin 5) (act:(profOf pid).usesTier j) :
      (profOf pid).helperShape j=(Layer89.deck j ((profOf pid).tr j)).shape ∧
      Layer89.Key Crt (word M) j ((profOf pid).tr j) (sl j).out.exception:=by
    obtain ⟨eq,tier,shape⟩:=has89 pid j act
    refine ⟨eq89 shape,?_⟩
    have exc:(sl j).out.exception=(if slotSource pid j=2 then G else sd.canon (slotSource pid j)):=hbaseEx (slotSource pid j)
    rw [exc,eq]
    unfold slotTier at tier
    by_cases jt : j=2
    · subst j
      rw [if_pos (beq_iff_eq.mpr bit2)] at tier
      rw [if_pos rfl,show (profOf pid).tr 2=3 from Fin.ext tier]
      exact Layer89.deep135_key comG slG seG deepG
    rw [if_neg jt]
    split at tier
    next hd =>
      obtain ⟨hna,hdp⟩:=hDp j jt (beq_iff_eq.mp hd)
      obtain ⟨_,_,s,_,_,su,_⟩:=sd.nonaffSpec j hna
      rw [show (profOf pid).tr j=3 from Fin.ext tier]
      exact Layer89.deep_key (hcom j hna) s su hdp
    split at tier
    next hh =>
      obtain ⟨hna,hvy⟩:=hHvy j jt (beq_iff_eq.mp hh)
      obtain ⟨_,_,s,_,_,su,_⟩:=sd.nonaffSpec j hna
      rw [show (profOf pid).tr j=2 from Fin.ext tier]
      exact Layer89.heavy_key (hcom j hna) s su hvy
    split at tier
    next hp =>
      have hna:=hNa j jt (beq_iff_eq.mp hp)
      obtain ⟨_,_,s,b,_,su,_⟩:=sd.nonaffSpec j hna
      rw [show (profOf pid).tr j=1 from Fin.ext tier]
      exact Layer89.main_key (hcom j hna) b s su
    exact Or.inl (Fin.ext tier)
  refine ⟨Rows.ofSlots (profOf pid) (profValid pid) P hPcon sl axis same lo hi noPole residues key, fun k => ?_⟩
  exact ⟨slotSource pid k, (prof_slot_fits pid k).2.2.2.2, hbaseEx (slotSource pid k)⟩

end
end Koala6978.Band78A1.Slots

