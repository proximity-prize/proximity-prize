import ProximityPrize.SubmissionLower.After86
import ProximityPrize.SubmissionLower.Packet135
import ProximityPrize.SubmissionLower.Band78A1_PieceBridge

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.ProfBridge
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL poleProduct)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family word)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.RescueCore (NormalPiece)
open Koala6978.Band78.CaseI2Core (fitsAnyBookS2)
open Koala6978.Band78A1.WideData (terminalShape)
open Koala6978.Band78A1.WideShrink (Profile Rows)
open Koala6978.Band78A1.WideProfiles
open Koala6978.Band78A1.RescueSpecs (booksS2 bonus_packet135 count_of_fitsAnyBookS2)
open Koala6978.Band78A1.RescueTables (ProfId profParams four135)
open _root_.Band78A1
open scoped Classical

theorem count135 (pid : ProfId) (ok : four135 pid = true) {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows (profOf pid) F Crt) (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G:Jet} (wit : Layer89.Bonus135.Witness Crt (word M) G)
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt terminalShape
      (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0 ∨ ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hfit : let (pc, dc, _, oC, sC) := profParams pid
      fitsAnyBookS2 booksS2 pc dc 4300 oC sC feeP eP vP = true) :
    Γ.card ≤ 274739400000000000 :=
by
  unfold four135 at ok
  rcases of_decide_eq_true ok with rfl | rfl | rfl | rfl
  · exact count_of_fitsAnyBookS2 F Crt lo hi noPoleProd residues
      (bonus_packet135 R lo hi noPoleBlock residues Early80.p_1_1_1_0_0_v.cert Early80.p_1_1_1_0_0_v.total wit P) hfit
  · exact count_of_fitsAnyBookS2 F Crt lo hi noPoleProd residues
      (bonus_packet135 R lo hi noPoleBlock residues Early80.pk2_4_4_0_0_v.cert Early80.pk2_4_4_0_0_v.total wit P) hfit
  · exact count_of_fitsAnyBookS2 F Crt lo hi noPoleProd residues
      (bonus_packet135 R lo hi noPoleBlock residues Early80.pk1_8_8_8_0_r134_v.cert Early80.pk1_8_8_8_0_r134_v.total wit P) hfit
  · exact count_of_fitsAnyBookS2 F Crt lo hi noPoleProd residues
      (bonus_packet135 R lo hi noPoleBlock residues Early80.pk1_6_6_6_0_v.cert Early80.pk1_6_6_6_0_v.total wit P) hfit
end
end Koala6978.Band78A1.ProfBridge

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.PieceBridge
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open Koala6978.Band78.RescueCore (NormalPiece)
open Koala6978.Band78A1.WideData (terminalShape)
open Koala6978.Band78A1.Helper5 (helperBank helperCutoff helperReserve helperSub)
open Koala6978.Band78A1.HelperForbid (IsHeavy IsDeep)
open Koala6978.Band78A1.RescuePlans
  (StageId stageOfId envShape avoids_helper_res0 avoids_helper_resR
   earlyAt normAt numEarly numNorm earlyAt_ok normAt_ok early_card_of_entry normal_piece_of_entry)
open Koala6978.Band78A1.RescueTables
  (ChoiceRec smaxMask heavyMinOf isDeepOf soloRule stageAllowedTight entryOk choiceRecOk lwFeeFor
   lightPerA lightKeyOk light_all_ok heavyIvls heavyKeyOk heavy_all_ok)
open Koala6978.Band78A1.LowWeight (lwSeed lwThresh lwFee low_count)
open Koala6978.Mid80.NewSmall (smallCap seed_zero_card_le)
open scoped Classical

open Koala6978.Band78A1.Helper5 (bankAt)
open Koala6978.Band78A1.RescueTables
open Koala6978.Band78.RescueSpecsCore (normal_piece_of_spec)

private theorem modes135 (i : Fin 5) (a:ℕ) (s:StageId) :
    onStage135 i a s = stageOfId a s ∨
    (i.val ≠ 0 ∧ ∃ n ≤ helperReserve i, onStage135 i a s = (bankAt i (smallU135 i),n)) := by
  cases s with
  | hR k =>
    by_cases h : i.val ≠ 0 ∧ k=i
    · exact Or.inr ⟨h.1,_,le_rfl,by rw [onStage135, if_pos h]⟩
    · exact Or.inl (by rw [onStage135, if_neg h])
  | h0 k =>
    by_cases h : i.val ≠ 0 ∧ k=i
    · exact Or.inr ⟨h.1,0,Nat.zero_le _,by rw [onStage135, if_pos h]⟩
    · exact Or.inl (by rw [onStage135, if_neg h])
  | wd | dd | solo _ => exact Or.inl rfl

theorem bits135 :
    list135.all (fun r => !(r.i.val == 2) || (((profDpMask r.q >>> (2:Fin 5).val) &&& 1) == 1)) = true := by
  decide +kernel

theorem bit135 {r:Bonus135} (mem:r∈list135) (hi:r.i.val=2) :
    ((profDpMask r.q >>> (2:Fin 5).val) &&& 1) = 1 := by
  have b:=List.all_eq_true.mp bits135 r mem
  simpa only [hi,beq_self_eq_true,Bool.not_true,Bool.false_or,beq_iff_eq] using b

theorem piece135 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (r : Bonus135) (good : good135 r = true)
    (ha : jetDegree G = r.e.a) (hl : r.l ≤ seedDegree G) (hh : seedDegree G ≤ r.e.s)
    (hH : ∀ k : Fin 5, (((31-r.sm) >>> k.val) &&& 1) = 1 → ∃ Q ∈ helperSub Crt (word M) k, ¬ G ∣ Q)
    (avoid : r.i.val ≠ 0 → ∃ Q ∈ evaluated Crt (word M) (bankAt r.i (smallU135 r.i)).shape
      (helperCutoff r.i M.overhead.toNat), ¬ G ∣ Q) :
    Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) r.free.f1 r.free.e1 r.free.v1) := by
  unfold good135 at good
  rw [Bool.and_eq_true] at good
  obtain ⟨hok,hal⟩:=good
  refine normal_piece_of_spec (by decide : envShape.J ≤ envShape.B) (by decide) F Crt r.spec hok lo hi noPole residues prime slope ha.le hh ?_
  intro st hst
  change st ∈ r.e.ids.map (onStage135 r.i r.e.a) at hst
  obtain ⟨sid, hsid, eq⟩ := List.mem_map.mp hst
  subst st
  have base := avoids_stageAllowedTight lo hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
    (31-r.sm) false false false r.e.a r.l ha hl hH (by simp) (by simp) (by simp) (by simp) (by simp)
    (List.all_eq_true.mp hal sid hsid)
  rcases modes135 r.i r.e.a sid with eq|⟨nz,n,hn,eq⟩
  · rw [eq]; exact base
  rw [eq]
  have cut : (bankAt r.i (smallU135 r.i)).shape.m = (helperBank r.i).shape.m := by
    generalize r.i=i; fin_cases i <;>rfl
  obtain ⟨Q,hQ,hnd⟩:=avoid nz
  have b : helperCutoff r.i M.overhead.toNat ≤ HelperSource.cutoffCount (bankAt r.i (smallU135 r.i)).shape 179497 M.overhead.toNat n - 1 := by
    unfold helperCutoff HelperSource.cutoffCount
    rw [cut]
    exact Nat.sub_le_sub_right (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hn) _) _
  exact ⟨Q,K1_14_1.evaluated_mono Crt (word M) rfl rfl rfl le_rfl b hQ,hnd⟩
end
end Koala6978.Band78A1.PieceBridge
