import ProximityPrize.SubmissionLower.Band78A1_RescueTables
import ProximityPrize.SubmissionLower.Band78A1_Wide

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

abbrev zeroSet {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ) (G : Jet) : Finset K :=
  Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)

theorem envShape_eq : envShape = terminalShape := rfl


private theorem allSolo90 (i : Fin 208) : (soloRule i).2.2 = 0 ∧
    ∀ {h : ℕ}, 2415 ≤ h → h ≤ 2659 → ∀ {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
      {G : Jet} (M : HelperPhysicalModel.Model Crt G), Irreducible G → 0 < G.natDegree → UsesSeed G →
      (soloRule i).1 ≤ jetDegree G →
      (soloRule i).1 * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw →
      (soloRule i).2.1 ≤ seedDegree G →
      ∃ Q ∈ evaluated Crt word (RescueSrc.soloBank i).shape
        (Lower6960.HelperSource.cutoffCount (RescueSrc.soloBank i).shape 179516 h (RescueSrc.soloRes i) - 1), ¬ G ∣ Q := by
  fin_cases i
  · exact ⟨rfl, @RescueSrc.av_solo_0⟩
  · exact ⟨rfl, @RescueSrc.av_solo_1⟩
  · exact ⟨rfl, @RescueSrc.av_solo_2⟩
  · exact ⟨rfl, @RescueSrc.av_solo_3⟩
  · exact ⟨rfl, @RescueSrc.av_solo_4⟩
  · exact ⟨rfl, @RescueSrc.av_solo_5⟩
  · exact ⟨rfl, @RescueSrc.av_solo_6⟩
  · exact ⟨rfl, @RescueSrc.av_solo_7⟩
  · exact ⟨rfl, @RescueSrc.av_solo_8⟩
  · exact ⟨rfl, @RescueSrc.av_solo_9⟩
  · exact ⟨rfl, @RescueSrc.av_solo_10⟩
  · exact ⟨rfl, @RescueSrc.av_solo_11⟩
  · exact ⟨rfl, @RescueSrc.av_solo_12⟩
  · exact ⟨rfl, @RescueSrc.av_solo_13⟩
  · exact ⟨rfl, @RescueSrc.av_solo_14⟩
  · exact ⟨rfl, @RescueSrc.av_solo_15⟩
  · exact ⟨rfl, @RescueSrc.av_solo_16⟩
  · exact ⟨rfl, @RescueSrc.av_solo_17⟩
  · exact ⟨rfl, @RescueSrc.av_solo_18⟩
  · exact ⟨rfl, @RescueSrc.av_solo_19⟩
  · exact ⟨rfl, @RescueSrc.av_solo_20⟩
  · exact ⟨rfl, @RescueSrc.av_solo_21⟩
  · exact ⟨rfl, @RescueSrc.av_solo_22⟩
  · exact ⟨rfl, @RescueSrc.av_solo_23⟩
  · exact ⟨rfl, @RescueSrc.av_solo_24⟩
  · exact ⟨rfl, @RescueSrc.av_solo_25⟩
  · exact ⟨rfl, @RescueSrc.av_solo_26⟩
  · exact ⟨rfl, @RescueSrc.av_solo_27⟩
  · exact ⟨rfl, @RescueSrc.av_solo_28⟩
  · exact ⟨rfl, @RescueSrc.av_solo_29⟩
  · exact ⟨rfl, @RescueSrc.av_solo_30⟩
  · exact ⟨rfl, @RescueSrc.av_solo_31⟩
  · exact ⟨rfl, @RescueSrc.av_solo_32⟩
  · exact ⟨rfl, @RescueSrc.av_solo_33⟩
  · exact ⟨rfl, @RescueSrc.av_solo_34⟩
  · exact ⟨rfl, @RescueSrc.av_solo_35⟩
  · exact ⟨rfl, @RescueSrc.av_solo_36⟩
  · exact ⟨rfl, @RescueSrc.av_solo_37⟩
  · exact ⟨rfl, @RescueSrc.av_solo_38⟩
  · exact ⟨rfl, @RescueSrc.av_solo_39⟩
  · exact ⟨rfl, @RescueSrc.av_solo_40⟩
  · exact ⟨rfl, @RescueSrc.av_solo_41⟩
  · exact ⟨rfl, @RescueSrc.av_solo_42⟩
  · exact ⟨rfl, @RescueSrc.av_solo_43⟩
  · exact ⟨rfl, @RescueSrc.av_solo_44⟩
  · exact ⟨rfl, @RescueSrc.av_solo_45⟩
  · exact ⟨rfl, @RescueSrc.av_solo_46⟩
  · exact ⟨rfl, @RescueSrc.av_solo_47⟩
  · exact ⟨rfl, @RescueSrc.av_solo_48⟩
  · exact ⟨rfl, @RescueSrc.av_solo_49⟩
  · exact ⟨rfl, @RescueSrc.av_solo_50⟩
  · exact ⟨rfl, @RescueSrc.av_solo_51⟩
  · exact ⟨rfl, @RescueSrc.av_solo_52⟩
  · exact ⟨rfl, @RescueSrc.av_solo_53⟩
  · exact ⟨rfl, @RescueSrc.av_solo_54⟩
  · exact ⟨rfl, @RescueSrc.av_solo_55⟩
  · exact ⟨rfl, @RescueSrc.av_solo_56⟩
  · exact ⟨rfl, @RescueSrc.av_solo_57⟩
  · exact ⟨rfl, @RescueSrc.av_solo_58⟩
  · exact ⟨rfl, @RescueSrc.av_solo_59⟩
  · exact ⟨rfl, @RescueSrc.av_solo_60⟩
  · exact ⟨rfl, @RescueSrc.av_solo_61⟩
  · exact ⟨rfl, @RescueSrc.av_solo_62⟩
  · exact ⟨rfl, @RescueSrc.av_solo_63⟩
  · exact ⟨rfl, @RescueSrc.av_solo_64⟩
  · exact ⟨rfl, @RescueSrc.av_solo_65⟩
  · exact ⟨rfl, @RescueSrc.av_solo_66⟩
  · exact ⟨rfl, @RescueSrc.av_solo_67⟩
  · exact ⟨rfl, @RescueSrc.av_solo_68⟩
  · exact ⟨rfl, @RescueSrc.av_solo_69⟩
  · exact ⟨rfl, @RescueSrc.av_solo_70⟩
  · exact ⟨rfl, @RescueSrc.av_solo_71⟩
  · exact ⟨rfl, @RescueSrc.av_solo_72⟩
  · exact ⟨rfl, @RescueSrc.av_solo_73⟩
  · exact ⟨rfl, @RescueSrc.av_solo_74⟩
  · exact ⟨rfl, @RescueSrc.av_solo_75⟩
  · exact ⟨rfl, @RescueSrc.av_solo_76⟩
  · exact ⟨rfl, @RescueSrc.av_solo_77⟩
  · exact ⟨rfl, @RescueSrc.av_solo_78⟩
  · exact ⟨rfl, @RescueSrc.av_solo_79⟩
  · exact ⟨rfl, @RescueSrc.av_solo_80⟩
  · exact ⟨rfl, @RescueSrc.av_solo_81⟩
  · exact ⟨rfl, @RescueSrc.av_solo_82⟩
  · exact ⟨rfl, @RescueSrc.av_solo_83⟩
  · exact ⟨rfl, @RescueSrc.av_solo_84⟩
  · exact ⟨rfl, @RescueSrc.av_solo_85⟩
  · exact ⟨rfl, @RescueSrc.av_solo_86⟩
  · exact ⟨rfl, @RescueSrc.av_solo_87⟩
  · exact ⟨rfl, @RescueSrc.av_solo_88⟩
  · exact ⟨rfl, @RescueSrc.av_solo_89⟩
  · exact ⟨rfl, @RescueSrc.av_solo_90⟩
  · exact ⟨rfl, @RescueSrc.av_solo_91⟩
  · exact ⟨rfl, @RescueSrc.av_solo_92⟩
  · exact ⟨rfl, @RescueSrc.av_solo_93⟩
  · exact ⟨rfl, @RescueSrc.av_solo_94⟩
  · exact ⟨rfl, @RescueSrc.av_solo_95⟩
  · exact ⟨rfl, @RescueSrc.av_solo_96⟩
  · exact ⟨rfl, @RescueSrc.av_solo_97⟩
  · exact ⟨rfl, @RescueSrc.av_solo_98⟩
  · exact ⟨rfl, @RescueSrc.av_solo_99⟩
  · exact ⟨rfl, @RescueSrc.av_solo_100⟩
  · exact ⟨rfl, @RescueSrc.av_solo_101⟩
  · exact ⟨rfl, @RescueSrc.av_solo_102⟩
  · exact ⟨rfl, @RescueSrc.av_solo_103⟩
  · exact ⟨rfl, @RescueSrc.av_solo_104⟩
  · exact ⟨rfl, @RescueSrc.av_solo_105⟩
  · exact ⟨rfl, @RescueSrc.av_solo_106⟩
  · exact ⟨rfl, @RescueSrc.av_solo_107⟩
  · exact ⟨rfl, @RescueSrc.av_solo_108⟩
  · exact ⟨rfl, @RescueSrc.av_solo_109⟩
  · exact ⟨rfl, @RescueSrc.av_solo_110⟩
  · exact ⟨rfl, @RescueSrc.av_solo_111⟩
  · exact ⟨rfl, @RescueSrc.av_solo_112⟩
  · exact ⟨rfl, @RescueSrc.av_solo_113⟩
  · exact ⟨rfl, @RescueSrc.av_solo_114⟩
  · exact ⟨rfl, @RescueSrc.av_solo_115⟩
  · exact ⟨rfl, @RescueSrc.av_solo_116⟩
  · exact ⟨rfl, @RescueSrc.av_solo_117⟩
  · exact ⟨rfl, @RescueSrc.av_solo_118⟩
  · exact ⟨rfl, @RescueSrc.av_solo_119⟩
  · exact ⟨rfl, @RescueSrc.av_solo_120⟩
  · exact ⟨rfl, @RescueSrc.av_solo_121⟩
  · exact ⟨rfl, @RescueSrc.av_solo_122⟩
  · exact ⟨rfl, @RescueSrc.av_solo_123⟩
  · exact ⟨rfl, @RescueSrc.av_solo_124⟩
  · exact ⟨rfl, @RescueSrc.av_solo_125⟩
  · exact ⟨rfl, @RescueSrc.av_solo_126⟩
  · exact ⟨rfl, @RescueSrc.av_solo_127⟩
  · exact ⟨rfl, @RescueSrc.av_solo_128⟩
  · exact ⟨rfl, @RescueSrc.av_solo_129⟩
  · exact ⟨rfl, @RescueSrc.av_solo_130⟩
  · exact ⟨rfl, @RescueSrc.av_solo_131⟩
  · exact ⟨rfl, @RescueSrc.av_solo_132⟩
  · exact ⟨rfl, @RescueSrc.av_solo_133⟩
  · exact ⟨rfl, @RescueSrc.av_solo_134⟩
  · exact ⟨rfl, @RescueSrc.av_solo_135⟩
  · exact ⟨rfl, @RescueSrc.av_solo_136⟩
  · exact ⟨rfl, @RescueSrc.av_solo_137⟩
  · exact ⟨rfl, @RescueSrc.av_solo_138⟩
  · exact ⟨rfl, @RescueSrc.av_solo_139⟩
  · exact ⟨rfl, @RescueSrc.av_solo_140⟩
  · exact ⟨rfl, @RescueSrc.av_solo_141⟩
  · exact ⟨rfl, @RescueSrc.av_solo_142⟩
  · exact ⟨rfl, @RescueSrc.av_solo_143⟩
  · exact ⟨rfl, @RescueSrc.av_solo_144⟩
  · exact ⟨rfl, @RescueSrc.av_solo_145⟩
  · exact ⟨rfl, @RescueSrc.av_solo_146⟩
  · exact ⟨rfl, @RescueSrc.av_solo_147⟩
  · exact ⟨rfl, @RescueSrc.av_solo_148⟩
  · exact ⟨rfl, @RescueSrc.av_solo_149⟩
  · exact ⟨rfl, @RescueSrc.av_solo_150⟩
  · exact ⟨rfl, @RescueSrc.av_solo_151⟩
  · exact ⟨rfl, @RescueSrc.av_solo_152⟩
  · exact ⟨rfl, @RescueSrc.av_solo_153⟩
  · exact ⟨rfl, @RescueSrc.av_solo_154⟩
  · exact ⟨rfl, @RescueSrc.av_solo_155⟩
  · exact ⟨rfl, @RescueSrc.av_solo_156⟩
  · exact ⟨rfl, @RescueSrc.av_solo_157⟩
  · exact ⟨rfl, @RescueSrc.av_solo_158⟩
  · exact ⟨rfl, @RescueSrc.av_solo_159⟩
  · exact ⟨rfl, @RescueSrc.av_solo_160⟩
  · exact ⟨rfl, @RescueSrc.av_solo_161⟩
  · exact ⟨rfl, @RescueSrc.av_solo_162⟩
  · exact ⟨rfl, @RescueSrc.av_solo_163⟩
  · exact ⟨rfl, @RescueSrc.av_solo_164⟩
  · exact ⟨rfl, @RescueSrc.av_solo_165⟩
  · exact ⟨rfl, @RescueSrc.av_solo_166⟩
  · exact ⟨rfl, @RescueSrc.av_solo_167⟩
  · exact ⟨rfl, @RescueSrc.av_solo_168⟩
  · exact ⟨rfl, @RescueSrc.av_solo_169⟩
  · exact ⟨rfl, @RescueSrc.av_solo_170⟩
  · exact ⟨rfl, @RescueSrc.av_solo_171⟩
  · exact ⟨rfl, @RescueSrc.av_solo_172⟩
  · exact ⟨rfl, @RescueSrc.av_solo_173⟩
  · exact ⟨rfl, @RescueSrc.av_solo_174⟩
  · exact ⟨rfl, @RescueSrc.av_solo_175⟩
  · exact ⟨rfl, @RescueSrc.av_solo_176⟩
  · exact ⟨rfl, @RescueSrc.av_solo_177⟩
  · exact ⟨rfl, @RescueSrc.av_solo_178⟩
  · exact ⟨rfl, @RescueSrc.av_solo_179⟩
  · exact ⟨rfl, @RescueSrc.av_solo_180⟩
  · exact ⟨rfl, @RescueSrc.av_solo_181⟩
  · exact ⟨rfl, @RescueSrc.av_solo_182⟩
  · exact ⟨rfl, @RescueSrc.av_solo_183⟩
  · exact ⟨rfl, @RescueSrc.av_solo_184⟩
  · exact ⟨rfl, @RescueSrc.av_solo_185⟩
  · exact ⟨rfl, @RescueSrc.av_solo_186⟩
  · exact ⟨rfl, @RescueSrc.av_solo_187⟩
  · exact ⟨rfl, @RescueSrc.av_solo_188⟩
  · exact ⟨rfl, @RescueSrc.av_solo_189⟩
  · exact ⟨rfl, @RescueSrc.av_solo_190⟩
  · exact ⟨rfl, @RescueSrc.av_solo_191⟩
  · exact ⟨rfl, @RescueSrc.av_solo_192⟩
  · exact ⟨rfl, @RescueSrc.av_solo_193⟩
  · exact ⟨rfl, @RescueSrc.av_solo_194⟩
  · exact ⟨rfl, @RescueSrc.av_solo_195⟩
  · exact ⟨rfl, @RescueSrc.av_solo_196⟩
  · exact ⟨rfl, @RescueSrc.av_solo_197⟩
  · exact ⟨rfl, @RescueSrc.av_solo_198⟩
  · exact ⟨rfl, @RescueSrc.av_solo_199⟩
  · exact ⟨rfl, @RescueSrc.av_solo_200⟩
  · exact ⟨rfl, @RescueSrc.av_solo_201⟩
  · exact ⟨rfl, @RescueSrc.av_solo_202⟩
  · exact ⟨rfl, @RescueSrc.av_solo_203⟩
  · exact ⟨rfl, @RescueSrc.av_solo_204⟩
  · exact ⟨rfl, @RescueSrc.av_solo_205⟩
  · exact ⟨rfl, @RescueSrc.av_solo_206⟩
  · exact ⟨rfl, @RescueSrc.av_solo_207⟩

theorem avoids_stageAllowedTight {h : ℕ} (lo : 2415 ≤ h) (hi : h ≤ 2659)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (amask : ℕ) (useWD useDD allowS2 : Bool)
    (a slo : ℕ) (ha : jetDegree G = a) (hslo : slo ≤ seedDegree G)
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 → ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q)
    (hWD : useWD = true →
      ∃ Q ∈ evaluated Crt word (PairBanks.bankW90 (jetDegree G)).shape
        (Lower6960.HelperSource.cutoffCount (PairBanks.bankW90 (jetDegree G)).shape 179516 h PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : useDD = true →
      ∃ Q ∈ evaluated Crt word (PairBanks.bankD90 (jetDegree G)).shape
        (Lower6960.HelperSource.cutoffCount (PairBanks.bankD90 (jetDegree G)).shape 179516 h PairBanks.resDDeep - 1), ¬ G ∣ Q)
    (hS2_31 : allowS2 = true → a = 2 → slo = 31 →
      288872 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hS2_36 : allowS2 = true → a = 2 → slo = 36 →
      287581 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hS2_42 : allowS2 = true → a = 2 → (slo = 42 ∨ slo = 45) →
      285817 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    {sid : StageId} (hal : stageAllowedTight amask useWD useDD a slo allowS2 sid = true) :
    ∃ Q ∈ evaluated Crt word (stageOfId a sid).1.shape
      (Lower6960.HelperSource.cutoffCount (stageOfId a sid).1.shape 179516 h (stageOfId a sid).2 - 1), ¬ G ∣ Q := by
  have hirr : Irreducible G := prime.irreducible
  have hsl : 0 < G.natDegree := by omega
  have hus : UsesSeed G := by
    by_contra hno
    have h0 : seedDegree G = 0 :=
      Nat.le_zero.mp ((K1_14_2_2_2_1.seedDegree_le G 0).2 fun j' i' => by
        by_contra hpos; exact hno ⟨j', i', by omega⟩)
    omega
  have hw_of (d : ℕ) (hd : d ≤ jetDegree G) : d * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128412 hd) 1).trans wtConst
  cases sid with
  | h0 k => exact avoids_helper_res0 (hi.trans (by decide)) Crt word k (hH k (by simpa [stageAllowedTight] using hal))
  | hR k => exact avoids_helper_resR Crt word k (hH k (by simpa [stageAllowedTight] using hal))
  | wd => simpa only [stageOfId, ha] using hWD (by simpa [stageAllowedTight] using hal)
  | dd => simpa only [stageOfId, ha] using hDD (by simpa [stageAllowedTight] using hal)
  | solo idx =>

    obtain ⟨tier, av⟩ := allSolo90 idx
    have chk : (soloRule idx).1 ≤ a ∧ (soloRule idx).2.1 ≤ slo := by
      rcases he : soloRule idx with ⟨ar, sr, t⟩
      rw [he] at tier
      change t = 0 at tier
      subst t
      dsimp only [stageAllowedTight] at hal
      rw [he] at hal
      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
    have d : (soloRule idx).1 ≤ jetDegree G := ha ▸ chk.1
    exact av lo hi Crt word phys hirr hsl hus d (hw_of _ d) (chk.2.trans hslo)

theorem piece_of_entryOk {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2415 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2659)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    {amask : ℕ} {useWD useDD allowS2 : Bool} {a slo shi k idx f e v : ℕ}
    (hok : entryOk amask useWD useDD allowS2 a slo shi k idx f e v = true)
    (ha : jetDegree G = a) (hslo : slo ≤ seedDegree G) (hshi : seedDegree G ≤ shi)
    (hH : ∀ j : Fin 5, ((amask >>> j.val) &&& 1) = 1 → ∃ Q ∈ helperSub Crt (word M) j, ¬ G ∣ Q)
    (hWD : useWD = true →
      ∃ Q ∈ evaluated Crt (word M) (PairBanks.bankW90 (jetDegree G)).shape
        (Lower6960.HelperSource.cutoffCount (PairBanks.bankW90 (jetDegree G)).shape 179516 M.overhead.toNat PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : useDD = true →
      ∃ Q ∈ evaluated Crt (word M) (PairBanks.bankD90 (jetDegree G)).shape
        (Lower6960.HelperSource.cutoffCount (PairBanks.bankD90 (jetDegree G)).shape 179516 M.overhead.toNat PairBanks.resDDeep - 1), ¬ G ∣ Q)
    (hS2_31 : allowS2 = true → a = 2 → slo = 31 →
      288872 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hS2_36 : allowS2 = true → a = 2 → slo = 36 →
      287581 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hS2_42 : allowS2 = true → a = 2 → (slo = 42 ∨ slo = 45) →
      285817 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw) :
    Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) f e v) := by
  unfold entryOk at hok
  by_cases hk0 : (k == 0) = true
  · rw [if_pos hk0] at hok
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, List.all_eq_true] at hok
    obtain ⟨hidx, ⟨⟨⟨⟨⟨hea, hes⟩, hcap⟩, he0⟩, hv0⟩, hall⟩⟩ := hok
    have hcard := early_card_of_entry F Crt (by omega) hi noPole residues prime slope (earlyAt idx)
      (earlyAt_ok (by omega)) jd2 (by omega) (by omega) (fun sid hsid => by
        rw [hea]
        exact avoids_stageAllowedTight (by omega) hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
          amask useWD useDD allowS2 a slo ha hslo hH hWD hDD hS2_31 hS2_36 hS2_42 (hall sid hsid))
    exact ⟨(NormalPiece.ofCard F Crt terminalShape (hcard.trans hcap)).mono Subset.rfl le_rfl (by omega) (by omega)⟩
  · rw [if_neg hk0] at hok
    by_cases hk1 : (k == 1) = true
    · rw [if_pos hk1] at hok
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, List.all_eq_true] at hok
      obtain ⟨hidx, ⟨⟨⟨⟨⟨hea, hes⟩, hf⟩, he⟩, hv⟩, hall⟩⟩ := hok
      obtain ⟨P⟩ := normal_piece_of_entry F Crt (by omega) hi noPole residues prime slope (normAt idx)
        (normAt_ok (by omega)) jd2 (by omega) (by omega) (fun sid hsid => by
          rw [hea]
          exact avoids_stageAllowedTight (by omega) hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
            amask useWD useDD allowS2 a slo ha hslo hH hWD hDD hS2_31 hS2_36 hS2_42 (hall sid hsid))
      rw [envShape_eq] at P
      exact ⟨P.mono Subset.rfl hf he hv⟩
    · rw [if_neg hk1] at hok
      by_cases hk2 : (k == 2) = true
      · rw [if_pos hk2] at hok
        simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hok
        obtain ⟨⟨⟨⟨⟨⟨⟨ha2, ha7⟩, hi1⟩, hi55⟩, hsi⟩, hcap⟩, he0⟩, hv0⟩ := hok
        have hcard := seed_zero_card_le F (filter_subset _ _) Crt (by omega) hi noPole residues
          ha2 ha7 hi1 (hi55.trans (by decide)) prime slope ha (hshi.trans hsi) (fun γ hγ => (mem_filter.mp hγ).2)
        exact ⟨(NormalPiece.ofCard F Crt terminalShape (hcard.trans hcap)).mono Subset.rfl le_rfl (by omega) (by omega)⟩
      · rw [if_neg hk2] at hok; cases hok

theorem piece_of_lowWeight {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2415 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2659)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1) (ha2 : jetDegree G = 2)
    (i : Fin 4) (hcap : seedDegree G ≤ lwSeed i)
    (hlow : RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw < lwThresh i) :
    Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) (lwFee i) 0 0) := by
  have hcard := low_count F (filter_subset _ _) (by omega) hi noPole
    (fun γ hγ => residues γ (filter_subset _ _ hγ)) phys prime slope ha2 i hcap hlow
    (fun γ hγ => (mem_filter.mp hγ).2)
  exact ⟨NormalPiece.ofCard F Crt terminalShape hcard⟩

theorem isDeepOf_eq_true_iff {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) :
    isDeepOf a s = true ↔ IsDeep a s := by
  unfold isDeepOf IsDeep
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
  constructor <;> intro h <;> omega

theorem heavyMinOf_le_iff {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) :
    heavyMinOf a ≤ s ↔ IsHeavy a s := by
  interval_cases a <;> simp only [heavyMinOf, IsHeavy] <;> constructor <;> intro h <;> omega

theorem piece_of_choiceRec_direct {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2415 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2659)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    {amask : ℕ} {useWD useDD allowS2 : Bool} {iv : ChoiceRec}
    (hok : choiceRecOk amask useWD useDD allowS2 iv = true)
    (hnlw : iv.isLW = false)
    (ha : jetDegree G = iv.a) (hslo : iv.slo ≤ seedDegree G) (hshi : seedDegree G ≤ iv.shi)
    (hH : ∀ j : Fin 5, ((amask >>> j.val) &&& 1) = 1 → ∃ Q ∈ helperSub Crt (word M) j, ¬ G ∣ Q)
    (hWD : useWD = true →
      ∃ Q ∈ evaluated Crt (word M) (PairBanks.bankW90 (jetDegree G)).shape
        (Lower6960.HelperSource.cutoffCount (PairBanks.bankW90 (jetDegree G)).shape 179516 M.overhead.toNat PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : useDD = true →
      ∃ Q ∈ evaluated Crt (word M) (PairBanks.bankD90 (jetDegree G)).shape
        (Lower6960.HelperSource.cutoffCount (PairBanks.bankD90 (jetDegree G)).shape 179516 M.overhead.toNat PairBanks.resDDeep - 1), ¬ G ∣ Q)
    (hS2_31 : allowS2 = true → iv.a = 2 → iv.slo = 31 →
      288872 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hS2_36 : allowS2 = true → iv.a = 2 → iv.slo = 36 →
      287581 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hS2_42 : allowS2 = true → iv.a = 2 → (iv.slo = 42 ∨ iv.slo = 45) →
      285817 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw) :
    Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv.f1 iv.e1 iv.v1) ∧
    (iv.has2 = true → Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv.f2 iv.e2 iv.v2)) := by
  unfold choiceRecOk at hok
  rw [hnlw] at hok
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
  refine ⟨piece_of_entryOk F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst hok.1 ha hslo hshi hH hWD hDD hS2_31 hS2_36 hS2_42, fun hh2 => ?_⟩
  have hok2 : entryOk amask useWD useDD allowS2 iv.a iv.slo iv.shi iv.k2 iv.id2 iv.f2 iv.e2 iv.v2 = true := by
    rcases hok.2 with h | h
    · rw [hh2] at h; cases h
    · exact h
  exact piece_of_entryOk F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst hok2 ha hslo hshi hH hWD hDD hS2_31 hS2_36 hS2_42

private theorem piece_of_ivls_aux {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2415 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2659)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    {amask : ℕ} {useWD useDD : Bool} {ivls : List ChoiceRec}
    (hall : ∀ iv ∈ ivls, choiceRecOk amask useWD useDD (ivls.any (fun lw => lw.isLW && lw.a == iv.a && lw.slo == iv.slo && lw.shi == iv.shi)) iv = true)
    {iv : ChoiceRec} (hmem : iv ∈ ivls) (hnlw : iv.isLW = false)
    (ha : jetDegree G = iv.a) (hslo : iv.slo ≤ seedDegree G) (hshi : seedDegree G ≤ iv.shi)
    (hH : ∀ j : Fin 5, ((amask >>> j.val) &&& 1) = 1 → ∃ Q ∈ helperSub Crt (word M) j, ¬ G ∣ Q)
    (hWD : useWD = true →
      ∃ Q ∈ evaluated Crt (word M) (PairBanks.bankW90 (jetDegree G)).shape
        (Lower6960.HelperSource.cutoffCount (PairBanks.bankW90 (jetDegree G)).shape 179516 M.overhead.toNat PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : useDD = true →
      ∃ Q ∈ evaluated Crt (word M) (PairBanks.bankD90 (jetDegree G)).shape
        (Lower6960.HelperSource.cutoffCount (PairBanks.bankD90 (jetDegree G)).shape 179516 M.overhead.toNat PairBanks.resDDeep - 1), ¬ G ∣ Q) :
    ∃ iv' ∈ ivls, iv'.a = jetDegree G ∧ iv'.slo ≤ seedDegree G ∧ seedDegree G ≤ iv'.shi ∧
      (iv'.isLW = false → iv' = iv) ∧
      Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv'.f1 iv'.e1 iv'.v1) ∧
      (iv'.has2 = true → Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv'.f2 iv'.e2 iv'.v2)) := by
  let hasLW := ivls.any (fun lw => lw.isLW && lw.a == iv.a && lw.slo == iv.slo && lw.shi == iv.shi)
  by_cases hLW : hasLW = true
  · obtain ⟨lw, hlw_mem, hlw_cond⟩ := List.any_eq_true.mp hLW
    simp only [Bool.and_eq_true, beq_iff_eq] at hlw_cond
    obtain ⟨⟨⟨hlw_is, hlw_a⟩, hlw_slo⟩, hlw_shi⟩ := hlw_cond
    have hlw_ok := hall lw hlw_mem
    unfold choiceRecOk at hlw_ok
    rw [hlw_is] at hlw_ok
    simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, Bool.not_eq_true'] at hlw_ok
    obtain ⟨⟨⟨⟨⟨⟨hlwa2, hcases⟩, _⟩, hfee⟩, he0⟩, hv0⟩, hnh2⟩ := hlw_ok
    let W := RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw
    rcases hcases with (⟨hs31, hle35⟩ | ⟨hs36, hle41⟩) | ⟨hs42, hle48⟩
    · by_cases hlt : W < 288872
      · obtain ⟨P⟩ := piece_of_lowWeight F Crt (by omega) hi noPole residues phys prime slope (by omega) ⟨0, by decide⟩ (by change seedDegree G ≤ 35; omega) (by simpa [lwThresh, W] using hlt)
        have hf_eq : lwFee ⟨0, by decide⟩ ≤ lw.f1 := by unfold lwFeeFor at hfee; simpa [Nat.ble_eq, hle35] using hfee
        exact ⟨lw, hlw_mem, by omega, by omega, by omega, (fun h => by rw [hlw_is] at h; cases h), ⟨P.mono Subset.rfl hf_eq (Nat.zero_le _) (Nat.zero_le _)⟩, (fun h => by rw [hnh2] at h; cases h)⟩
      · have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst (hall iv hmem) hnlw ha hslo hshi hH hWD hDD (fun _ _ _ => by dsimp [W] at hlt; omega) (fun _ _ h => by omega) (fun _ _ h => by omega)
        exact ⟨iv, hmem, ha.symm, hslo, hshi, fun _ => rfl, hp.1, hp.2⟩
    · by_cases hlt : W < 287581
      · obtain ⟨P⟩ := piece_of_lowWeight F Crt (by omega) hi noPole residues phys prime slope (by omega) ⟨1, by decide⟩ (by change seedDegree G ≤ 41; omega) (by simpa [lwThresh, W] using hlt)
        have hgt35 : ¬ lw.shi ≤ 35 := by omega
        have hf_eq : lwFee ⟨1, by decide⟩ ≤ lw.f1 := by unfold lwFeeFor at hfee; rw [ite_eq_right (by simpa [Nat.ble_eq] using hgt35), ite_eq_left (by simpa [Nat.ble_eq] using hle41)] at hfee; exact hfee
        exact ⟨lw, hlw_mem, by omega, by omega, by omega, (fun h => by rw [hlw_is] at h; cases h), ⟨P.mono Subset.rfl hf_eq (Nat.zero_le _) (Nat.zero_le _)⟩, (fun h => by rw [hnh2] at h; cases h)⟩
      · have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst (hall iv hmem) hnlw ha hslo hshi hH hWD hDD (fun _ _ h => by omega) (fun _ _ _ => by dsimp [W] at hlt; omega) (fun _ _ h => by omega)
        exact ⟨iv, hmem, ha.symm, hslo, hshi, fun _ => rfl, hp.1, hp.2⟩
    · by_cases hlt : W < 285817
      · obtain ⟨P⟩ := piece_of_lowWeight F Crt (by omega) hi noPole residues phys prime slope (by omega) ⟨2, by decide⟩ (by change seedDegree G ≤ 48; omega) (by simpa [lwThresh, W] using hlt)
        have hgt35 : ¬ lw.shi ≤ 35 := by omega
        have hgt41 : ¬ lw.shi ≤ 41 := by omega
        have hf_eq : lwFee ⟨2, by decide⟩ ≤ lw.f1 := by unfold lwFeeFor at hfee; rw [ite_eq_right (by simpa [Nat.ble_eq] using hgt35), ite_eq_right (by simpa [Nat.ble_eq] using hgt41), ite_eq_left (by simpa [Nat.ble_eq] using hle48)] at hfee; exact hfee
        exact ⟨lw, hlw_mem, by omega, by omega, by omega, (fun h => by rw [hlw_is] at h; cases h), ⟨P.mono Subset.rfl hf_eq (Nat.zero_le _) (Nat.zero_le _)⟩, (fun h => by rw [hnh2] at h; cases h)⟩
      · have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst (hall iv hmem) hnlw ha hslo hshi hH hWD hDD (fun _ _ h => by omega) (fun _ _ h => by omega) (fun _ _ _ => by dsimp [W] at hlt; omega)
        exact ⟨iv, hmem, ha.symm, hslo, hshi, fun _ => rfl, hp.1, hp.2⟩
  · have hLWf : hasLW = false := Bool.eq_false_iff.mpr hLW
    have hok' := hall iv hmem
    change choiceRecOk amask useWD useDD hasLW iv = true at hok'
    rw [hLWf] at hok'
    have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst hok' hnlw ha hslo hshi hH hWD hDD (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    exact ⟨iv, hmem, ha.symm, hslo, hshi, fun _ => rfl, hp.1, hp.2⟩

theorem choiceRec_of_light {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2415 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2659)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hNotHvy : ¬ IsHeavy (jetDegree G) (seedDegree G))
    (amask : ℕ) (h1 : 1 ≤ amask) (h30 : amask ≤ 30)
    (hsmax : seedDegree G ≤ smaxMask (31 - amask) (jetDegree G))
    (hH : ∀ j : Fin 5, ((amask >>> j.val) &&& 1) = 1 → ∃ Q ∈ helperSub Crt (word M) j, ¬ G ∣ Q) :
    ∃ iv ∈ lightPerA amask false false,
      iv.a = jetDegree G ∧ iv.slo ≤ seedDegree G ∧ seedDegree G ≤ iv.shi ∧
      (iv.isLW = false → ¬ (iv.a = 2 ∧ (iv.slo = 31 ∨ iv.slo = 36 ∨ (iv.slo = 42 ∨ iv.slo = 45)))) ∧
      Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv.f1 iv.e1 iv.v1) ∧
      (iv.has2 = true → Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv.f2 iv.e2 iv.v2)) := by
  have ham_m : amask ∈ (List.range 30).map (· + 1) := List.mem_map.mpr ⟨amask - 1, List.mem_range.mpr (by omega), by omega⟩
  have hkey := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp light_all_ok amask ham_m) false (by simp)) false (by simp)
  have hne : (lightPerA amask false false).isEmpty = false := by
    cases h : (lightPerA amask false false).isEmpty
    · rfl
    · simp [h] at hkey
  rw [hne] at hkey; simp only [Bool.false_eq_true, ↓reduceIte] at hkey
  unfold lightKeyOk at hkey; simp only [Bool.and_eq_true, List.all_eq_true] at hkey
  have ha_mem : jetDegree G ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) := by interval_cases (jetDegree G) <;> simp
  have hlt_hmin : seedDegree G < heavyMinOf (jetDegree G) := by
    by_contra hge; exact hNotHvy ((heavyMinOf_le_iff jd2 jd7 sd1).mp (by omega))
  have hcov := hkey.2 (jetDegree G) ha_mem (seedDegree G - 1) (List.mem_range.mpr (by omega))
  obtain ⟨iv, hiv_mem, hiv_c⟩ := List.any_eq_true.mp hcov
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.ble_eq] at hiv_c
  have h1s : seedDegree G - 1 + 1 = seedDegree G := by omega
  rw [h1s] at hiv_c
  obtain ⟨iv', hiv', ha', hslo', hshi', _, hp1, hp2⟩ := piece_of_ivls_aux F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst
    hkey.1 hiv_mem hiv_c.1.1.1 hiv_c.1.1.2.symm hiv_c.1.2 hiv_c.2 hH (fun h => by cases h) (fun h => by cases h)
  refine ⟨iv', hiv', ha', hslo', hshi', fun _ hbad => ?_, hp1, hp2⟩
  have : heavyMinOf 2 = 15 := rfl
  have h2 : jetDegree G = 2 := by omega
  rw [h2] at hlt_hmin
  omega

theorem choiceRec_of_heavy {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2415 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2659)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128412 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hHvy : IsHeavy (jetDegree G) (seedDegree G))
    (amask : ℕ) (h1 : 1 ≤ amask) (h30 : amask ≤ 30)
    (hsmax : seedDegree G ≤ smaxMask (31 - amask) (jetDegree G))
    (hH : ∀ j : Fin 5, ((amask >>> j.val) &&& 1) = 1 → ∃ Q ∈ helperSub Crt (word M) j, ¬ G ∣ Q) :
    let idp := isDeepOf (jetDegree G) (seedDegree G)
    ∃ iv ∈ heavyIvls amask false false idp,
      iv.a = jetDegree G ∧ iv.slo ≤ seedDegree G ∧ seedDegree G ≤ iv.shi ∧
      (iv.isLW = false → (heavyIvls amask false false idp).any (fun lw => lw.isLW && lw.a == iv.a && lw.slo == iv.slo && lw.shi == iv.shi) = true →
        (iv.a = 2 → iv.slo = 31 → 288872 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw) ∧
        (iv.a = 2 → iv.slo = 36 → 287581 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw) ∧
        (iv.a = 2 → (iv.slo = 42 ∨ iv.slo = 45) → 285817 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)) ∧
      Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv.f1 iv.e1 iv.v1) ∧
      (iv.has2 = true → Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv.f2 iv.e2 iv.v2)) := by
  intro idp
  have hne : (heavyIvls amask false false idp).isEmpty = false := by
    by_cases h15 : amask ≤ 15
    · have hm : amask ∈ (List.range 15).map (· + 1) := List.mem_map.mpr ⟨amask - 1, List.mem_range.mpr (by omega), by omega⟩
      have h := List.all_eq_true.mp (List.all_eq_true.mp (by decide : ((List.range 15).map (· + 1)).all (fun am => [false, true].all (fun idp => !(heavyIvls am false false idp).isEmpty)) = true) amask hm) idp (by simp)
      simpa using h
    · have hm : amask ∈ (List.range 15).map (· + 16) := List.mem_map.mpr ⟨amask - 16, List.mem_range.mpr (by omega), by omega⟩
      have h := List.all_eq_true.mp (List.all_eq_true.mp (by decide : ((List.range 15).map (· + 16)).all (fun am => [false, true].all (fun idp => !(heavyIvls am false false idp).isEmpty)) = true) amask hm) idp (by simp)
      simpa using h
  have hkey := heavy_all_ok amask false false idp h1 h30 hne
  unfold heavyKeyOk at hkey; simp only [Bool.and_eq_true, List.all_eq_true] at hkey
  have ha_mem : jetDegree G ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) := by interval_cases (jetDegree G) <;> simp
  have hge_hmin : heavyMinOf (jetDegree G) ≤ seedDegree G := (heavyMinOf_le_iff jd2 jd7 sd1).mpr hHvy
  have hcov0 := hkey.2 (jetDegree G) ha_mem
  have hble : Nat.ble (heavyMinOf (jetDegree G)) (smaxMask (31 - amask) (jetDegree G)) = true := Nat.ble_eq.mpr (hge_hmin.trans hsmax)
  rw [if_pos hble] at hcov0
  have hcov := List.all_eq_true.mp hcov0 (seedDegree G - heavyMinOf (jetDegree G)) (List.mem_range.mpr (by omega))
  have hadd : heavyMinOf (jetDegree G) + (seedDegree G - heavyMinOf (jetDegree G)) = seedDegree G := by omega
  rw [hadd] at hcov; simp only [idp, beq_self_eq_true, ↓reduceIte] at hcov
  obtain ⟨iv, hiv_mem, hiv_c⟩ := List.any_eq_true.mp hcov
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.ble_eq] at hiv_c
  let hasLW := (heavyIvls amask false false idp).any (fun lw => lw.isLW && lw.a == iv.a && lw.slo == iv.slo && lw.shi == iv.shi)
  let W := RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw
  by_cases hLW : hasLW = true
  · obtain ⟨lw, hlw_mem, hlw_cond⟩ := List.any_eq_true.mp hLW
    simp only [Bool.and_eq_true, beq_iff_eq] at hlw_cond
    obtain ⟨⟨⟨hlw_is, hlw_a⟩, hlw_slo⟩, hlw_shi⟩ := hlw_cond
    have hlw_ok := hkey.1 lw hlw_mem
    unfold choiceRecOk at hlw_ok; rw [hlw_is] at hlw_ok
    simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, Bool.not_eq_true'] at hlw_ok
    obtain ⟨⟨⟨⟨⟨⟨hlwa2, hcases⟩, _⟩, hfee⟩, he0⟩, hv0⟩, hnh2⟩ := hlw_ok
    rcases hcases with (⟨hs31, hle35⟩ | ⟨hs36, hle41⟩) | ⟨hs42, hle48⟩
    · by_cases hlt : W < 288872
      · obtain ⟨P⟩ := piece_of_lowWeight F Crt (by omega) hi noPole residues phys prime slope (by omega) ⟨0, by decide⟩ (by change seedDegree G ≤ 35; omega) (by simpa [lwThresh, W] using hlt)
        have hf_eq : lwFee ⟨0, by decide⟩ ≤ lw.f1 := by unfold lwFeeFor at hfee; simpa [Nat.ble_eq, hle35] using hfee
        exact ⟨lw, hlw_mem, by omega, by omega, by omega, (fun h _ => by rw [hlw_is] at h; cases h), ⟨P.mono Subset.rfl hf_eq (Nat.zero_le _) (Nat.zero_le _)⟩, (fun h => by rw [hnh2] at h; cases h)⟩
      · have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst (hkey.1 iv hiv_mem) hiv_c.1.1.1 hiv_c.1.1.2.symm hiv_c.1.2 hiv_c.2 hH (fun h => by cases h) (fun h => by cases h) (fun _ _ _ => by dsimp [W] at hlt; omega) (fun _ _ h => by omega) (fun _ _ h => by omega)
        exact ⟨iv, hiv_mem, hiv_c.1.1.2, hiv_c.1.2, hiv_c.2, fun _ _ => ⟨fun _ _ => by dsimp [W] at hlt; omega, fun _ h => by omega, fun _ h => by omega⟩, hp.1, hp.2⟩
    · by_cases hlt : W < 287581
      · obtain ⟨P⟩ := piece_of_lowWeight F Crt (by omega) hi noPole residues phys prime slope (by omega) ⟨1, by decide⟩ (by change seedDegree G ≤ 41; omega) (by simpa [lwThresh, W] using hlt)
        have hgt35 : ¬ lw.shi ≤ 35 := by omega
        have hf_eq : lwFee ⟨1, by decide⟩ ≤ lw.f1 := by unfold lwFeeFor at hfee; rw [ite_eq_right (by simpa [Nat.ble_eq] using hgt35), ite_eq_left (by simpa [Nat.ble_eq] using hle41)] at hfee; exact hfee
        exact ⟨lw, hlw_mem, by omega, by omega, by omega, (fun h _ => by rw [hlw_is] at h; cases h), ⟨P.mono Subset.rfl hf_eq (Nat.zero_le _) (Nat.zero_le _)⟩, (fun h => by rw [hnh2] at h; cases h)⟩
      · have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst (hkey.1 iv hiv_mem) hiv_c.1.1.1 hiv_c.1.1.2.symm hiv_c.1.2 hiv_c.2 hH (fun h => by cases h) (fun h => by cases h) (fun _ _ h => by omega) (fun _ _ _ => by dsimp [W] at hlt; omega) (fun _ _ h => by omega)
        exact ⟨iv, hiv_mem, hiv_c.1.1.2, hiv_c.1.2, hiv_c.2, fun _ _ => ⟨fun _ h => by omega, fun _ _ => by dsimp [W] at hlt; omega, fun _ h => by omega⟩, hp.1, hp.2⟩
    · by_cases hlt : W < 285817
      · obtain ⟨P⟩ := piece_of_lowWeight F Crt (by omega) hi noPole residues phys prime slope (by omega) ⟨2, by decide⟩ (by change seedDegree G ≤ 48; omega) (by simpa [lwThresh, W] using hlt)
        have hgt35 : ¬ lw.shi ≤ 35 := by omega
        have hgt41 : ¬ lw.shi ≤ 41 := by omega
        have hf_eq : lwFee ⟨2, by decide⟩ ≤ lw.f1 := by unfold lwFeeFor at hfee; rw [ite_eq_right (by simpa [Nat.ble_eq] using hgt35), ite_eq_right (by simpa [Nat.ble_eq] using hgt41), ite_eq_left (by simpa [Nat.ble_eq] using hle48)] at hfee; exact hfee
        exact ⟨lw, hlw_mem, by omega, by omega, by omega, (fun h _ => by rw [hlw_is] at h; cases h), ⟨P.mono Subset.rfl hf_eq (Nat.zero_le _) (Nat.zero_le _)⟩, (fun h => by rw [hnh2] at h; cases h)⟩
      · have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst (hkey.1 iv hiv_mem) hiv_c.1.1.1 hiv_c.1.1.2.symm hiv_c.1.2 hiv_c.2 hH (fun h => by cases h) (fun h => by cases h) (fun _ _ h => by omega) (fun _ _ h => by omega) (fun _ _ _ => by dsimp [W] at hlt; omega)
        exact ⟨iv, hiv_mem, hiv_c.1.1.2, hiv_c.1.2, hiv_c.2, fun _ _ => ⟨fun _ h => by omega, fun _ h => by omega, fun _ _ => by dsimp [W] at hlt; omega⟩, hp.1, hp.2⟩
  · have hLWf : hasLW = false := Bool.eq_false_iff.mpr hLW
    have hok' := hkey.1 iv hiv_mem
    change choiceRecOk amask false false hasLW iv = true at hok'
    rw [hLWf] at hok'
    have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst hok' hiv_c.1.1.1 hiv_c.1.1.2.symm hiv_c.1.2 hiv_c.2 hH (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    exact ⟨iv, hiv_mem, hiv_c.1.1.2, hiv_c.1.2, hiv_c.2, (fun _ hhas => by change hasLW = true at hhas; rw [hLWf] at hhas; cases hhas), hp.1, hp.2⟩

theorem up_lw_imp_base_lw :
    ((List.range 30).map (· + 1)).all (fun am =>
      [false, true].all (fun idp =>
        let base := heavyIvls am false false idp
        [false, true].all (fun uW => [false, true].all (fun uD =>
          let dst := heavyIvls am uW uD idp
          base.all (fun x => x.isLW ||
            dst.all (fun d =>
              !(d.isLW == false && d.a == x.a && Nat.ble d.slo x.slo && Nat.ble x.shi d.shi) ||
              !(dst.any (fun lw => lw.isLW && lw.a == d.a && lw.slo == d.slo && lw.shi == d.shi)) ||
              (x.slo == d.slo && base.any (fun lw => lw.isLW && lw.a == x.a && lw.slo == x.slo && lw.shi == x.shi)))))))) = true := by decide +kernel

theorem light_no_lw :
    ((List.range 30).map (· + 1)).all (fun am =>
      [false, true].all (fun uW => [false, true].all (fun uD =>
        (lightPerA am uW uD).all (fun x => !x.isLW)))) = true := by decide +kernel

end
end Koala6978.Band78A1.PieceBridge
