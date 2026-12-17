import ProximityPrize.SubmissionLower.CountBooks86
import ProximityPrize.SubmissionLower.Band78A1_ProfBridge

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala6978.Band78A1.RescueSpecs
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL poleProduct)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active mass)
open K1_14_3 (Surface Parent)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family word OnSurface)
open Koala6978.Band78.PacketS2 (Packet reprice)
open Koala6978.Band78.RescueCore (NormalPiece)
open Koala6978.Band78.NormalMergeS2 (merge_packet_s2)
open Koala6978.Band78.CaseI2Core (BookS2 fitsBookS2 fitsAnyBookS2)
open Koala6978.Band78A1.WideData (terminalShape)
open Koala6978.Band78A1.WideShrink (Profile Rows)
open Koala6978.Mid80.Books
open _root_.Band78A1
open scoped Classical

theorem count_of_fitsAnyBookS2 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {pc dc wc oC sC fP eP vP : ℕ}
    (hP : Nonempty (Packet F Crt terminalShape (pc + fP + oC * eP + sC * vP) oC sC (dc + eP) (wc + vP) (wc / 2 + vP)))
    (hfit : fitsAnyBookS2 booksS2 pc dc wc oC sC fP eP vP = true) :
    Γ.card ≤ 274739400000000000 := by
  obtain ⟨P⟩ := hP
  unfold fitsAnyBookS2 booksS2 at hfit
  rw [List.any_eq_true] at hfit
  obtain ⟨bk, hmem, hbk⟩ := hfit
  unfold fitsBookS2 at hbk
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hbk
  obtain ⟨⟨⟨hbg, hbmw⟩, hax⟩, hbf⟩ := hbk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact count_0 F Crt (reprice P hbg hbmw hax (by dsimp only [book_0] at hbf ⊢; omega)) lo hi noPole res
  · exact count_1 F Crt (reprice P hbg hbmw hax (by dsimp only [book_1] at hbf ⊢; omega)) lo hi noPole res
  · exact count_2 F Crt (reprice P hbg hbmw hax (by dsimp only [book_2] at hbf ⊢; omega)) lo hi noPole res
  · exact count_3 F Crt (reprice P hbg hbmw hax (by dsimp only [book_3] at hbf ⊢; omega)) lo hi noPole res
  · exact count_4 F Crt (reprice P hbg hbmw hax (by dsimp only [book_4] at hbf ⊢; omega)) lo hi noPole res
  · exact count_5 F Crt (reprice P hbg hbmw hax (by dsimp only [book_5] at hbf ⊢; omega)) lo hi noPole res
  · exact count_6 F Crt (reprice P hbg hbmw hax (by dsimp only [book_6] at hbf ⊢; omega)) lo hi noPole res
  · exact count_7 F Crt (reprice P hbg hbmw hax (by dsimp only [book_7] at hbf ⊢; omega)) lo hi noPole res
  · exact count_8 F Crt (reprice P hbg hbmw hax (by dsimp only [book_8] at hbf ⊢; omega)) lo hi noPole res
  · exact count_9 F Crt (reprice P hbg hbmw hax (by dsimp only [book_9] at hbf ⊢; omega)) lo hi noPole res
  · exact count_10 F Crt (reprice P hbg hbmw hax (by dsimp only [book_10] at hbf ⊢; omega)) lo hi noPole res
  · exact count_11 F Crt (reprice P hbg hbmw hax (by dsimp only [book_11] at hbf ⊢; omega)) lo hi noPole res
  · exact count_12 F Crt (reprice P hbg hbmw hax (by dsimp only [book_12] at hbf ⊢; omega)) lo hi noPole res
  · exact count_13 F Crt (reprice P hbg hbmw hax (by dsimp only [book_13] at hbf ⊢; omega)) lo hi noPole res
  · exact count_14 F Crt (reprice P hbg hbmw hax (by dsimp only [book_14] at hbf ⊢; omega)) lo hi noPole res
  · exact count_15 F Crt (reprice P hbg hbmw hax (by dsimp only [book_15] at hbf ⊢; omega)) lo hi noPole res
  · exact count_16 F Crt (reprice P hbg hbmw hax (by dsimp only [book_16] at hbf ⊢; omega)) lo hi noPole res
  · exact count_17 F Crt (reprice P hbg hbmw hax (by dsimp only [book_17] at hbf ⊢; omega)) lo hi noPole res
  · exact count_18 F Crt (reprice P hbg hbmw hax (by dsimp only [book_18] at hbf ⊢; omega)) lo hi noPole res
  · exact count_19 F Crt (reprice P hbg hbmw hax (by dsimp only [book_19] at hbf ⊢; omega)) lo hi noPole res
  · exact count_20 F Crt (reprice P hbg hbmw hax (by dsimp only [book_20] at hbf ⊢; omega)) lo hi noPole res
  · exact count_21 F Crt (reprice P hbg hbmw hax (by dsimp only [book_21] at hbf ⊢; omega)) lo hi noPole res
  · exact count_22 F Crt (reprice P hbg hbmw hax (by dsimp only [book_22] at hbf ⊢; omega)) lo hi noPole res
  · exact count_23 F Crt (reprice P hbg hbmw hax (by dsimp only [book_23] at hbf ⊢; omega)) lo hi noPole res
  · exact count_24 F Crt (reprice P hbg hbmw hax (by dsimp only [book_24] at hbf ⊢; omega)) lo hi noPole res
  · exact count_25 F Crt (reprice P hbg hbmw hax (by dsimp only [book_25] at hbf ⊢; omega)) lo hi noPole res
  · exact count_26 F Crt (reprice P hbg hbmw hax (by dsimp only [book_26] at hbf ⊢; omega)) lo hi noPole res
  · exact count_27 F Crt (reprice P hbg hbmw hax (by dsimp only [book_27] at hbf ⊢; omega)) lo hi noPole res
  · exact count_28 F Crt (reprice P hbg hbmw hax (by dsimp only [book_28] at hbf ⊢; omega)) lo hi noPole res
  · exact count_29 F Crt (reprice P hbg hbmw hax (by dsimp only [book_29] at hbf ⊢; omega)) lo hi noPole res
  · exact count_30 F Crt (reprice P hbg hbmw hax (by dsimp only [book_30] at hbf ⊢; omega)) lo hi noPole res
  · exact count_31 F Crt (reprice P hbg hbmw hax (by dsimp only [book_31] at hbf ⊢; omega)) lo hi noPole res
  · exact count_32 F Crt (reprice P hbg hbmw hax (by dsimp only [book_32] at hbf ⊢; omega)) lo hi noPole res
  · exact count_33 F Crt (reprice P hbg hbmw hax (by dsimp only [book_33] at hbf ⊢; omega)) lo hi noPole res
  · exact count_34 F Crt (reprice P hbg hbmw hax (by dsimp only [book_34] at hbf ⊢; omega)) lo hi noPole res
  · exact count_35 F Crt (reprice P hbg hbmw hax (by dsimp only [book_35] at hbf ⊢; omega)) lo hi noPole res
  · exact count_36 F Crt (reprice P hbg hbmw hax (by dsimp only [book_36] at hbf ⊢; omega)) lo hi noPole res
  · exact count_37 F Crt (reprice P hbg hbmw hax (by dsimp only [book_37] at hbf ⊢; omega)) lo hi noPole res
  · exact count_38 F Crt (reprice P hbg hbmw hax (by dsimp only [book_38] at hbf ⊢; omega)) lo hi noPole res
  · exact count_39 F Crt (reprice P hbg hbmw hax (by dsimp only [book_39] at hbf ⊢; omega)) lo hi noPole res
  · exact count_40 F Crt (reprice P hbg hbmw hax (by dsimp only [book_40] at hbf ⊢; omega)) lo hi noPole res
  · exact count_41 F Crt (reprice P hbg hbmw hax (by dsimp only [book_41] at hbf ⊢; omega)) lo hi noPole res
  · exact count_42 F Crt (reprice P hbg hbmw hax (by dsimp only [book_42] at hbf ⊢; omega)) lo hi noPole res
  · exact count_43 F Crt (reprice P hbg hbmw hax (by dsimp only [book_43] at hbf ⊢; omega)) lo hi noPole res
  · exact count_44 F Crt (reprice P hbg hbmw hax (by dsimp only [book_44] at hbf ⊢; omega)) lo hi noPole res
  · exact count_45 F Crt (reprice P hbg hbmw hax (by dsimp only [book_45] at hbf ⊢; omega)) lo hi noPole res
  · exact count_46 F Crt (reprice P hbg hbmw hax (by dsimp only [book_46] at hbf ⊢; omega)) lo hi noPole res
  · exact count_47 F Crt (reprice P hbg hbmw hax (by dsimp only [book_47] at hbf ⊢; omega)) lo hi noPole res
  · exact count_48 F Crt (reprice P hbg hbmw hax (by dsimp only [book_48] at hbf ⊢; omega)) lo hi noPole res
  · exact count_49 F Crt (reprice P hbg hbmw hax (by dsimp only [book_49] at hbf ⊢; omega)) lo hi noPole res
  · exact count_50 F Crt (reprice P hbg hbmw hax (by dsimp only [book_50] at hbf ⊢; omega)) lo hi noPole res
  · exact count_51 F Crt (reprice P hbg hbmw hax (by dsimp only [book_51] at hbf ⊢; omega)) lo hi noPole res
  · exact count_52 F Crt (reprice P hbg hbmw hax (by dsimp only [book_52] at hbf ⊢; omega)) lo hi noPole res
  · exact count_53 F Crt (reprice P hbg hbmw hax (by dsimp only [book_53] at hbf ⊢; omega)) lo hi noPole res
  · exact count_54 F Crt (reprice P hbg hbmw hax (by dsimp only [book_54] at hbf ⊢; omega)) lo hi noPole res
  · exact count_55 F Crt (reprice P hbg hbmw hax (by dsimp only [book_55] at hbf ⊢; omega)) lo hi noPole res
  · exact count_56 F Crt (reprice P hbg hbmw hax (by dsimp only [book_56] at hbf ⊢; omega)) lo hi noPole res
  · exact count_57 F Crt (reprice P hbg hbmw hax (by dsimp only [book_57] at hbf ⊢; omega)) lo hi noPole res
  · exact count_58 F Crt (reprice P hbg hbmw hax (by dsimp only [book_58] at hbf ⊢; omega)) lo hi noPole res
  · exact count_59 F Crt (reprice P hbg hbmw hax (by dsimp only [book_59] at hbf ⊢; omega)) lo hi noPole res
  · exact count_60 F Crt (reprice P hbg hbmw hax (by dsimp only [book_60] at hbf ⊢; omega)) lo hi noPole res
  · exact count_61 F Crt (reprice P hbg hbmw hax (by dsimp only [book_61] at hbf ⊢; omega)) lo hi noPole res
  · exact count_62 F Crt (reprice P hbg hbmw hax (by dsimp only [book_62] at hbf ⊢; omega)) lo hi noPole res
  · exact count_63 F Crt (reprice P hbg hbmw hax (by dsimp only [book_63] at hbf ⊢; omega)) lo hi noPole res
  · exact count_64 F Crt (reprice P hbg hbmw hax (by dsimp only [book_64] at hbf ⊢; omega)) lo hi noPole res
  · exact count_65 F Crt (reprice P hbg hbmw hax (by dsimp only [book_65] at hbf ⊢; omega)) lo hi noPole res
  · exact count_66 F Crt (reprice P hbg hbmw hax (by dsimp only [book_66] at hbf ⊢; omega)) lo hi noPole res
  · exact count_67 F Crt (reprice P hbg hbmw hax (by dsimp only [book_67] at hbf ⊢; omega)) lo hi noPole res
  · exact count_68 F Crt (reprice P hbg hbmw hax (by dsimp only [book_68] at hbf ⊢; omega)) lo hi noPole res
  · exact count_69 F Crt (reprice P hbg hbmw hax (by dsimp only [book_69] at hbf ⊢; omega)) lo hi noPole res
  · exact count_70 F Crt (reprice P hbg hbmw hax (by dsimp only [book_70] at hbf ⊢; omega)) lo hi noPole res
  · exact count_71 F Crt (reprice P hbg hbmw hax (by dsimp only [book_71] at hbf ⊢; omega)) lo hi noPole res
  · exact count_72 F Crt (reprice P hbg hbmw hax (by dsimp only [book_72] at hbf ⊢; omega)) lo hi noPole res
  · exact count_73 F Crt (reprice P hbg hbmw hax (by dsimp only [book_73] at hbf ⊢; omega)) lo hi noPole res
  · exact count_74 F Crt (reprice P hbg hbmw hax (by dsimp only [book_74] at hbf ⊢; omega)) lo hi noPole res
  · exact count_75 F Crt (reprice P hbg hbmw hax (by dsimp only [book_75] at hbf ⊢; omega)) lo hi noPole res
  · exact count_76 F Crt (reprice P hbg hbmw hax (by dsimp only [book_76] at hbf ⊢; omega)) lo hi noPole res
  · exact count_77 F Crt (reprice P hbg hbmw hax (by dsimp only [book_77] at hbf ⊢; omega)) lo hi noPole res
  · exact count_78 F Crt (reprice P hbg hbmw hax (by dsimp only [book_78] at hbf ⊢; omega)) lo hi noPole res
  · exact count_79 F Crt (reprice P hbg hbmw hax (by dsimp only [book_79] at hbf ⊢; omega)) lo hi noPole res
  · exact count_80 F Crt (reprice P hbg hbmw hax (by dsimp only [book_80] at hbf ⊢; omega)) lo hi noPole res
  · exact count_81 F Crt (reprice P hbg hbmw hax (by dsimp only [book_81] at hbf ⊢; omega)) lo hi noPole res
  · exact count_82 F Crt (reprice P hbg hbmw hax (by dsimp only [book_82] at hbf ⊢; omega)) lo hi noPole res
  · exact count_83 F Crt (reprice P hbg hbmw hax (by dsimp only [book_83] at hbf ⊢; omega)) lo hi noPole res

end
end Koala6978.Band78A1.RescueSpecs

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
open Far6969RescueGeometry (Model Family)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.RescueCore (NormalPiece)
open Koala6978.Band78.CaseI2Core (fitsAnyBookS2)
open Koala6978.Band78A1.WideData (terminalShape)
open Koala6978.Band78A1.WideShrink (Profile Rows)
open Koala6978.Band78A1.WideProfiles
open Koala6978.Band78A1.RescueSpecs (booksS2 packet_split_s2 count_of_fitsAnyBookS2)
open Koala6978.Band78A1.RescueTables (ProfId profParams)
open _root_.Band78A1
open scoped Classical

theorem count_of_fitsAnyBookS2_pid (pid : ProfId) {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows (profOf pid) F Crt) (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt terminalShape
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hfit : let (pc, dc, wc, oC, sC) := profParams pid
      fitsAnyBookS2 booksS2 pc dc wc oC sC feeP eP vP = true) :
    Γ.card ≤ 274739400000000000 :=
  count_of_fitsAnyBookS2 F Crt lo hi noPoleProd residues (split_cert pid R lo hi noPoleBlock residues P) hfit

end
end Koala6978.Band78A1.ProfBridge
