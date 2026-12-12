import ProximityPrize.SubmissionLower.Band78_NormalMergeS2
import ProximityPrize.SubmissionLower.Band78_CaseI2Core
import ProximityPrize.SubmissionLower.Band78A2_Books
import ProximityPrize.SubmissionLower.Band78A2_RootBundle

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala6978.Band78A2.RescueSpecs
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
open Koala6978.Band78A2.WideData (terminalShape)
open Koala6978.Band78A2.WideShrink (Profile Rows)
open Koala6978.Band78A2.Books
open _root_.Band78A2
open scoped Classical

def booksS2 : List BookS2 := [
  ⟨172957441253221599, 950, 5800, 2900, 54000000000000, 1450000000000⟩,
  ⟨160336854108313751, 950, 11600, 5800, 28000000000000, 1450000000000⟩,
  ⟨159218504911264839, 950, 9200, 6134, 28000000000000, 1450000000000⟩,
  ⟨155402044371165853, 950, 13400, 6700, 32000000000000, 1450000000000⟩,
  ⟨142130756506796853, 620, 9700, 7350, 26000000000000, 1260000000000⟩,
  ⟨136440524557109053, 620, 10200, 7700, 30000000000000, 1330000000000⟩,
  ⟨172370128279552741, 317, 4619, 2310, 32000000000000, 1330000000000⟩,
  ⟨162980714330913525, 379, 7728, 4933, 32000000000000, 1330000000000⟩,
  ⟨154073332330890885, 446, 9541, 6729, 32000000000000, 1330000000000⟩,
  ⟨158395554454985861, 485, 9380, 6255, 32000000000000, 1330000000000⟩,
  ⟨157642922326542391, 498, 9032, 6522, 32000000000000, 1330000000000⟩,
  ⟨134576564129402307, 583, 10068, 7766, 25751130996000, 1261261355765⟩,
  ⟨133777424755552831, 583, 10112, 7810, 25751130996000, 1261261355765⟩,
  ⟨131924874388901773, 583, 10214, 7912, 25751130996000, 1261261355765⟩,
  ⟨131216546307535192, 583, 10253, 7951, 25751130996000, 1261261355765⟩,
  ⟨155889017729608823, 482, 9612, 6560, 28714555068000, 1228791829495⟩,
  ⟨156399464675187852, 473, 9436, 6417, 28714555068000, 1228791829495⟩,
  ⟨141786104804265475, 573, 9820, 7366, 26498870676000, 1250496979965⟩,
  ⟨156502981887908905, 481, 9407, 6388, 28714555068000, 1228791829495⟩,
  ⟨142531198741732186, 611, 9812, 7325, 26498870676000, 1250496979965⟩,
  ⟨156317364816808879, 474, 9459, 6440, 28714555068000, 1228791829495⟩,
  ⟨155343172578433665, 452, 9635, 6616, 28714555068000, 1228791829495⟩,
  ⟨144590088316629078, 542, 10259, 7207, 28714555068000, 1228791829495⟩
]

theorem packet_split_s2 {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ 2331)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {rc : Fin 4 → ℕ} {newLoss newPrefix : ℕ} (cell : C18.RootCert prof rc newLoss)
    (fee : C10.totalFee prof newLoss ≤ newPrefix)
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt terminalShape
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP) :
    Nonempty (Packet F Crt terminalShape
      (newPrefix + feeP + rc 0 * eP + (rc 1 + rc 2) * vP)
      (rc 0) (rc 1 + rc 2) (prof.degCap + eP) (prof.widCap + vP) (prof.widCap / 2 + vP)) := by
  obtain ⟨ini, C, S, hbill, hmass, hgt, horg, hcov⟩ :=
    C18.main_prefix_cert R (hi.trans (by decide)) noPole residues cell fee
  have hact : ∀ J ∈ ini.final, Active J := fun J hJ => (ini.kept_geom (mem_filter.mp hJ).1).1
  have hmix : mass ini.final 1 ≤ mass ini.final 2 :=
    _root_.Research6969.MixedSectionCredit.mass_le _ hact
  have hret : rc 0 * mass ini.final 0 + (rc 1 + rc 2) * mass ini.final 1 ≤ C18.chargeE rc ini.final := by
    unfold C18.chargeE
    simp only [Fin.sum_univ_four]
    have h2 := Nat.mul_le_mul_left (rc 2) hmix
    have hadd : (rc 1 + rc 2) * mass ini.final 1 = rc 1 * mass ini.final 1 + rc 2 * mass ini.final 1 := Nat.add_mul ..
    omega
  have hm0 : mass ini.final 0 ≤ prof.degCap := by
    have hq : (mass ini.final 0 : ℚ) < ((prof.degCap + 1 : ℕ) : ℚ) := by
      have := (hmass 0).trans_lt R.valid.deg_bound; push_cast; exact this
    have hn : mass ini.final 0 < prof.degCap + 1 := by exact_mod_cast hq
    omega
  have hm1 : mass ini.final 1 ≤ prof.widCap := by
    have hq : (mass ini.final 1 : ℚ) < ((prof.widCap + 1 : ℕ) : ℚ) := by
      have := (hmass 1).trans_lt R.valid.wid_bound; push_cast; exact this
    have hn : mass ini.final 1 < prof.widCap + 1 := by exact_mod_cast hq
    omega
  refine merge_packet_s2 F Crt C.paid S ini.final (by omega) hact hm0 hm1
    (fun ax => ini.final_axis_bound ax) (fun q hq => (hgt q hq).1) (fun q hq => (hgt q hq).2) horg ?_ P
  intro z hz hnotT
  have hrm : z ∈ R.marks := by
    rw [Rows.marks, mem_filter]
    refine ⟨hz, fun k hk => hnotT (mem_filter.mpr ⟨hz, ⟨k, hk⟩⟩)⟩
  exact hcov z hrm

theorem count_of_fitsAnyBookS2 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2329 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2331)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {pc dc wc oC sC fP eP vP : ℕ}
    (hP : Nonempty (Packet F Crt terminalShape (pc + fP + oC * eP + sC * vP) oC sC (dc + eP) (wc + vP) (wc / 2 + vP)))
    (hfit : fitsAnyBookS2 booksS2 pc dc wc oC sC fP eP vP = true) :
    Γ.card ≤ 274800627442948845 := by
  obtain ⟨P⟩ := hP
  unfold fitsAnyBookS2 booksS2 at hfit
  rw [List.any_eq_true] at hfit
  obtain ⟨bk, hmem, hbk⟩ := hfit
  unfold fitsBookS2 at hbk
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hbk
  obtain ⟨⟨⟨hbg, hbmw⟩, hax⟩, hbf⟩ := hbk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end
end Koala6978.Band78A2.RescueSpecs
