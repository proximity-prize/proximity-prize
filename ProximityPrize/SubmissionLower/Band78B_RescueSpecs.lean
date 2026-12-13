import ProximityPrize.SubmissionLower.Band78_NormalMergeS2
import ProximityPrize.SubmissionLower.Band78_CaseI2Core
import ProximityPrize.SubmissionLower.Band78B_Books
import ProximityPrize.SubmissionLower.Band78B_RootBundle

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala6978.Band78B.RescueSpecs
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
open Koala6978.Band78B.WideData (terminalShape)
open Koala6978.Band78B.WideShrink (Profile Rows)
open Koala6978.Band78B.Books
open _root_.Band78B
open scoped Classical

def booksS2 : List BookS2 := [
  ⟨155180829328444431, 950, 10235, 7191, 32000000000000, 1450000000000⟩,
  ⟨158241729800128560, 950, 13400, 6700, 32174906442000, 1330200858510⟩,
  ⟨147354824920796207, 950, 15200, 7600, 35615435506000, 1308103146430⟩,
  ⟨144493864279088149, 642, 10085, 7773, 32174906442000, 1330200858510⟩,
  ⟨169608418113697077, 950, 6200, 3100, 32000000000000, 1450000000000⟩,
  ⟨155029883110877407, 950, 10800, 7200, 32000000000000, 1450000000000⟩,
  ⟨141197589672380759, 595, 10240, 7968, 32170465193000, 1329915364265⟩,
  ⟨160433500341580696, 950, 9326, 6282, 32000000000000, 1450000000000⟩,
  ⟨138716936885838313, 594, 10427, 8115, 32174906442000, 1330200858510⟩,
  ⟨138581804081659929, 546, 10395, 8123, 32174906442000, 1330200858510⟩,
  ⟨150703737218632443, 950, 10446, 7402, 35615435506000, 1308103146430⟩,
  ⟨147326144619081897, 950, 15198, 7599, 35615435506000, 1302103146430⟩,
  ⟨151402528910196871, 532, 9676, 7364, 32174906442000, 1330200858510⟩,
  ⟨169260243701265823, 950, 5295, 3023, 32174906442000, 1308103146430⟩,
  ⟨145927317768985599, 602, 9960, 7688, 32170465193000, 1329915364265⟩,
  ⟨137819212460520159, 546, 10440, 8168, 32170465193000, 1329915364265⟩,
  ⟨158883978213331950, 950, 8953, 6489, 33072586456000, 1308103146430⟩,
  ⟨172732212029976232, 950, 4544, 2272, 33072586456000, 1630200858510⟩,
  ⟨144510755879644655, 642, 10085, 7772, 32174906442000, 1330200858510⟩,
  ⟨170361695632665275, 950, 5506, 2753, 35615435506000, 1308103146430⟩,
  ⟨147309224920796207, 950, 15200, 7600, 35615435506000, 1302103146430⟩,
  ⟨155046654912292423, 950, 10800, 7199, 32000000000000, 1450000000000⟩,
  ⟨145944209655036350, 602, 9960, 7687, 32170465193000, 1329915364265⟩,
  ⟨155046654912292423, 950, 10800, 7199, 32000000000000, 1450000000000⟩,
  ⟨156748379738693843, 594, 9919, 7166, 32174906442000, 1609479943130⟩
]

theorem packet_split_s2 {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ 2406)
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
    (lo : 2388 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {pc dc wc oC sC fP eP vP : ℕ}
    (hP : Nonempty (Packet F Crt terminalShape (pc + fP + oC * eP + sC * vP) oC sC (dc + eP) (wc + vP) (wc / 2 + vP)))
    (hfit : fitsAnyBookS2 booksS2 pc dc wc oC sC fP eP vP = true) :
    Γ.card ≤ 274794853391355137 := by
  obtain ⟨P⟩ := hP
  unfold fitsAnyBookS2 booksS2 at hfit
  rw [List.any_eq_true] at hfit
  obtain ⟨bk, hmem, hbk⟩ := hfit
  unfold fitsBookS2 at hbk
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hbk
  obtain ⟨⟨⟨hbg, hbmw⟩, hax⟩, hbf⟩ := hbk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact count_24 F Crt (reprice P hbg hbmw hax (by dsimp only [book_24] at hbf ⊢; omega)) lo hi noPole res
  · exact count_1 F Crt (reprice P hbg hbmw hax (by dsimp only [book_1] at hbf ⊢; omega)) lo hi noPole res
  · exact count_15 F Crt (reprice P hbg hbmw hax (by dsimp only [book_15] at hbf ⊢; omega)) lo hi noPole res
  · exact count_7 F Crt (reprice P hbg hbmw hax (by dsimp only [book_7] at hbf ⊢; omega)) lo hi noPole res
  · exact count_0 F Crt (reprice P hbg hbmw hax (by dsimp only [book_0] at hbf ⊢; omega)) lo hi noPole res
  · exact count_2 F Crt (reprice P hbg hbmw hax (by dsimp only [book_2] at hbf ⊢; omega)) lo hi noPole res
  · exact count_5 F Crt (reprice P hbg hbmw hax (by dsimp only [book_5] at hbf ⊢; omega)) lo hi noPole res
  · exact count_22 F Crt (reprice P hbg hbmw hax (by dsimp only [book_22] at hbf ⊢; omega)) lo hi noPole res
  · exact count_10 F Crt (reprice P hbg hbmw hax (by dsimp only [book_10] at hbf ⊢; omega)) lo hi noPole res
  · exact count_9 F Crt (reprice P hbg hbmw hax (by dsimp only [book_9] at hbf ⊢; omega)) lo hi noPole res
  · exact count_20 F Crt (reprice P hbg hbmw hax (by dsimp only [book_20] at hbf ⊢; omega)) lo hi noPole res
  · exact count_12 F Crt (reprice P hbg hbmw hax (by dsimp only [book_12] at hbf ⊢; omega)) lo hi noPole res
  · exact count_8 F Crt (reprice P hbg hbmw hax (by dsimp only [book_8] at hbf ⊢; omega)) lo hi noPole res
  · exact count_18 F Crt (reprice P hbg hbmw hax (by dsimp only [book_18] at hbf ⊢; omega)) lo hi noPole res
  · exact count_4 F Crt (reprice P hbg hbmw hax (by dsimp only [book_4] at hbf ⊢; omega)) lo hi noPole res
  · exact count_6 F Crt (reprice P hbg hbmw hax (by dsimp only [book_6] at hbf ⊢; omega)) lo hi noPole res
  · exact count_17 F Crt (reprice P hbg hbmw hax (by dsimp only [book_17] at hbf ⊢; omega)) lo hi noPole res
  · exact count_23 F Crt (reprice P hbg hbmw hax (by dsimp only [book_23] at hbf ⊢; omega)) lo hi noPole res
  · exact count_16 F Crt (reprice P hbg hbmw hax (by dsimp only [book_16] at hbf ⊢; omega)) lo hi noPole res
  · exact count_21 F Crt (reprice P hbg hbmw hax (by dsimp only [book_21] at hbf ⊢; omega)) lo hi noPole res
  · exact count_3 F Crt (reprice P hbg hbmw hax (by dsimp only [book_3] at hbf ⊢; omega)) lo hi noPole res
  · exact count_11 F Crt (reprice P hbg hbmw hax (by dsimp only [book_11] at hbf ⊢; omega)) lo hi noPole res
  · exact count_13 F Crt (reprice P hbg hbmw hax (by dsimp only [book_13] at hbf ⊢; omega)) lo hi noPole res
  · exact count_14 F Crt (reprice P hbg hbmw hax (by dsimp only [book_14] at hbf ⊢; omega)) lo hi noPole res
  · exact count_19 F Crt (reprice P hbg hbmw hax (by dsimp only [book_19] at hbf ⊢; omega)) lo hi noPole res

end
end Koala6978.Band78B.RescueSpecs
