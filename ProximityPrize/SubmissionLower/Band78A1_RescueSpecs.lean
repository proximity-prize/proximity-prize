import ProximityPrize.SubmissionLower.Mid80_Collection3
import ProximityPrize.SubmissionLower.Mid80_Collection2
import ProximityPrize.SubmissionLower.Mid80_Collection1
import ProximityPrize.SubmissionLower.Mid80_Collection0
import ProximityPrize.SubmissionLower.Band78_NormalMergeS2
import ProximityPrize.SubmissionLower.Band78_Mid82CaseI2Core
import ProximityPrize.SubmissionLower.Pay80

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
open Koala6978.Band78.Mid82CaseI2Core (BookS2 fitsBookS2 fitsAnyBookS2)
open Koala6978.Band78A1.WideData (terminalShape)
open Koala6978.Band78A1.WideShrink (Profile Rows)
open Koala6978.Mid80.Books
open _root_.Band78A1
open scoped Classical

def booksS2 : List BookS2 := [
  ⟨130673095667759853,900,11161,7520,5000000000000,1490000000000⟩,
  ⟨140643362986164493,900,10641,7000,5000000000000,1490000000000⟩,
  ⟨127605321108250733,900,11321,7680,5000000000000,1490000000000⟩,
  ⟨135274757507023533,900,10921,7280,5000000000000,1490000000000⟩,
  ⟨143690421387984948,900,9991,6350,5000000000000,1490000000000⟩,
  ⟨132973926587391693,900,11041,7400,5000000000000,1490000000000⟩,
  ⟨141604988740074028,900,10521,6880,5000000000000,1490000000000⟩,
  ⟨129139208388005293,900,11241,7600,5000000000000,1490000000000⟩,
  ⟨125304490188618893,900,11441,7800,5000000000000,1490000000000⟩,
  ⟨138342532066532653,900,10761,7120,5000000000000,1490000000000⟩,
  ⟨145264332820370548,900,9591,5950,5000000000000,1490000000000⟩,
  ⟨126838377468373453,900,11361,7720,5000000000000,1490000000000⟩,
  ⟨142509987813695748,900,10291,6650,5000000000000,1490000000000⟩,
  ⟨128372264748128013,900,11281,7640,5000000000000,1490000000000⟩,
  ⟨147231722110852548,900,9091,5450,5000000000000,1490000000000⟩,
  ⟨131440039307637133,900,11121,7480,5000000000000,1490000000000⟩,
  ⟨136808644786778093,900,10841,7200,5000000000000,1490000000000⟩,
  ⟨126071433828496173,900,11401,7760,5000000000000,1490000000000⟩,
  ⟨123770602908864333,900,11521,7880,5000000000000,1490000000000⟩,
  ⟨129906152027882573,900,11201,7560,5000000000000,1490000000000⟩,
  ⟨134507813867146253,900,10961,7320,5000000000000,1490000000000⟩,
  ⟨149592589259430948,900,8491,4850,5000000000000,1490000000000⟩,
  ⟨139492947526348573,900,10701,7060,5000000000000,1490000000000⟩,
  ⟨132206982947514413,900,11081,7440,5000000000000,1490000000000⟩,
  ⟨124537546548741613,900,11481,7840,5000000000000,1490000000000⟩,
  ⟨136041701146900813,900,10881,7240,5000000000000,1490000000000⟩,
  ⟨154314323556587748,900,7291,3650,5000000000000,1490000000000⟩,
  ⟨133357398407330333,900,11021,7380,5000000000000,1490000000000⟩,
  ⟨137575588426655373,900,10801,7160,5000000000000,1490000000000⟩,
  ⟨141329554239406548,900,10591,6950,5000000000000,1490000000000⟩,
  ⟨133740870227268973,900,11001,7360,5000000000000,1490000000000⟩,
  ⟨151953456408009348,900,7891,4250,5000000000000,1490000000000⟩,
  ⟨136425172966839453,900,10861,7220,5000000000000,1490000000000⟩,
  ⟨139876419346287213,900,10681,7040,5000000000000,1490000000000⟩,
  ⟨158910144939153700,900,4964,2482,5000000000000,1490000000000⟩,
  ⟨129714416117913253,900,11211,7570,5000000000000,1490000000000⟩,
  ⟨139109475706409933,900,10721,7080,5000000000000,1490000000000⟩,
  ⟨123003659268987053,900,11561,7920,5000000000000,1490000000000⟩,
  ⟨119168941069600653,900,11761,8120,5000000000000,1490000000000⟩,
  ⟨120702828349355213,900,11681,8040,5000000000000,1490000000000⟩,
  ⟨156675190705166148,900,6100,3050,5000000000000,1490000000000⟩,
  ⟨122236715629109773,900,11601,7960,5000000000000,1490000000000⟩]

theorem packet_split_s2 {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ 2426)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {rc : Fin 4 → ℕ} {newLoss newPrefix : ℕ} (cell : Early80.Cert prof rc newLoss)
    (fee : C10.totalFee prof newLoss ≤ newPrefix)
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt terminalShape
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP) :
    Nonempty (Packet F Crt terminalShape
      (newPrefix + feeP + rc 0 * eP + (rc 1 + rc 2) * vP)
      (rc 0) (rc 1 + rc 2) (prof.degCap + eP) (prof.widCap + vP) (prof.widCap / 2 + vP)) := by
  obtain ⟨ini, C, S, hbill, hmass, hgt, horg, hcov⟩ :=
    Early80.main R (hi.trans (by decide)) noPole residues cell fee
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
  refine merge_packet_s2 F Crt C S ini.final (by omega) hact hm0 hm1
    (fun ax => ini.final_axis_bound ax) (fun q hq => (hgt q hq).1) (fun q hq => (hgt q hq).2) horg ?_ P
  intro z hz hnotT
  have hrm : z ∈ R.marks := by
    rw [Rows.marks, mem_filter]
    refine ⟨hz, fun k hk => hnotT (mem_filter.mpr ⟨hz, ⟨k, hk⟩⟩)⟩
  exact hcov z hrm

theorem count_of_fitsAnyBookS2 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2370 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2426)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {pc dc wc oC sC fP eP vP : ℕ}
    (hP : Nonempty (Packet F Crt terminalShape (pc + fP + oC * eP + sC * vP) oC sC (dc + eP) (wc + vP) (wc / 2 + vP)))
    (hfit : fitsAnyBookS2 booksS2 pc dc wc oC sC fP eP vP = true) :
    Γ.card ≤ 274794713974911639 := by
  obtain ⟨P⟩ := hP
  unfold fitsAnyBookS2 booksS2 at hfit
  rw [List.any_eq_true] at hfit
  obtain ⟨bk, hmem, hbk⟩ := hfit
  unfold fitsBookS2 at hbk
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hbk
  obtain ⟨⟨⟨hbg, hbmw⟩, hax⟩, hbf⟩ := hbk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact count_29 F Crt (reprice P hbg hbmw hax (by dsimp only [book_29] at hbf ⊢; omega)) lo hi noPole res
  · exact count_16 F Crt (reprice P hbg hbmw hax (by dsimp only [book_16] at hbf ⊢; omega)) lo hi noPole res
  · exact count_33 F Crt (reprice P hbg hbmw hax (by dsimp only [book_33] at hbf ⊢; omega)) lo hi noPole res
  · exact count_23 F Crt (reprice P hbg hbmw hax (by dsimp only [book_23] at hbf ⊢; omega)) lo hi noPole res
  · exact count_7 F Crt (reprice P hbg hbmw hax (by dsimp only [book_7] at hbf ⊢; omega)) lo hi noPole res
  · exact count_26 F Crt (reprice P hbg hbmw hax (by dsimp only [book_26] at hbf ⊢; omega)) lo hi noPole res
  · exact count_9 F Crt (reprice P hbg hbmw hax (by dsimp only [book_9] at hbf ⊢; omega)) lo hi noPole res
  · exact count_31 F Crt (reprice P hbg hbmw hax (by dsimp only [book_31] at hbf ⊢; omega)) lo hi noPole res
  · exact count_14 F Crt (reprice P hbg hbmw hax (by dsimp only [book_14] at hbf ⊢; omega)) lo hi noPole res
  · exact count_19 F Crt (reprice P hbg hbmw hax (by dsimp only [book_19] at hbf ⊢; omega)) lo hi noPole res
  · exact count_6 F Crt (reprice P hbg hbmw hax (by dsimp only [book_6] at hbf ⊢; omega)) lo hi noPole res
  · exact count_34 F Crt (reprice P hbg hbmw hax (by dsimp only [book_34] at hbf ⊢; omega)) lo hi noPole res
  · exact count_8 F Crt (reprice P hbg hbmw hax (by dsimp only [book_8] at hbf ⊢; omega)) lo hi noPole res
  · exact count_32 F Crt (reprice P hbg hbmw hax (by dsimp only [book_32] at hbf ⊢; omega)) lo hi noPole res
  · exact count_5 F Crt (reprice P hbg hbmw hax (by dsimp only [book_5] at hbf ⊢; omega)) lo hi noPole res
  · exact count_28 F Crt (reprice P hbg hbmw hax (by dsimp only [book_28] at hbf ⊢; omega)) lo hi noPole res
  · exact count_21 F Crt (reprice P hbg hbmw hax (by dsimp only [book_21] at hbf ⊢; omega)) lo hi noPole res
  · exact count_35 F Crt (reprice P hbg hbmw hax (by dsimp only [book_35] at hbf ⊢; omega)) lo hi noPole res
  · exact count_38 F Crt (reprice P hbg hbmw hax (by dsimp only [book_38] at hbf ⊢; omega)) lo hi noPole res
  · exact count_30 F Crt (reprice P hbg hbmw hax (by dsimp only [book_30] at hbf ⊢; omega)) lo hi noPole res
  · exact count_24 F Crt (reprice P hbg hbmw hax (by dsimp only [book_24] at hbf ⊢; omega)) lo hi noPole res
  · exact count_4 F Crt (reprice P hbg hbmw hax (by dsimp only [book_4] at hbf ⊢; omega)) lo hi noPole res
  · exact count_10 F Crt (reprice P hbg hbmw hax (by dsimp only [book_10] at hbf ⊢; omega)) lo hi noPole res
  · exact count_27 F Crt (reprice P hbg hbmw hax (by dsimp only [book_27] at hbf ⊢; omega)) lo hi noPole res
  · exact count_37 F Crt (reprice P hbg hbmw hax (by dsimp only [book_37] at hbf ⊢; omega)) lo hi noPole res
  · exact count_22 F Crt (reprice P hbg hbmw hax (by dsimp only [book_22] at hbf ⊢; omega)) lo hi noPole res
  · exact count_2 F Crt (reprice P hbg hbmw hax (by dsimp only [book_2] at hbf ⊢; omega)) lo hi noPole res
  · exact count_12 F Crt (reprice P hbg hbmw hax (by dsimp only [book_12] at hbf ⊢; omega)) lo hi noPole res
  · exact count_20 F Crt (reprice P hbg hbmw hax (by dsimp only [book_20] at hbf ⊢; omega)) lo hi noPole res
  · exact count_15 F Crt (reprice P hbg hbmw hax (by dsimp only [book_15] at hbf ⊢; omega)) lo hi noPole res
  · exact count_25 F Crt (reprice P hbg hbmw hax (by dsimp only [book_25] at hbf ⊢; omega)) lo hi noPole res
  · exact count_3 F Crt (reprice P hbg hbmw hax (by dsimp only [book_3] at hbf ⊢; omega)) lo hi noPole res
  · exact count_11 F Crt (reprice P hbg hbmw hax (by dsimp only [book_11] at hbf ⊢; omega)) lo hi noPole res
  · exact count_17 F Crt (reprice P hbg hbmw hax (by dsimp only [book_17] at hbf ⊢; omega)) lo hi noPole res
  · exact count_0 F Crt (reprice P hbg hbmw hax (by dsimp only [book_0] at hbf ⊢; omega)) lo hi noPole res
  · exact count_13 F Crt (reprice P hbg hbmw hax (by dsimp only [book_13] at hbf ⊢; omega)) lo hi noPole res
  · exact count_18 F Crt (reprice P hbg hbmw hax (by dsimp only [book_18] at hbf ⊢; omega)) lo hi noPole res
  · exact count_39 F Crt (reprice P hbg hbmw hax (by dsimp only [book_39] at hbf ⊢; omega)) lo hi noPole res
  · exact count_44 F Crt (reprice P hbg hbmw hax (by dsimp only [book_44] at hbf ⊢; omega)) lo hi noPole res
  · exact count_42 F Crt (reprice P hbg hbmw hax (by dsimp only [book_42] at hbf ⊢; omega)) lo hi noPole res
  · exact count_1 F Crt (reprice P hbg hbmw hax (by dsimp only [book_1] at hbf ⊢; omega)) lo hi noPole res
  · exact count_40 F Crt (reprice P hbg hbmw hax (by dsimp only [book_40] at hbf ⊢; omega)) lo hi noPole res

end
end Koala6978.Band78A1.RescueSpecs
