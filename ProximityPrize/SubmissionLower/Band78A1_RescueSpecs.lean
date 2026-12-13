import ProximityPrize.SubmissionLower.Band78_NormalMergeS2
import ProximityPrize.SubmissionLower.Band78_CaseI2Core
import ProximityPrize.SubmissionLower.Band78A1_Books
import ProximityPrize.SubmissionLower.Band78A1_RootBundle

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
open Koala6978.Band78A1.Books
open _root_.Band78A1
open scoped Classical

def booksS2 : List BookS2 := [
  ⟨148318196736201957, 611, 9608, 6827, 28371254835000, 1251496979965⟩,
  ⟨152864830921609810, 950, 9200, 6134, 28000000000000, 1450000000000⟩,
  ⟨146465181784969608, 601, 10229, 7107, 29519346087000, 1233808000665⟩,
  ⟨143928997054209086, 620, 10030, 7249, 28371254835000, 1245325902325⟩,
  ⟨148810967042159031, 590, 9068, 6719, 26488243551000, 1265006777545⟩,
  ⟨154414443615912286, 950, 11600, 5800, 28000000000000, 1450000000000⟩,
  ⟨147212358198543027, 571, 10134, 7045, 29519346087000, 1233808000665⟩,
  ⟨140071010024288479, 670, 9816, 7466, 26488243551000, 1265006777545⟩,
  ⟨151568748023543761, 950, 13400, 6700, 32000000000000, 1450000000000⟩,
  ⟨144602500470223371, 542, 10259, 7206, 28714555068000, 1228791829495⟩,
  ⟨149482984719782902, 482, 9612, 6560, 28714555068000, 1228791829495⟩,
  ⟨142550913190176009, 611, 9812, 7324, 26498870676000, 1251496979965⟩,
  ⟨147815864646087652, 539, 9723, 6922, 28371254835000, 1245325902325⟩,
  ⟨137873829942237800, 661, 9937, 7587, 26488243551000, 1265006777545⟩,
  ⟨132934714385901588, 646, 10208, 7859, 26488243551000, 1265006777545⟩,
  ⟨138178752880533021, 568, 10108, 7568, 27264825819000, 1256425984605⟩,
  ⟨128867207457146612, 600, 10432, 8083, 26488243551000, 1265006777545⟩,
  ⟨141780322229846035, 573, 9820, 7366, 26498870676000, 1250496979965⟩,
  ⟨144583412036409770, 539, 9994, 7213, 28371254835000, 1245325902325⟩,
  ⟨144373364922199727, 539, 10325, 7222, 29519346087000, 1233808000665⟩,
  ⟨163373565581605550, 351, 5620, 3271, 26488243551000, 1265006777545⟩,
  ⟨136452835502532841, 620, 10200, 7699, 30000000000000, 1330000000000⟩,
  ⟨157720381777624867, 379, 7728, 4933, 32000000000000, 1330000000000⟩,
  ⟨142124973932377413, 620, 9700, 7350, 26000000000000, 1260000000000⟩,
  ⟨151328378214572748, 611, 9302, 6220, 29519346087000, 1251496979965⟩,
  ⟨140379704746924702, 670, 9759, 7449, 26488243551000, 1265006777545⟩,
  ⟨134588943813470330, 583, 10068, 7765, 25751130996000, 1261261355765⟩,
  ⟨146498353410537049, 568, 9893, 7112, 28371254835000, 1256425984605⟩,
  ⟨131210763733115752, 583, 10253, 7951, 25751130996000, 1261261355765⟩,
  ⟨167405898965345288, 611, 4619, 2310, 26498870676000, 1251496979965⟩,
  ⟨147807475925775452, 601, 10150, 7068, 29519346087000, 1333808000665⟩,
  ⟨150543705260069177, 611, 9148, 6367, 28371254835000, 1251496979965⟩,
  ⟨151808844285182726, 485, 9380, 6255, 32000000000000, 1330000000000⟩,
  ⟨127705062620359476, 554, 10496, 8147, 26488243551000, 1265006777545⟩,
  ⟨160175997055043516, 611, 6716, 4217, 32264825819000, 1251496979965⟩,
  ⟨136434741982689613, 620, 10200, 7700, 30000000000000, 1330000000000⟩,
  ⟨168555165908764617, 317, 4619, 2310, 32000000000000, 1330000000000⟩,
  ⟨134570781554982867, 583, 10068, 7766, 25751130996000, 1261261355765⟩,
  ⟨150178074423613817, 473, 9436, 6417, 28714555068000, 1228791829495⟩,
  ⟨150319036671205986, 481, 9407, 6388, 28714555068000, 1228791829495⟩,
  ⟨142525416167312746, 611, 9812, 7325, 26498870676000, 1250496979965⟩,
  ⟨150066276778957752, 474, 9459, 6440, 28714555068000, 1228791829495⟩,
  ⟨149210781759036144, 452, 9635, 6616, 28714555068000, 1228791829495⟩,
  ⟨144584305742209638, 542, 10259, 7207, 28714555068000, 1228791829495⟩,
  ⟨140052851511222796, 670, 9816, 7467, 26488243551000, 1265006777545⟩,
  ⟨137855671429172117, 661, 9937, 7588, 26488243551000, 1265006777545⟩,
  ⟨152065127695555272, 480, 9153, 6031, 29519346087000, 1233808000665⟩,
  ⟨138160585786674398, 568, 10108, 7569, 27264825819000, 1256425984605⟩,
  ⟨144355175210357164, 539, 10325, 7223, 29519346087000, 1233808000665⟩,
  ⟨148377795683870584, 601, 9627, 6806, 28371254835000, 1245325902325⟩,
  ⟨142543589190176009, 611, 9812, 7324, 26498870676000, 1250496979965⟩,
  ⟨142143137452220641, 620, 9700, 7349, 26000000000000, 1260000000000⟩,
  ⟨153476511239210950, 611, 8150, 5651, 27264825819000, 1251496979965⟩,
  ⟨151415463330724074, 611, 9284, 6202, 29519346087000, 1251496979965⟩,
  ⟨152462038458618231, 611, 8713, 5932, 28371254835000, 1251496979965⟩
]

theorem packet_split_s2 {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ 2384)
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
    (lo : 2381 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2384)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {pc dc wc oC sC fP eP vP : ℕ}
    (hP : Nonempty (Packet F Crt terminalShape (pc + fP + oC * eP + sC * vP) oC sC (dc + eP) (wc + vP) (wc / 2 + vP)))
    (hfit : fitsAnyBookS2 booksS2 pc dc wc oC sC fP eP vP = true) :
    Γ.card ≤ 274794844868529405 := by
  obtain ⟨P⟩ := hP
  unfold fitsAnyBookS2 booksS2 at hfit
  rw [List.any_eq_true] at hfit
  obtain ⟨bk, hmem, hbk⟩ := hfit
  unfold fitsBookS2 at hbk
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hbk
  obtain ⟨⟨⟨hbg, hbmw⟩, hax⟩, hbf⟩ := hbk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact count_51 F Crt (reprice P hbg hbmw hax (by dsimp only [book_51] at hbf ⊢; omega)) lo hi noPole res
  · exact count_1 F Crt (reprice P hbg hbmw hax (by dsimp only [book_1] at hbf ⊢; omega)) lo hi noPole res
  · exact count_29 F Crt (reprice P hbg hbmw hax (by dsimp only [book_29] at hbf ⊢; omega)) lo hi noPole res
  · exact count_53 F Crt (reprice P hbg hbmw hax (by dsimp only [book_53] at hbf ⊢; omega)) lo hi noPole res
  · exact count_24 F Crt (reprice P hbg hbmw hax (by dsimp only [book_24] at hbf ⊢; omega)) lo hi noPole res
  · exact count_0 F Crt (reprice P hbg hbmw hax (by dsimp only [book_0] at hbf ⊢; omega)) lo hi noPole res
  · exact count_30 F Crt (reprice P hbg hbmw hax (by dsimp only [book_30] at hbf ⊢; omega)) lo hi noPole res
  · exact count_34 F Crt (reprice P hbg hbmw hax (by dsimp only [book_34] at hbf ⊢; omega)) lo hi noPole res
  · exact count_2 F Crt (reprice P hbg hbmw hax (by dsimp only [book_2] at hbf ⊢; omega)) lo hi noPole res
  · exact count_33 F Crt (reprice P hbg hbmw hax (by dsimp only [book_33] at hbf ⊢; omega)) lo hi noPole res
  · exact count_10 F Crt (reprice P hbg hbmw hax (by dsimp only [book_10] at hbf ⊢; omega)) lo hi noPole res
  · exact count_35 F Crt (reprice P hbg hbmw hax (by dsimp only [book_35] at hbf ⊢; omega)) lo hi noPole res
  · exact count_28 F Crt (reprice P hbg hbmw hax (by dsimp only [book_28] at hbf ⊢; omega)) lo hi noPole res
  · exact count_41 F Crt (reprice P hbg hbmw hax (by dsimp only [book_41] at hbf ⊢; omega)) lo hi noPole res
  · exact count_23 F Crt (reprice P hbg hbmw hax (by dsimp only [book_23] at hbf ⊢; omega)) lo hi noPole res
  · exact count_36 F Crt (reprice P hbg hbmw hax (by dsimp only [book_36] at hbf ⊢; omega)) lo hi noPole res
  · exact count_21 F Crt (reprice P hbg hbmw hax (by dsimp only [book_21] at hbf ⊢; omega)) lo hi noPole res
  · exact count_12 F Crt (reprice P hbg hbmw hax (by dsimp only [book_12] at hbf ⊢; omega)) lo hi noPole res
  · exact count_45 F Crt (reprice P hbg hbmw hax (by dsimp only [book_45] at hbf ⊢; omega)) lo hi noPole res
  · exact count_38 F Crt (reprice P hbg hbmw hax (by dsimp only [book_38] at hbf ⊢; omega)) lo hi noPole res
  · exact count_20 F Crt (reprice P hbg hbmw hax (by dsimp only [book_20] at hbf ⊢; omega)) lo hi noPole res
  · exact count_39 F Crt (reprice P hbg hbmw hax (by dsimp only [book_39] at hbf ⊢; omega)) lo hi noPole res
  · exact count_6 F Crt (reprice P hbg hbmw hax (by dsimp only [book_6] at hbf ⊢; omega)) lo hi noPole res
  · exact count_3 F Crt (reprice P hbg hbmw hax (by dsimp only [book_3] at hbf ⊢; omega)) lo hi noPole res
  · exact count_50 F Crt (reprice P hbg hbmw hax (by dsimp only [book_50] at hbf ⊢; omega)) lo hi noPole res
  · exact count_52 F Crt (reprice P hbg hbmw hax (by dsimp only [book_52] at hbf ⊢; omega)) lo hi noPole res
  · exact count_40 F Crt (reprice P hbg hbmw hax (by dsimp only [book_40] at hbf ⊢; omega)) lo hi noPole res
  · exact count_42 F Crt (reprice P hbg hbmw hax (by dsimp only [book_42] at hbf ⊢; omega)) lo hi noPole res
  · exact count_9 F Crt (reprice P hbg hbmw hax (by dsimp only [book_9] at hbf ⊢; omega)) lo hi noPole res
  · exact count_43 F Crt (reprice P hbg hbmw hax (by dsimp only [book_43] at hbf ⊢; omega)) lo hi noPole res
  · exact count_54 F Crt (reprice P hbg hbmw hax (by dsimp only [book_54] at hbf ⊢; omega)) lo hi noPole res
  · exact count_48 F Crt (reprice P hbg hbmw hax (by dsimp only [book_48] at hbf ⊢; omega)) lo hi noPole res
  · exact count_7 F Crt (reprice P hbg hbmw hax (by dsimp only [book_7] at hbf ⊢; omega)) lo hi noPole res
  · exact count_19 F Crt (reprice P hbg hbmw hax (by dsimp only [book_19] at hbf ⊢; omega)) lo hi noPole res
  · exact count_47 F Crt (reprice P hbg hbmw hax (by dsimp only [book_47] at hbf ⊢; omega)) lo hi noPole res
  · exact count_4 F Crt (reprice P hbg hbmw hax (by dsimp only [book_4] at hbf ⊢; omega)) lo hi noPole res
  · exact count_5 F Crt (reprice P hbg hbmw hax (by dsimp only [book_5] at hbf ⊢; omega)) lo hi noPole res
  · exact count_8 F Crt (reprice P hbg hbmw hax (by dsimp only [book_8] at hbf ⊢; omega)) lo hi noPole res
  · exact count_11 F Crt (reprice P hbg hbmw hax (by dsimp only [book_11] at hbf ⊢; omega)) lo hi noPole res
  · exact count_13 F Crt (reprice P hbg hbmw hax (by dsimp only [book_13] at hbf ⊢; omega)) lo hi noPole res
  · exact count_14 F Crt (reprice P hbg hbmw hax (by dsimp only [book_14] at hbf ⊢; omega)) lo hi noPole res
  · exact count_15 F Crt (reprice P hbg hbmw hax (by dsimp only [book_15] at hbf ⊢; omega)) lo hi noPole res
  · exact count_16 F Crt (reprice P hbg hbmw hax (by dsimp only [book_16] at hbf ⊢; omega)) lo hi noPole res
  · exact count_17 F Crt (reprice P hbg hbmw hax (by dsimp only [book_17] at hbf ⊢; omega)) lo hi noPole res
  · exact count_18 F Crt (reprice P hbg hbmw hax (by dsimp only [book_18] at hbf ⊢; omega)) lo hi noPole res
  · exact count_22 F Crt (reprice P hbg hbmw hax (by dsimp only [book_22] at hbf ⊢; omega)) lo hi noPole res
  · exact count_25 F Crt (reprice P hbg hbmw hax (by dsimp only [book_25] at hbf ⊢; omega)) lo hi noPole res
  · exact count_26 F Crt (reprice P hbg hbmw hax (by dsimp only [book_26] at hbf ⊢; omega)) lo hi noPole res
  · exact count_27 F Crt (reprice P hbg hbmw hax (by dsimp only [book_27] at hbf ⊢; omega)) lo hi noPole res
  · exact count_31 F Crt (reprice P hbg hbmw hax (by dsimp only [book_31] at hbf ⊢; omega)) lo hi noPole res
  · exact count_32 F Crt (reprice P hbg hbmw hax (by dsimp only [book_32] at hbf ⊢; omega)) lo hi noPole res
  · exact count_37 F Crt (reprice P hbg hbmw hax (by dsimp only [book_37] at hbf ⊢; omega)) lo hi noPole res
  · exact count_44 F Crt (reprice P hbg hbmw hax (by dsimp only [book_44] at hbf ⊢; omega)) lo hi noPole res
  · exact count_46 F Crt (reprice P hbg hbmw hax (by dsimp only [book_46] at hbf ⊢; omega)) lo hi noPole res
  · exact count_49 F Crt (reprice P hbg hbmw hax (by dsimp only [book_49] at hbf ⊢; omega)) lo hi noPole res

end
end Koala6978.Band78A1.RescueSpecs
