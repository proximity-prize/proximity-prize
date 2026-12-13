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
  ⟨153482783762117268, 950, 11600, 5800, 28000000000000, 1450000000000⟩,
  ⟨152155207716075292, 950, 9200, 6134, 28000000000000, 1450000000000⟩,
  ⟨150561483039249668, 950, 13400, 6700, 32000000000000, 1450000000000⟩,
  ⟨142130692047089744, 620, 9700, 7350, 26000000000000, 1260000000000⟩,
  ⟨136440460097401944, 620, 10200, 7700, 30000000000000, 1330000000000⟩,
  ⟨167693969600362872, 317, 4619, 2310, 32000000000000, 1330000000000⟩,
  ⟨156651975368239369, 379, 7728, 4933, 32000000000000, 1330000000000⟩,
  ⟨151238678084021793, 485, 9380, 6255, 32000000000000, 1330000000000⟩,
  ⟨134576499669695198, 583, 10068, 7766, 25751130996000, 1261261355765⟩,
  ⟨131216481847828083, 583, 10253, 7951, 25751130996000, 1261261355765⟩,
  ⟨148571896133914610, 482, 9612, 6560, 28714555068000, 1228791829495⟩,
  ⟨149171922239391867, 473, 9436, 6417, 28714555068000, 1228791829495⟩,
  ⟨141786040344558366, 573, 9820, 7366, 26498870676000, 1250496979965⟩,
  ⟨149293605855169204, 481, 9407, 6388, 28714555068000, 1228791829495⟩,
  ⟨142531134282025077, 611, 9812, 7325, 26498870676000, 1250496979965⟩,
  ⟨149035809494503266, 474, 9459, 6440, 28714555068000, 1228791829495⟩,
  ⟨148297315826285466, 452, 9635, 6616, 28714555068000, 1228791829495⟩,
  ⟨144590023856921969, 542, 10259, 7207, 28714555068000, 1228791829495⟩,
  ⟨140058569625935127, 670, 9816, 7467, 26488243551000, 1265006777545⟩,
  ⟨127710780735071807, 554, 10496, 8147, 26488243551000, 1265006777545⟩,
  ⟨162876230211511507, 351, 5620, 3271, 26488243551000, 1265006777545⟩,
  ⟨128872925571858943, 600, 10432, 8083, 26488243551000, 1265006777545⟩,
  ⟨137861389543884448, 661, 9937, 7588, 26488243551000, 1265006777545⟩,
  ⟨132940432500613919, 646, 10208, 7859, 26488243551000, 1265006777545⟩,
  ⟨148560354131007756, 590, 9068, 6719, 26488243551000, 1265006777545⟩,
  ⟨150966422035209209, 480, 9153, 6031, 29519346087000, 1233808000665⟩,
  ⟨138166303901386729, 568, 10108, 7569, 27264825819000, 1256425984605⟩,
  ⟨144360893325069495, 539, 10325, 7223, 29519346087000, 1233808000665⟩,
  ⟨147152663202778318, 539, 9723, 6922, 28371254835000, 1245325902325⟩,
  ⟨146456937690545883, 601, 10229, 7107, 29519346087000, 1233808000665⟩,
  ⟨146716777866594741, 571, 10134, 7045, 29519346087000, 1233808000665⟩,
  ⟨147637479713359082, 601, 9627, 6806, 28371254835000, 1245325902325⟩,
  ⟨142541194480319320, 611, 9812, 7324, 26498870676000, 1250496979965⟩,
  ⟨144608218584935702, 542, 10259, 7206, 28714555068000, 1228791829495⟩,
  ⟨140076728139000810, 670, 9816, 7466, 26488243551000, 1265006777545⟩,
  ⟨142556631304888340, 611, 9812, 7324, 26498870676000, 1251496979965⟩,
  ⟨138184470995245352, 568, 10108, 7568, 27264825819000, 1256425984605⟩,
  ⟨142148855566932972, 620, 9700, 7349, 26000000000000, 1260000000000⟩,
  ⟨144379083036912058, 539, 10325, 7222, 29519346087000, 1233808000665⟩,
  ⟨136458553617245172, 620, 10200, 7699, 30000000000000, 1330000000000⟩,
  ⟨134594661928182661, 583, 10068, 7765, 25751130996000, 1261261355765⟩,
  ⟨137879548056950131, 661, 9937, 7587, 26488243551000, 1265006777545⟩,
  ⟨146465416585799982, 568, 9893, 7112, 28371254835000, 1256425984605⟩,
  ⟨166888877170994208, 611, 4619, 2310, 26498870676000, 1251496979965⟩,
  ⟨152396279285833728, 611, 8150, 5651, 27264825819000, 1251496979965⟩,
  ⟨144589130151122101, 539, 9994, 7213, 28371254835000, 1245325902325⟩,
  ⟨150403943209271038, 611, 9284, 6202, 29519346087000, 1251496979965⟩,
  ⟨159200765098015330, 611, 6716, 4217, 32264825819000, 1251496979965⟩,
  ⟨149527064779778203, 611, 9148, 6367, 28371254835000, 1251496979965⟩,
  ⟨151342442276212768, 611, 8713, 5932, 28371254835000, 1251496979965⟩,
  ⟨150328824140453056, 611, 9302, 6220, 29519346087000, 1251496979965⟩,
  ⟨147607355243318663, 611, 9608, 6827, 28371254835000, 1251496979965⟩
]

theorem packet_split_s2 {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ 2346)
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
    (lo : 2343 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2346)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {pc dc wc oC sC fP eP vP : ℕ}
    (hP : Nonempty (Packet F Crt terminalShape (pc + fP + oC * eP + sC * vP) oC sC (dc + eP) (wc + vP) (wc / 2 + vP)))
    (hfit : fitsAnyBookS2 booksS2 pc dc wc oC sC fP eP vP = true) :
    Γ.card ≤ 274800562983241736 := by
  obtain ⟨P⟩ := hP
  unfold fitsAnyBookS2 booksS2 at hfit
  rw [List.any_eq_true] at hfit
  obtain ⟨bk, hmem, hbk⟩ := hfit
  unfold fitsBookS2 at hbk
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hbk
  obtain ⟨⟨⟨hbg, hbmw⟩, hax⟩, hbf⟩ := hbk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end
end Koala6978.Band78A1.RescueSpecs
