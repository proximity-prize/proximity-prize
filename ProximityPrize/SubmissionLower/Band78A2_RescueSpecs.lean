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
  ⟨152904795773519912, 611, 9806, 6787, 28714555068000, 1328791829495⟩,
  ⟨159777747766435644, 950, 9200, 6134, 28000000000000, 1450000000000⟩,
  ⟨145953659387415309, 620, 10153, 7134, 30000000000000, 1228791829495⟩,
  ⟨142543593451588875, 611, 9812, 7324, 26498870676000, 1250496979965⟩,
  ⟨154208205522482565, 950, 9709, 6690, 28714555068000, 1261261355765⟩,
  ⟨136452839763945707, 620, 10200, 7699, 30000000000000, 1330000000000⟩,
  ⟨160097794123417060, 542, 8825, 5806, 28714555068000, 1328791829495⟩,
  ⟨144602504731636237, 542, 10259, 7206, 28714555068000, 1228791829495⟩,
  ⟨156356299034405807, 482, 9612, 6560, 28714555068000, 1228791829495⟩,
  ⟨131210767994528618, 583, 10253, 7951, 25751130996000, 1261261355765⟩,
  ⟨142143141713633507, 620, 9700, 7349, 26000000000000, 1260000000000⟩,
  ⟨157465356556895204, 611, 9389, 6370, 28714555068000, 1250496979965⟩,
  ⟨172370411267204212, 583, 4539, 2270, 25751130996000, 1361261355765⟩,
  ⟨155396266058159279, 950, 13400, 6700, 32000000000000, 1450000000000⟩,
  ⟨134588948074883196, 583, 10068, 7765, 25751130996000, 1261261355765⟩,
  ⟨164292292679695672, 542, 7663, 4932, 28714555068000, 1540043718150⟩,
  ⟨159893693268730436, 611, 8281, 5826, 26498870676000, 1350496979965⟩,
  ⟨141780326491258901, 573, 9820, 7366, 26498870676000, 1250496979965⟩,
  ⟨157213810750695780, 481, 9407, 6388, 28714555068000, 1228791829495⟩,
  ⟨156541592240215889, 611, 9045, 6590, 26498870676000, 1350496979965⟩,
  ⟨158928552720080745, 611, 9162, 6143, 28714555068000, 1328791829495⟩,
  ⟨163463157186694622, 379, 7728, 4933, 32000000000000, 1330000000000⟩,
  ⟨173030922740371655, 950, 5800, 2900, 54000000000000, 1450000000000⟩,
  ⟨133826133218327706, 950, 10077, 7807, 25751130996000, 1261261355765⟩,
  ⟨131919096075895199, 583, 10214, 7912, 25751130996000, 1261261355765⟩,
  ⟨146528095739127603, 611, 9679, 7224, 26498870676000, 1550496979965⟩,
  ⟨144584310003622504, 542, 10259, 7207, 28714555068000, 1228791829495⟩,
  ⟨172199123160482037, 583, 4909, 2455, 25751130996000, 1550496979965⟩,
  ⟨157110293537974727, 473, 9436, 6417, 28714555068000, 1228791829495⟩,
  ⟨160896096957327588, 950, 11600, 5800, 28000000000000, 1450000000000⟩,
  ⟨155337394265427091, 452, 9635, 6616, 28714555068000, 1228791829495⟩,
  ⟨142124978193790279, 620, 9700, 7350, 26000000000000, 1260000000000⟩,
  ⟨136434746244102479, 620, 10200, 7700, 30000000000000, 1330000000000⟩,
  ⟨172560641570687662, 317, 4619, 2310, 32000000000000, 1330000000000⟩,
  ⟨154067554017884311, 446, 9541, 6729, 32000000000000, 1330000000000⟩,
  ⟨158877997310023798, 485, 9380, 6255, 32000000000000, 1330000000000⟩,
  ⟨157812912630072551, 498, 9032, 6522, 32000000000000, 1330000000000⟩,
  ⟨134570785816395733, 583, 10068, 7766, 25751130996000, 1261261355765⟩,
  ⟨133771646442546257, 583, 10112, 7810, 25751130996000, 1261261355765⟩,
  ⟨142525420428725612, 611, 9812, 7325, 26498870676000, 1250496979965⟩,
  ⟨157028193679595754, 474, 9459, 6440, 28714555068000, 1228791829495⟩,
  ⟨155414239578020739, 950, 13398, 6699, 32000000000000, 1450000000000⟩,
  ⟨155414239578020739, 950, 13398, 6699, 32000000000000, 1450000000000⟩,
  ⟨159577100399351818, 611, 8811, 6356, 26498870676000, 1550496979965⟩,
  ⟨148541113767807662, 542, 10056, 7037, 33714555068000, 1328791829495⟩,
  ⟨161477332818936574, 950, 8781, 5762, 28000000000000, 1528791829495⟩,
  ⟨158290153853064113, 611, 9346, 6327, 28714555068000, 1328791829495⟩
]

theorem packet_split_s2 {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ 2387)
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
    (lo : 2385 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2387)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {pc dc wc oC sC fP eP vP : ℕ}
    (hP : Nonempty (Packet F Crt terminalShape (pc + fP + oC * eP + sC * vP) oC sC (dc + eP) (wc + vP) (wc / 2 + vP)))
    (hfit : fitsAnyBookS2 booksS2 pc dc wc oC sC fP eP vP = true) :
    Γ.card ≤ 274794849129942271 := by
  obtain ⟨P⟩ := hP
  unfold fitsAnyBookS2 booksS2 at hfit
  rw [List.any_eq_true] at hfit
  obtain ⟨bk, hmem, hbk⟩ := hfit
  unfold fitsBookS2 at hbk
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hbk
  obtain ⟨⟨⟨hbg, hbmw⟩, hax⟩, hbf⟩ := hbk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact count_30 F Crt (reprice P hbg hbmw hax (by dsimp only [book_30] at hbf ⊢; omega)) lo hi noPole res
  · exact count_2 F Crt (reprice P hbg hbmw hax (by dsimp only [book_2] at hbf ⊢; omega)) lo hi noPole res
  · exact count_45 F Crt (reprice P hbg hbmw hax (by dsimp only [book_45] at hbf ⊢; omega)) lo hi noPole res
  · exact count_26 F Crt (reprice P hbg hbmw hax (by dsimp only [book_26] at hbf ⊢; omega)) lo hi noPole res
  · exact count_44 F Crt (reprice P hbg hbmw hax (by dsimp only [book_44] at hbf ⊢; omega)) lo hi noPole res
  · exact count_27 F Crt (reprice P hbg hbmw hax (by dsimp only [book_27] at hbf ⊢; omega)) lo hi noPole res
  · exact count_35 F Crt (reprice P hbg hbmw hax (by dsimp only [book_35] at hbf ⊢; omega)) lo hi noPole res
  · exact count_24 F Crt (reprice P hbg hbmw hax (by dsimp only [book_24] at hbf ⊢; omega)) lo hi noPole res
  · exact count_15 F Crt (reprice P hbg hbmw hax (by dsimp only [book_15] at hbf ⊢; omega)) lo hi noPole res
  · exact count_14 F Crt (reprice P hbg hbmw hax (by dsimp only [book_14] at hbf ⊢; omega)) lo hi noPole res
  · exact count_28 F Crt (reprice P hbg hbmw hax (by dsimp only [book_28] at hbf ⊢; omega)) lo hi noPole res
  · exact count_42 F Crt (reprice P hbg hbmw hax (by dsimp only [book_42] at hbf ⊢; omega)) lo hi noPole res
  · exact count_46 F Crt (reprice P hbg hbmw hax (by dsimp only [book_46] at hbf ⊢; omega)) lo hi noPole res
  · exact count_3 F Crt (reprice P hbg hbmw hax (by dsimp only [book_3] at hbf ⊢; omega)) lo hi noPole res
  · exact count_29 F Crt (reprice P hbg hbmw hax (by dsimp only [book_29] at hbf ⊢; omega)) lo hi noPole res
  · exact count_38 F Crt (reprice P hbg hbmw hax (by dsimp only [book_38] at hbf ⊢; omega)) lo hi noPole res
  · exact count_40 F Crt (reprice P hbg hbmw hax (by dsimp only [book_40] at hbf ⊢; omega)) lo hi noPole res
  · exact count_17 F Crt (reprice P hbg hbmw hax (by dsimp only [book_17] at hbf ⊢; omega)) lo hi noPole res
  · exact count_18 F Crt (reprice P hbg hbmw hax (by dsimp only [book_18] at hbf ⊢; omega)) lo hi noPole res
  · exact count_37 F Crt (reprice P hbg hbmw hax (by dsimp only [book_37] at hbf ⊢; omega)) lo hi noPole res
  · exact count_34 F Crt (reprice P hbg hbmw hax (by dsimp only [book_34] at hbf ⊢; omega)) lo hi noPole res
  · exact count_7 F Crt (reprice P hbg hbmw hax (by dsimp only [book_7] at hbf ⊢; omega)) lo hi noPole res
  · exact count_0 F Crt (reprice P hbg hbmw hax (by dsimp only [book_0] at hbf ⊢; omega)) lo hi noPole res
  · exact count_43 F Crt (reprice P hbg hbmw hax (by dsimp only [book_43] at hbf ⊢; omega)) lo hi noPole res
  · exact count_13 F Crt (reprice P hbg hbmw hax (by dsimp only [book_13] at hbf ⊢; omega)) lo hi noPole res
  · exact count_41 F Crt (reprice P hbg hbmw hax (by dsimp only [book_41] at hbf ⊢; omega)) lo hi noPole res
  · exact count_22 F Crt (reprice P hbg hbmw hax (by dsimp only [book_22] at hbf ⊢; omega)) lo hi noPole res
  · exact count_36 F Crt (reprice P hbg hbmw hax (by dsimp only [book_36] at hbf ⊢; omega)) lo hi noPole res
  · exact count_16 F Crt (reprice P hbg hbmw hax (by dsimp only [book_16] at hbf ⊢; omega)) lo hi noPole res
  · exact count_1 F Crt (reprice P hbg hbmw hax (by dsimp only [book_1] at hbf ⊢; omega)) lo hi noPole res
  · exact count_21 F Crt (reprice P hbg hbmw hax (by dsimp only [book_21] at hbf ⊢; omega)) lo hi noPole res
  · exact count_4 F Crt (reprice P hbg hbmw hax (by dsimp only [book_4] at hbf ⊢; omega)) lo hi noPole res
  · exact count_5 F Crt (reprice P hbg hbmw hax (by dsimp only [book_5] at hbf ⊢; omega)) lo hi noPole res
  · exact count_6 F Crt (reprice P hbg hbmw hax (by dsimp only [book_6] at hbf ⊢; omega)) lo hi noPole res
  · exact count_8 F Crt (reprice P hbg hbmw hax (by dsimp only [book_8] at hbf ⊢; omega)) lo hi noPole res
  · exact count_9 F Crt (reprice P hbg hbmw hax (by dsimp only [book_9] at hbf ⊢; omega)) lo hi noPole res
  · exact count_10 F Crt (reprice P hbg hbmw hax (by dsimp only [book_10] at hbf ⊢; omega)) lo hi noPole res
  · exact count_11 F Crt (reprice P hbg hbmw hax (by dsimp only [book_11] at hbf ⊢; omega)) lo hi noPole res
  · exact count_12 F Crt (reprice P hbg hbmw hax (by dsimp only [book_12] at hbf ⊢; omega)) lo hi noPole res
  · exact count_19 F Crt (reprice P hbg hbmw hax (by dsimp only [book_19] at hbf ⊢; omega)) lo hi noPole res
  · exact count_20 F Crt (reprice P hbg hbmw hax (by dsimp only [book_20] at hbf ⊢; omega)) lo hi noPole res
  · exact count_23 F Crt (reprice P hbg hbmw hax (by dsimp only [book_23] at hbf ⊢; omega)) lo hi noPole res
  · exact count_25 F Crt (reprice P hbg hbmw hax (by dsimp only [book_25] at hbf ⊢; omega)) lo hi noPole res
  · exact count_31 F Crt (reprice P hbg hbmw hax (by dsimp only [book_31] at hbf ⊢; omega)) lo hi noPole res
  · exact count_32 F Crt (reprice P hbg hbmw hax (by dsimp only [book_32] at hbf ⊢; omega)) lo hi noPole res
  · exact count_33 F Crt (reprice P hbg hbmw hax (by dsimp only [book_33] at hbf ⊢; omega)) lo hi noPole res
  · exact count_39 F Crt (reprice P hbg hbmw hax (by dsimp only [book_39] at hbf ⊢; omega)) lo hi noPole res

end
end Koala6978.Band78A2.RescueSpecs
