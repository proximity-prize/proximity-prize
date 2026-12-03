import ProximityPrize.SubmissionLower.Band2295_RescueTables
import ProximityPrize.SubmissionLower.Band2295_WideProfilesA
import ProximityPrize.SubmissionLower.Band2295_WideProfilesB
import ProximityPrize.SubmissionLower.Band2295_WideProfilesC
import ProximityPrize.SubmissionLower.Band2295_WideProfilesD

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 2000000

namespace Koala6971.Band2295.ProfBridge

open Koala6971.Band2295.WideShrink (Profile)
open Koala6971.Band2295.WideProfiles
open Koala6971.Band2295.RescueTables (ProfId profParams)

noncomputable def profOf : ProfId → Profile
  | .p0_raw => WideProfiles.p0_raw
  | .p1_killH0 => WideProfiles.p1_killH0
  | .p2_killH1 => WideProfiles.p2_killH1
  | .p4_killH3 => WideProfiles.p4_killH3
  | .p8_all5_mid => WideProfiles.p8_all5_mid
  | .p9_all5_a3s1 => WideProfiles.p9_all5_a3s1
  | .p10_all5_a2s1 => WideProfiles.p10_all5_a2s1
  | .p10b_all5_a2s25 => WideProfiles.p10b_all5_a2s25
  | .p9b_all5_a3s9 => WideProfiles.p9b_all5_a3s9
  | .p9b2_all5_a3s12 => WideProfiles.p9b2_all5_a3s12
  | .p9c_all5_a3s15 => WideProfiles.p9c_all5_a3s15
  | .pC_h0H => WideProfiles.pC_h0H
  | .pC_h1H => WideProfiles.pC_h1H
  | .pC_h4H => WideProfiles.pC_h4H
  | .pC_h01H => WideProfiles.pC_h01H
  | .pC_h04H => WideProfiles.pC_h04H
  | .pC_h14H => WideProfiles.pC_h14H
  | .pC_h0234H => WideProfiles.pC_h0234H
  | .pC_h234D => WideProfiles.pC_h234D
  | .pC_h234_24 => WideProfiles.pC_h234_24
  | .pC_t0_234_24 => WideProfiles.pC_t0_234_24
  | .pC_h0H_234_24 => WideProfiles.pC_h0H_234_24
  | .pC_h0H_234_26 => WideProfiles.pC_h0H_234_26
  | .pC_h0_3700_234_26 => WideProfiles.pC_h0_3700_234_26
  | .pC_kH0_h14H => WideProfiles.pC_kH0_h14H
  | .pC_kH1_h24H => WideProfiles.pC_kH1_h24H
  | .pC_kH1_h0234H => WideProfiles.pC_kH1_h0234H
  | .pC_kH1_h234D => WideProfiles.pC_kH1_h234D
  | .pC_kH1_h0H_234_24 => WideProfiles.pC_kH1_h0H_234_24

theorem profValid (pid : ProfId) : (profOf pid).Valid := by
  cases pid
  · exact WideProfiles.p0_raw_valid
  · exact WideProfiles.p1_killH0_valid
  · exact WideProfiles.p2_killH1_valid
  · exact WideProfiles.p4_killH3_valid
  · exact WideProfiles.p8_all5_mid_valid
  · exact WideProfiles.p9_all5_a3s1_valid
  · exact WideProfiles.p10_all5_a2s1_valid
  · exact WideProfiles.p10b_all5_a2s25_valid
  · exact WideProfiles.p9b_all5_a3s9_valid
  · exact WideProfiles.p9b2_all5_a3s12_valid
  · exact WideProfiles.p9c_all5_a3s15_valid
  · exact WideProfiles.pC_h0H_valid
  · exact WideProfiles.pC_h1H_valid
  · exact WideProfiles.pC_h4H_valid
  · exact WideProfiles.pC_h01H_valid
  · exact WideProfiles.pC_h04H_valid
  · exact WideProfiles.pC_h14H_valid
  · exact WideProfiles.pC_h0234H_valid
  · exact WideProfiles.pC_h234D_valid
  · exact WideProfiles.pC_h234_24_valid
  · exact WideProfiles.pC_t0_234_24_valid
  · exact WideProfiles.pC_h0H_234_24_valid
  · exact WideProfiles.pC_h0H_234_26_valid
  · exact WideProfiles.pC_h0_3700_234_26_valid
  · exact WideProfiles.pC_kH0_h14H_valid
  · exact WideProfiles.pC_kH1_h24H_valid
  · exact WideProfiles.pC_kH1_h0234H_valid
  · exact WideProfiles.pC_kH1_h234D_valid
  · exact WideProfiles.pC_kH1_h0H_234_24_valid

theorem profParams_eq (pid : ProfId) :
    profParams pid = ((profOf pid).prefixCap, (profOf pid).degCap, (profOf pid).widCap,
      (profOf pid).retainedCredit 0, (profOf pid).retainedCredit 1) := by
  cases pid
  · simp [profParams, profOf, WideProfiles.p0_raw]
  · simp [profParams, profOf, WideProfiles.p1_killH0]
  · simp [profParams, profOf, WideProfiles.p2_killH1]
  · simp [profParams, profOf, WideProfiles.p4_killH3]
  · simp [profParams, profOf, WideProfiles.p8_all5_mid]
  · simp [profParams, profOf, WideProfiles.p9_all5_a3s1]
  · simp [profParams, profOf, WideProfiles.p10_all5_a2s1]
  · simp [profParams, profOf, WideProfiles.p10b_all5_a2s25]
  · simp [profParams, profOf, WideProfiles.p9b_all5_a3s9]
  · simp [profParams, profOf, WideProfiles.p9b2_all5_a3s12]
  · simp [profParams, profOf, WideProfiles.p9c_all5_a3s15]
  · simp [profParams, profOf, WideProfiles.pC_h0H]
  · simp [profParams, profOf, WideProfiles.pC_h1H]
  · simp [profParams, profOf, WideProfiles.pC_h4H]
  · simp [profParams, profOf, WideProfiles.pC_h01H]
  · simp [profParams, profOf, WideProfiles.pC_h04H]
  · simp [profParams, profOf, WideProfiles.pC_h14H]
  · simp [profParams, profOf, WideProfiles.pC_h0234H]
  · simp [profParams, profOf, WideProfiles.pC_h234D]
  · simp [profParams, profOf, WideProfiles.pC_h234_24]
  · simp [profParams, profOf, WideProfiles.pC_t0_234_24]
  · simp [profParams, profOf, WideProfiles.pC_h0H_234_24]
  · simp [profParams, profOf, WideProfiles.pC_h0H_234_26]
  · simp [profParams, profOf, WideProfiles.pC_h0_3700_234_26]
  · simp [profParams, profOf, WideProfiles.pC_kH0_h14H]
  · simp [profParams, profOf, WideProfiles.pC_kH1_h24H]
  · simp [profParams, profOf, WideProfiles.pC_kH1_h0234H]
  · simp [profParams, profOf, WideProfiles.pC_kH1_h234D]
  · simp [profParams, profOf, WideProfiles.pC_kH1_h0H_234_24]

section CountC1
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL poleProduct)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active mass sum_union_le sectionDegree)
open K1_14_3 (Surface Parent)
open Far6969RescueGeometry (Model Family word OnSurface)
open Koala6971.Band2295.WideShrink (Rows reprice_packet)
open Koala6971.Band2295.NormalMerge (NormalPiece)
open Koala6971.Band2295.RescueSpecs (BookId checkBook fitsAnyBook)
open scoped Classical BigOperators

/-- Sharper `NormalMerge` packet using `prof.retainedCredit 1` (since `c1 * m1 ≤ c1 * m1 + c2 * m2`). -/
theorem packet_of_profile_and_piece_c1 {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ 2325)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP) :
    Nonempty (Prefix6969Early.Packet F Crt
      (prof.prefixCap + feeP + prof.retainedCredit 0 * eP + prof.retainedCredit 1 * vP)
      (prof.retainedCredit 0) (prof.retainedCredit 1)
      (prof.degCap + eP) (prof.widCap + vP)) := by
  obtain ⟨J, C, A, count, ms, mg, mo, covered⟩ := R.main_prefix (hi.trans (by decide)) noPole residues
  let allSurf := A ∪ P.surfaces
  let allSrc := J.final ∪ P.src
  have hgeo : ∀ q ∈ allSurf, Parent q := fun q hq =>
    (mem_union.mp hq).elim (fun h => (mg q h).1) (P.geo q)
  have hterm : ∀ q ∈ allSurf, Koala6971.Band2295.Wide.SurfacePass Crt (word M) q := fun q hq =>
    (mem_union.mp hq).elim (fun h => (mg q h).2) (P.terminal q)
  have hact : ∀ I ∈ allSrc, Active I := fun I hI =>
    (mem_union.mp hI).elim (fun h => (J.kept_geom (mem_filter.mp h).1).1) (P.active I)
  have horg : ∀ q ∈ allSurf, ∃ I ∈ allSrc, q.asIdeal = I.comap toJet := fun q hq =>
    (mem_union.mp hq).elim
      (fun h => let ⟨I, hI, ho⟩ := mo q h; ⟨I, mem_union_left _ hI, ho⟩)
      (fun h => let ⟨I, hI, ho⟩ := P.origin q h; ⟨I, mem_union_right _ hI, ho⟩)
  obtain ⟨f, project⟩ := JointProjection.exists_product allSurf hgeo
  have measures := JointProjection.measures project allSrc hact horg
  have mdMain : mass J.final 0 ≤ prof.degCap := by
    have hq : (mass J.final 0 : ℚ) < ((prof.degCap + 1 : ℕ) : ℚ) := by
      have := (ms 0).trans_lt R.valid.deg_bound; push_cast; exact this
    have hn : mass J.final 0 < prof.degCap + 1 := by exact_mod_cast hq
    omega
  have mvMain : mass J.final 1 ≤ prof.widCap := by
    have hq : (mass J.final 1 : ℚ) < ((prof.widCap + 1 : ℕ) : ℚ) := by
      have := (ms 1).trans_lt R.valid.wid_bound; push_cast; exact this
    have hn : mass J.final 1 < prof.widCap + 1 := by exact_mod_cast hq
    omega
  have hm0_union : mass allSrc 0 ≤ mass J.final 0 + mass P.src 0 :=
    sum_union_le (fun I => sectionDegree I 0) J.final P.src
  have hm1_union : mass allSrc 1 ≤ mass J.final 1 + mass P.src 1 :=
    sum_union_le (fun I => sectionDegree I 1) J.final P.src
  have hretMain : prof.retainedCredit 0 * mass J.final 0 +
      prof.retainedCredit 1 * mass J.final 1 ≤ prof.retainedCharge J.final := by
    unfold Profile.retainedCharge
    simp only [Fin.sum_univ_four]
    omega
  have hdeg_f : f.natDegree ≤ mass J.final 0 + mass P.src 0 := measures.1.trans hm0_union
  have hwid_f : K1_14_4.seedDegree f ≤ mass J.final 1 + mass P.src 1 := measures.2.trans hm1_union
  have hord_le : prof.retainedCredit 0 * f.natDegree ≤
      prof.retainedCredit 0 * mass J.final 0 + prof.retainedCredit 0 * eP := by
    have h1 := Nat.mul_le_mul_left (prof.retainedCredit 0) (hdeg_f.trans (Nat.add_le_add_left P.mass0 _))
    rw [Nat.mul_add] at h1; exact h1
  have hseed_le : prof.retainedCredit 1 * K1_14_4.seedDegree f ≤
      prof.retainedCredit 1 * mass J.final 1 + prof.retainedCredit 1 * vP := by
    have h1 := Nat.mul_le_mul_left (prof.retainedCredit 1)
      (hwid_f.trans (Nat.add_le_add_left P.mass1 _))
    rw [Nat.mul_add] at h1; exact h1
  have hpaid_union := card_union_le C.paid P.paid
  have hPpaid := P.paid_le
  have hPm0 := P.mass0
  have hPm1 := P.mass1
  refine ⟨⟨C.paid ∪ P.paid, allSurf, f, project, hgeo, hterm,
    hdeg_f.trans (Nat.add_le_add mdMain hPm0),
    hwid_f.trans (Nat.add_le_add mvMain hPm1),
    by omega,
    ?_⟩⟩
  intro γ mem
  by_cases hall : ∀ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) ≠ 0
  · rcases covered γ (mem_filter.mpr ⟨mem, hall⟩) with paid | ⟨q, hq, hon⟩
    · exact Or.inl (mem_union_left _ paid)
    · exact Or.inr ⟨q, mem_union_left _ hq, hon⟩
  · push Not at hall
    rcases P.cover γ (mem_filter.mpr ⟨mem, hall⟩) with paid | ⟨q, hq, hon⟩
    · exact Or.inl (mem_union_right _ paid)
    · exact Or.inr ⟨q, mem_union_right _ hq, hon⟩

theorem count_of_fitsAnyBook_pid {pid : ProfId} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows (profOf pid) F Crt)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hok : let (pc, dc, wc, oC, sC) := profParams pid
      fitsAnyBook pc dc wc oC sC feeP eP vP = true) :
    Γ.card ≤ 274817704529640950 := by
  rw [profParams_eq pid] at hok
  dsimp only at hok
  unfold fitsAnyBook at hok
  obtain ⟨bk, _, hbk⟩ := List.any_eq_true.mp hok
  obtain ⟨P0⟩ := packet_of_profile_and_piece_c1 R hi noPoleBlock residues P
  unfold checkBook at hbk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbk
  obtain ⟨⟨hdeg, hwid⟩, hbill⟩ := hbk
  cases bk with
  | ord2242 => exact Band2295.OrdinaryClaim.count_2242 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | ord2295 => exact Band2295.OrdinaryClaim.count_2295 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | ord2320 => exact Band2295.OrdinaryClaim.count_2320 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m3660   => exact Band2295.MergeBook.count_book2285_m3660 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m4200   => exact Band2295.MergeBook.count_book2260_m4200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m4682   => exact Band2295.MergeBook.count_book2225_m4682 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m5100   => exact Band2295.MergeBook.count_book2190_m5100 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m5500   => exact Band2295.MergeBook.count_book2155_m5500 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m5640   => exact Band2295.MergeBookExtra.count_book2147_m5640 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m5800   => exact Band2295.MergeBook.count_book2130_m5800 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6250   => exact Band2295.MergeBook.count_book2095_m6250 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6420   => exact Band2295.MergeBookExtra.count_book2080_m6420 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6530   => exact Band2295.MergeBookExtra.count_book2070_m6530 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6650   => exact Band2295.MergeBook.count_book2055_m6650 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6780   => exact Band2295.MergeBookExtra.count_book2046_m6780 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6950   => exact Band2295.MergeBook.count_book2025_m6950 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7050   => exact Band2295.MergeBook.count_book2015_m7050 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7100   => exact Band2295.MergeBookExtra.count_book2012_m7100 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7200   => exact Band2295.MergeBook.count_book2000_m7200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7400   => exact Band2295.MergeBook.count_book1980_m7400 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7440   => exact Band2295.MergeBookExtra.count_book1976_m7440 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7550   => exact Band2295.MergeBook.count_book1965_m7550 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7580   => exact Band2295.MergeBookExtra.count_book1962_m7580 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7680   => exact Band2295.MergeBookExtra.count_book1951_m7680 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7740   => exact Band2295.MergeBookExtra.count_book1945_m7740 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7800   => exact Band2295.MergeBook.count_book1935_m7800 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7880   => exact Band2295.MergeBookExtra.count_book1930_m7880 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7950   => exact Band2295.MergeBookExtra.count_book1923_m7950 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m8050   => exact Band2295.MergeBookExtra.count_book1913_m8050 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues

end
end CountC1

end Koala6971.Band2295.ProfBridge
