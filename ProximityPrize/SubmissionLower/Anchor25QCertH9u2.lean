import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private abbrev pB_g9_2_0 := baseRank_91_45
private abbrev pT_g9_2_0 := tailRank_91_45
private theorem hpT_g9_2_0 : buildWUTables 91 45 = (pB_g9_2_0, pT_g9_2_0) := rank_eq_91_45
private abbrev pB_g9_2_2 := baseRank_84_41
private abbrev pT_g9_2_2 := tailRank_84_41
private theorem hpT_g9_2_2 : buildWUTables 84 41 = (pB_g9_2_2, pT_g9_2_2) := rank_eq_84_41
private abbrev pB_g9_2_7 := baseRank_74_36
private abbrev pT_g9_2_7 := tailRank_74_36
private theorem hpT_g9_2_7 : buildWUTables 74 36 = (pB_g9_2_7, pT_g9_2_7) := rank_eq_74_36
private abbrev pB_g9_2_8 := baseRank_71_34
private abbrev pT_g9_2_8 := tailRank_71_34
private theorem hpT_g9_2_8 : buildWUTables 71 34 = (pB_g9_2_8, pT_g9_2_8) := rank_eq_71_34
private abbrev pB_g9_2_11 := baseRank_79_41
private abbrev pT_g9_2_11 := tailRank_79_41
private theorem hpT_g9_2_11 : buildWUTables 79 41 = (pB_g9_2_11, pT_g9_2_11) := rank_eq_79_41
private abbrev pB_g9_2_16 := baseRank_75_36
private abbrev pT_g9_2_16 := tailRank_75_36
private theorem hpT_g9_2_16 : buildWUTables 75 36 = (pB_g9_2_16, pT_g9_2_16) := rank_eq_75_36
private abbrev pB_g9_2_21 := baseRank_82_40
private abbrev pT_g9_2_21 := tailRank_82_40
private theorem hpT_g9_2_21 : buildWUTables 82 40 = (pB_g9_2_21, pT_g9_2_21) := rank_eq_82_40
private def pTbl_g9_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_2_0, pT_g9_2_0)
  | 2 => (pB_g9_2_2, pT_g9_2_2)
  | 7 => (pB_g9_2_7, pT_g9_2_7)
  | 8 => (pB_g9_2_8, pT_g9_2_8)
  | 11 => (pB_g9_2_11, pT_g9_2_11)
  | 16 => (pB_g9_2_16, pT_g9_2_16)
  | 21 => (pB_g9_2_21, pT_g9_2_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_2_7_2 : statsWU 293 84 41 = (465696, 77719334, 25426576, 15506473906) := groupStats_293_84_41
private def ivs_g9_2_7 : List AQInterval := [⟨2, 250, 4, 897394, 2213197, 94048395514, 92827349212, 0⟩, ⟨2, 236, 2, 2213198, 4652284, 362149447828, 361635224596, 0⟩, ⟨2, 304, 3, 4652285, 6560000, 0, 0, 0⟩]
private def mask_g9_2_7 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465696, 77719334, 25426576, 15506473906)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_7 : checkProfileCanon true 7 9 2 ivs_g9_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_7) (mask := mask_g9_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_7_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_8_2 : statsWU 292 84 41 = (463848, 77177870, 25323417, 15347824954) := groupStats_292_84_41
private def ivs_g9_2_8 : List AQInterval := [⟨2, 255, 4, 1028465, 2399245, 71355946555, 69971851772, 0⟩, ⟨2, 239, 2, 2399246, 4959379, 334382519057, 333864497540, 0⟩, ⟨2, 306, 3, 4959380, 6560000, 0, 0, 0⟩]
private def mask_g9_2_8 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463848, 77177870, 25323417, 15347824954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_8 : checkProfileCanon true 8 9 2 ivs_g9_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_8) (mask := mask_g9_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_8_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_9_2 : statsWU 291 84 41 = (462000, 76638254, 25220258, 15190257082) := groupStats_291_84_41
private def ivs_g9_2_9 : List AQInterval := [⟨2, 258, 4, 1159536, 2552735, 37355956672, 36055042826, 0⟩, ⟨2, 241, 2, 2552736, 5124312, 317995036165, 317480250416, 0⟩, ⟨2, 308, 3, 5124313, 6560000, 0, 0, 0⟩]
private def mask_g9_2_9 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462000, 76638254, 25220258, 15190257082)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_9 : checkProfileCanon true 9 9 2 ivs_g9_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_9) (mask := mask_g9_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_9_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_10_2 : statsWU 290 84 41 = (460152, 76100486, 25117099, 15033766594) := groupStats_290_84_41
private def ivs_g9_2_10 : List AQInterval := [⟨2, 261, 4, 1290607, 2678924, 9563657436, 8481789114, 0⟩, ⟨2, 242, 2, 2678925, 5187560, 304089159085, 303584222360, 0⟩, ⟨2, 311, 3, 5187561, 6560000, 0, 0, 0⟩]
private def mask_g9_2_10 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460152, 76100486, 25117099, 15033766594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_10 : checkProfileCanon true 10 9 2 ivs_g9_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_10) (mask := mask_g9_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_10_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_11_2 : statsWU 289 84 41 = (458304, 75564566, 25013940, 14878349794) := groupStats_289_84_41
private def ivs_g9_2_11 : List AQInterval := [⟨2, 266, 4, 1421678, 2784462, 1741783493, 828890745, 0⟩, ⟨2, 243, 2, 2784463, 5180993, 307837531135, 307268055408, 0⟩, ⟨2, 314, 3, 5180994, 6560000, 0, 0, 0⟩]
private def mask_g9_2_11 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458304, 75564566, 25013940, 14878349794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_11 : checkProfileCanon true 11 9 2 ivs_g9_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_11) (mask := mask_g9_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_11_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_12_2 : statsWU 288 84 41 = (456456, 75030494, 24910781, 14724002986) := groupStats_288_84_41
private def ivs_g9_2_12 : List AQInterval := [⟨2, 267, 4, 1552749, 2692585, 0, 0, 0⟩, ⟨2, 266, 3, 2692586, 4480376, 49706377077, 48800062399, 0⟩, ⟨2, 247, 2, 4480377, 6560000, 0, 0, 0⟩]
private def mask_g9_2_12 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456456, 75030494, 24910781, 14724002986)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_12 : checkProfileCanon true 12 9 2 ivs_g9_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_12) (mask := mask_g9_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_12_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_13_2 : statsWU 287 84 41 = (454608, 74498270, 24807622, 14570722474) := groupStats_287_84_41
private def ivs_g9_2_13 : List AQInterval := [⟨2, 262, 4, 1683820, 2346052, 0, 0, 0⟩, ⟨2, 256, 3, 2346053, 3733603, 120438738842, 118834199506, 0⟩, ⟨2, 247, 2, 3733604, 6560000, 0, 0, 0⟩]
private def mask_g9_2_13 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (454608, 74498270, 24807622, 14570722474)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_13 : checkProfileCanon true 13 9 2 ivs_g9_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_13) (mask := mask_g9_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_13_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_14_0 : statsWU 291 91 45 = (532933, 89276547, 31463586, 17749724887) := groupStats_291_91_45
private def ivs_g9_2_14 : List AQInterval := [⟨0, 275, 4, 1814891, 3024384, 11977606783, 10897269333, 0⟩, ⟨0, 275, 3, 3024385, 4839620, 59908857978, 58877196164, 0⟩, ⟨0, 312, 3, 4839621, 6560000, 0, 0, 0⟩]
private def mask_g9_2_14 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532933, 89276547, 31463586, 17749724887)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_14 : checkProfileCanon true 14 9 2 ivs_g9_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_14) (mask := mask_g9_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_14_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_15_0 : statsWU 290 91 45 = (530771, 88647405, 31332785, 17566644565) := groupStats_290_91_45
private def ivs_g9_2_15 : List AQInterval := [⟨0, 278, 4, 1945962, 3020622, 0, 0, 0⟩, ⟨0, 274, 3, 3020623, 4771039, 52102924929, 51080767605, 0⟩, ⟨0, 254, 2, 4771040, 6560000, 0, 0, 0⟩]
private def mask_g9_2_15 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530771, 88647405, 31332785, 17566644565)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_15 : checkProfileCanon true 15 9 2 ivs_g9_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_15) (mask := mask_g9_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_15_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_16_0 : statsWU 289 91 45 = (528609, 88020425, 31201984, 17384820365) := groupStats_289_91_45
private theorem hst_g9_2_16_11 : statsWU 268 79 41 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_41
private def ivs_g9_2_16 : List AQInterval := [⟨0, 275, 4, 2077033, 2492652, 0, 0, 0⟩, ⟨11, 252, 3, 2492653, 4036883, 17923248559, 17148694632, 0⟩, ⟨11, 241, 2, 4036884, 6560000, 0, 0, 0⟩]
private def mask_g9_2_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528609, 88020425, 31201984, 17384820365)
  | 11 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_16 : checkProfileCanon true 16 9 2 ivs_g9_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_16) (mask := mask_g9_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_16_0.symm | inr hi => subst hi; exact hst_g9_2_16_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_17_11 : statsWU 267 79 41 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_41
private def ivs_g9_2_17 : List AQInterval := [⟨11, 248, 3, 2208104, 3467321, 57219073259, 55782145468, 0⟩, ⟨11, 240, 2, 3467322, 5889050, 87918330843, 87369019900, 0⟩, ⟨11, 251, 2, 5889051, 6560000, 0, 0, 0⟩]
private def mask_g9_2_17 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_17 : checkProfileCanon true 17 9 2 ivs_g9_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_17) (mask := mask_g9_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_17_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_18_11 : statsWU 266 79 41 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_41
private def ivs_g9_2_18 : List AQInterval := [⟨11, 252, 3, 2339175, 3767603, 37420111869, 36416851977, 0⟩, ⟨11, 246, 2, 3767604, 6475275, 66575023055, 66133444846, 0⟩, ⟨11, 258, 2, 6475276, 6560000, 0, 0, 0⟩]
private def mask_g9_2_18 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_18 : checkProfileCanon true 18 9 2 ivs_g9_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_18) (mask := mask_g9_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_18_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_19_11 : statsWU 265 79 41 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_41
private def ivs_g9_2_19 : List AQInterval := [⟨11, 255, 3, 2470246, 3962260, 22269369162, 21361442840, 0⟩, ⟨11, 244, 2, 3962261, 6560000, 10205172550, 9852217273, 0⟩]
private def mask_g9_2_19 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_19 : checkProfileCanon true 19 9 2 ivs_g9_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_19) (mask := mask_g9_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_19_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_20_11 : statsWU 264 79 41 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_41
private def ivs_g9_2_20 : List AQInterval := [⟨11, 258, 3, 2601317, 4112181, 11218947513, 10494968569, 0⟩, ⟨11, 244, 2, 4112182, 6560000, 0, 0, 0⟩]
private def mask_g9_2_20 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_20 : checkProfileCanon true 20 9 2 ivs_g9_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_20) (mask := mask_g9_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_20_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_21_11 : statsWU 263 79 41 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_41
private def ivs_g9_2_21 : List AQInterval := [⟨11, 261, 3, 2732388, 4241407, 1816053190, 1221620283, 0⟩, ⟨11, 245, 2, 4241408, 6560000, 0, 0, 0⟩]
private def mask_g9_2_21 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_21 : checkProfileCanon true 21 9 2 ivs_g9_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_21) (mask := mask_g9_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_22_2 : statsWU 278 84 41 = (437976, 69791414, 23879191, 13238571346) := groupStats_278_84_41
private def ivs_g9_2_22 : List AQInterval := [⟨2, 271, 3, 2863459, 4153501, 85210910309, 84064427225, 0⟩, ⟨2, 259, 2, 4153502, 6517332, 144124038705, 143546446999, 0⟩, ⟨2, 269, 2, 6517333, 6560000, 0, 0, 0⟩]
private def mask_g9_2_22 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437976, 69791414, 23879191, 13238571346)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_22 : checkProfileCanon true 22 9 2 ivs_g9_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_22) (mask := mask_g9_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_22_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_23_2 : statsWU 277 84 41 = (436128, 69277670, 23776032, 13095750514) := groupStats_277_84_41
private def ivs_g9_2_23 : List AQInterval := [⟨2, 275, 3, 2994530, 4381452, 61112528402, 60063397943, 0⟩, ⟨2, 256, 2, 4381453, 6560000, 20780854486, 20367489875, 0⟩]
private def mask_g9_2_23 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436128, 69277670, 23776032, 13095750514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_23 : checkProfileCanon true 23 9 2 ivs_g9_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_23) (mask := mask_g9_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_23_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_24_2 : statsWU 276 84 41 = (434280, 68765774, 23672873, 12953955322) := groupStats_276_84_41
private def ivs_g9_2_24 : List AQInterval := [⟨2, 278, 3, 3125601, 4557429, 36907412214, 36060875894, 0⟩, ⟨2, 257, 2, 4557430, 6560000, 0, 0, 0⟩]
private def mask_g9_2_24 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434280, 68765774, 23672873, 12953955322)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_24 : checkProfileCanon true 24 9 2 ivs_g9_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_24) (mask := mask_g9_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_24_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_25_2 : statsWU 275 84 41 = (432432, 68255726, 23569714, 12813182074) := groupStats_275_84_41
private def ivs_g9_2_25 : List AQInterval := [⟨2, 281, 3, 3256672, 4710424, 16593016472, 15891592001, 0⟩, ⟨2, 257, 2, 4710425, 6560000, 0, 0, 0⟩]
private def mask_g9_2_25 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432432, 68255726, 23569714, 12813182074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_25 : checkProfileCanon true 25 9 2 ivs_g9_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_25) (mask := mask_g9_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_25_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_26_2 : statsWU 274 84 41 = (430584, 67747526, 23466555, 12673427074) := groupStats_274_84_41
private def ivs_g9_2_26 : List AQInterval := [⟨2, 284, 3, 3387743, 4822990, 2024814374, 1321398795, 0⟩, ⟨2, 257, 2, 4822991, 6560000, 0, 0, 0⟩]
private def mask_g9_2_26 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430584, 67747526, 23466555, 12673427074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_26 : checkProfileCanon true 26 9 2 ivs_g9_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_26) (mask := mask_g9_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_26_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_27_2 : statsWU 273 84 41 = (428736, 67241174, 23363396, 12534686626) := groupStats_273_84_41
private def ivs_g9_2_27 : List AQInterval := [⟨2, 287, 3, 3518814, 4813164, 0, 0, 0⟩, ⟨2, 258, 2, 4813165, 6560000, 0, 0, 0⟩]
private def mask_g9_2_27 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428736, 67241174, 23363396, 12534686626)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_27 : checkProfileCanon true 27 9 2 ivs_g9_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_27) (mask := mask_g9_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_27_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_28_0 : statsWU 277 91 45 = (502665, 80665301, 29632372, 15299333545) := groupStats_277_91_45
private def ivs_g9_2_28 : List AQInterval := [⟨0, 292, 3, 3649885, 5185984, 12587922968, 11765366848, 0⟩, ⟨0, 261, 2, 5185985, 6560000, 0, 0, 0⟩]
private def mask_g9_2_28 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502665, 80665301, 29632372, 15299333545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_28 : checkProfileCanon true 28 9 2 ivs_g9_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_28) (mask := mask_g9_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_28_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_29_0 : statsWU 276 91 45 = (500503, 80066427, 29501571, 15133445447) := groupStats_276_91_45
private def ivs_g9_2_29 : List AQInterval := [⟨0, 296, 3, 3780956, 5325308, 686911923, 0, 0⟩, ⟨0, 261, 2, 5325309, 6560000, 0, 0, 0⟩]
private def mask_g9_2_29 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500503, 80066427, 29501571, 15133445447)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_29 : checkProfileCanon true 29 9 2 ivs_g9_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_29) (mask := mask_g9_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_29_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_30_0 : statsWU 275 91 45 = (498341, 79469715, 29370770, 14968752935) := groupStats_275_91_45
private def ivs_g9_2_30 : List AQInterval := [⟨0, 299, 3, 3912027, 5310014, 0, 0, 0⟩, ⟨0, 262, 2, 5310015, 6560000, 0, 0, 0⟩]
private def mask_g9_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498341, 79469715, 29370770, 14968752935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_30 : checkProfileCanon true 30 9 2 ivs_g9_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_30) (mask := mask_g9_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_31_0 : statsWU 274 91 45 = (496179, 78875165, 29239969, 14805251685) := groupStats_274_91_45
private def ivs_g9_2_31 : List AQInterval := [⟨0, 295, 3, 4043098, 4998845, 0, 0, 0⟩, ⟨0, 262, 2, 4998846, 6560000, 0, 0, 0⟩]
private def mask_g9_2_31 (i : Nat) : Bool := (i == 0)
private def pSt_g9_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496179, 78875165, 29239969, 14805251685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_31 : checkProfileCanon true 31 9 2 ivs_g9_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_31) (mask := mask_g9_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_0.symm)
    (by intro i hi; unfold mask_g9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_31_0.symm)
    (by decide +kernel)

private theorem hst_g9_2_32_0 : statsWU 273 91 45 = (494017, 78282777, 29109168, 14642937373) := groupStats_273_91_45
private theorem hst_g9_2_32_11 : statsWU 252 79 41 = (350140, 50808840, 17934220, 8750553740) := groupStats_252_79_41
private def ivs_g9_2_32 : List AQInterval := [⟨0, 297, 3, 4174169, 4541596, 0, 0, 0⟩, ⟨11, 251, 2, 4541597, 6243881, 58501371956, 57430909240, 0⟩, ⟨11, 255, 2, 6243882, 6560000, 0, 0, 0⟩]
private def mask_g9_2_32 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494017, 78282777, 29109168, 14642937373)
  | 11 => (350140, 50808840, 17934220, 8750553740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_32 : checkProfileCanon true 32 9 2 ivs_g9_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_32) (mask := mask_g9_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_32_0.symm | inr hi => subst hi; exact hst_g9_2_32_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_33_8 : statsWU 184 71 34 = (198835, 21674345, 9075815, 2754952025) := groupStats_184_71_34
private def ivs_g9_2_33 : List AQInterval := [⟨8, 208, 2, 4305240, 6560000, 0, 0, 0⟩]
private def mask_g9_2_33 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (198835, 21674345, 9075815, 2754952025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_33 : checkProfileCanon true 33 9 2 ivs_g9_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_33) (mask := mask_g9_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_33_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_34_8 : statsWU 183 71 34 = (197505, 21429625, 9013130, 2709923545) := groupStats_183_71_34
private def ivs_g9_2_34 : List AQInterval := [⟨8, 212, 2, 4436311, 6560000, 0, 0, 0⟩]
private def mask_g9_2_34 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (197505, 21429625, 9013130, 2709923545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_34 : checkProfileCanon true 34 9 2 ivs_g9_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_34) (mask := mask_g9_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_34_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_35_7 : statsWU 188 74 36 = (219336, 24501659, 10433926, 3185572091) := groupStats_188_74_36
private def ivs_g9_2_35 : List AQInterval := [⟨7, 212, 2, 4567382, 6560000, 0, 0, 0⟩]
private def mask_g9_2_35 (i : Nat) : Bool := (i == 7)
private def pSt_g9_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (219336, 24501659, 10433926, 3185572091)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_35 : checkProfileCanon true 35 9 2 ivs_g9_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_35) (mask := mask_g9_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_7.symm)
    (by intro i hi; unfold mask_g9_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_35_7.symm)
    (by decide +kernel)

private theorem hst_g9_2_36_7 : statsWU 187 74 36 = (217893, 24230375, 10362997, 3134570699) := groupStats_187_74_36
private def ivs_g9_2_36 : List AQInterval := [⟨7, 216, 2, 4698453, 6560000, 0, 0, 0⟩]
private def mask_g9_2_36 (i : Nat) : Bool := (i == 7)
private def pSt_g9_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (217893, 24230375, 10362997, 3134570699)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_36 : checkProfileCanon true 36 9 2 ivs_g9_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_36) (mask := mask_g9_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_7.symm)
    (by intro i hi; unfold mask_g9_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_36_7.symm)
    (by decide +kernel)

private theorem hst_g9_2_37_16 : statsWU 230 75 36 = (286380, 38120360, 13895794, 6003065740) := groupStats_230_75_36
private def ivs_g9_2_37 : List AQInterval := [⟨16, 245, 2, 4829524, 6560000, 38660646036, 38143661463, 0⟩]
private def mask_g9_2_37 (i : Nat) : Bool := (i == 16)
private def pSt_g9_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (286380, 38120360, 13895794, 6003065740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_37 : checkProfileCanon true 37 9 2 ivs_g9_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_37) (mask := mask_g9_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_16.symm)
    (by intro i hi; unfold mask_g9_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_37_16.symm)
    (by decide +kernel)

private theorem hst_g9_2_38_21 : statsWU 236 82 40 = (345548, 47599237, 18310026, 7713581617) := groupStats_236_82_40
private def ivs_g9_2_38 : List AQInterval := [⟨21, 257, 2, 4960595, 6322337, 53810750774, 51699072210, 0⟩, ⟨21, 256, 2, 6322338, 6560000, 0, 0, 0⟩]
private def mask_g9_2_38 (i : Nat) : Bool := (i == 21)
private def pSt_g9_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (345548, 47599237, 18310026, 7713581617)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_38 : checkProfileCanon true 38 9 2 ivs_g9_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_38) (mask := mask_g9_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_21.symm)
    (by intro i hi; unfold mask_g9_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_38_21.symm)
    (by decide +kernel)

private theorem hst_g9_2_39_21 : statsWU 235 82 40 = (343785, 47183169, 18213963, 7615389569) := groupStats_235_82_40
private def ivs_g9_2_39 : List AQInterval := [⟨21, 258, 2, 5091666, 6560000, 27872971046, 27312350136, 0⟩]
private def mask_g9_2_39 (i : Nat) : Bool := (i == 21)
private def pSt_g9_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (343785, 47183169, 18213963, 7615389569)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_39 : checkProfileCanon true 39 9 2 ivs_g9_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_39) (mask := mask_g9_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_21.symm)
    (by intro i hi; unfold mask_g9_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_39_21.symm)
    (by decide +kernel)

private theorem hst_g9_2_40_11 : statsWU 244 79 41 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_41
private def ivs_g9_2_40 : List AQInterval := [⟨11, 259, 2, 5222737, 6560000, 21381038414, 20743937298, 0⟩]
private def mask_g9_2_40 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337020, 47548520, 17245420, 7940295340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_40 : checkProfileCanon true 40 9 2 ivs_g9_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_40) (mask := mask_g9_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_40_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_41_11 : statsWU 243 79 41 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_41
private def ivs_g9_2_41 : List AQInterval := [⟨11, 259, 2, 5353808, 6560000, 8899311810, 8450812753, 0⟩]
private def mask_g9_2_41 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_41 : checkProfileCanon true 41 9 2 ivs_g9_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_41) (mask := mask_g9_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_41_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_42_11 : statsWU 242 79 41 = (333740, 46749840, 17073220, 7745815940) := groupStats_242_79_41
private def ivs_g9_2_42 : List AQInterval := [⟨11, 259, 2, 5484879, 6560000, 545731249, 14024559, 0⟩]
private def mask_g9_2_42 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333740, 46749840, 17073220, 7745815940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_42 : checkProfileCanon true 42 9 2 ivs_g9_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_42) (mask := mask_g9_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_42_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_43_2 : statsWU 257 84 41 = (399168, 59390870, 21712852, 10449802594) := groupStats_257_84_41
private def ivs_g9_2_43 : List AQInterval := [⟨2, 274, 2, 5615950, 6560000, 75790951690, 74744683988, 0⟩]
private def mask_g9_2_43 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (399168, 59390870, 21712852, 10449802594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_43 : checkProfileCanon true 43 9 2 ivs_g9_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_43) (mask := mask_g9_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_43_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_44_2 : statsWU 256 84 41 = (397320, 58915934, 21609693, 10327744042) := groupStats_256_84_41
private def ivs_g9_2_44 : List AQInterval := [⟨2, 273, 2, 5747021, 6560000, 44832417706, 44162725421, 0⟩]
private def mask_g9_2_44 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (397320, 58915934, 21609693, 10327744042)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_44 : checkProfileCanon true 44 9 2 ivs_g9_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_44) (mask := mask_g9_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_44_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_45_2 : statsWU 255 84 41 = (395472, 58442846, 21506534, 10206633514) := groupStats_255_84_41
private def ivs_g9_2_45 : List AQInterval := [⟨2, 273, 2, 5878092, 6560000, 22162288787, 21687169822, 0⟩]
private def mask_g9_2_45 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395472, 58442846, 21506534, 10206633514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_45 : checkProfileCanon true 45 9 2 ivs_g9_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_45) (mask := mask_g9_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_45_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_46_2 : statsWU 254 84 41 = (393624, 57971606, 21403375, 10086467314) := groupStats_254_84_41
private def ivs_g9_2_46 : List AQInterval := [⟨2, 273, 2, 6009163, 6560000, 15615024427, 15109288433, 0⟩]
private def mask_g9_2_46 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393624, 57971606, 21403375, 10086467314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_46 : checkProfileCanon true 46 9 2 ivs_g9_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_46) (mask := mask_g9_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_46_2.symm)
    (by decide +kernel)

theorem groupHi_9_2_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g9_2_7, hpr_g9_2_7⟩
  | 8 => exact ⟨ivs_g9_2_8, hpr_g9_2_8⟩
  | 9 => exact ⟨ivs_g9_2_9, hpr_g9_2_9⟩
  | 10 => exact ⟨ivs_g9_2_10, hpr_g9_2_10⟩
  | 11 => exact ⟨ivs_g9_2_11, hpr_g9_2_11⟩
  | 12 => exact ⟨ivs_g9_2_12, hpr_g9_2_12⟩
  | 13 => exact ⟨ivs_g9_2_13, hpr_g9_2_13⟩
  | 14 => exact ⟨ivs_g9_2_14, hpr_g9_2_14⟩
  | 15 => exact ⟨ivs_g9_2_15, hpr_g9_2_15⟩
  | 16 => exact ⟨ivs_g9_2_16, hpr_g9_2_16⟩
  | 17 => exact ⟨ivs_g9_2_17, hpr_g9_2_17⟩
  | 18 => exact ⟨ivs_g9_2_18, hpr_g9_2_18⟩
  | 19 => exact ⟨ivs_g9_2_19, hpr_g9_2_19⟩
  | 20 => exact ⟨ivs_g9_2_20, hpr_g9_2_20⟩
  | 21 => exact ⟨ivs_g9_2_21, hpr_g9_2_21⟩
  | 22 => exact ⟨ivs_g9_2_22, hpr_g9_2_22⟩
  | 23 => exact ⟨ivs_g9_2_23, hpr_g9_2_23⟩
  | 24 => exact ⟨ivs_g9_2_24, hpr_g9_2_24⟩
  | 25 => exact ⟨ivs_g9_2_25, hpr_g9_2_25⟩
  | 26 => exact ⟨ivs_g9_2_26, hpr_g9_2_26⟩
  | 27 => exact ⟨ivs_g9_2_27, hpr_g9_2_27⟩
  | 28 => exact ⟨ivs_g9_2_28, hpr_g9_2_28⟩
  | 29 => exact ⟨ivs_g9_2_29, hpr_g9_2_29⟩
  | 30 => exact ⟨ivs_g9_2_30, hpr_g9_2_30⟩
  | 31 => exact ⟨ivs_g9_2_31, hpr_g9_2_31⟩
  | 32 => exact ⟨ivs_g9_2_32, hpr_g9_2_32⟩
  | 33 => exact ⟨ivs_g9_2_33, hpr_g9_2_33⟩
  | 34 => exact ⟨ivs_g9_2_34, hpr_g9_2_34⟩
  | 35 => exact ⟨ivs_g9_2_35, hpr_g9_2_35⟩
  | 36 => exact ⟨ivs_g9_2_36, hpr_g9_2_36⟩
  | 37 => exact ⟨ivs_g9_2_37, hpr_g9_2_37⟩
  | 38 => exact ⟨ivs_g9_2_38, hpr_g9_2_38⟩
  | 39 => exact ⟨ivs_g9_2_39, hpr_g9_2_39⟩
  | 40 => exact ⟨ivs_g9_2_40, hpr_g9_2_40⟩
  | 41 => exact ⟨ivs_g9_2_41, hpr_g9_2_41⟩
  | 42 => exact ⟨ivs_g9_2_42, hpr_g9_2_42⟩
  | 43 => exact ⟨ivs_g9_2_43, hpr_g9_2_43⟩
  | 44 => exact ⟨ivs_g9_2_44, hpr_g9_2_44⟩
  | 45 => exact ⟨ivs_g9_2_45, hpr_g9_2_45⟩
  | 46 => exact ⟨ivs_g9_2_46, hpr_g9_2_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
