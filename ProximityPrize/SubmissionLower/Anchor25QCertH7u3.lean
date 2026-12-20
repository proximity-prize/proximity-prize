import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup48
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

private abbrev pB_g7_3_0 := baseRank_93_44
private abbrev pT_g7_3_0 := tailRank_93_44
private theorem hpT_g7_3_0 : buildWUTables 93 44 = (pB_g7_3_0, pT_g7_3_0) := rank_eq_93_44
private abbrev pB_g7_3_1 := baseRank_64_28
private abbrev pT_g7_3_1 := tailRank_64_28
private theorem hpT_g7_3_1 : buildWUTables 64 28 = (pB_g7_3_1, pT_g7_3_1) := rank_eq_64_28
private abbrev pB_g7_3_2 := baseRank_86_40
private abbrev pT_g7_3_2 := tailRank_86_40
private theorem hpT_g7_3_2 : buildWUTables 86 40 = (pB_g7_3_2, pT_g7_3_2) := rank_eq_86_40
private abbrev pB_g7_3_9 := baseRank_64_29
private abbrev pT_g7_3_9 := tailRank_64_29
private theorem hpT_g7_3_9 : buildWUTables 64 29 = (pB_g7_3_9, pT_g7_3_9) := rank_eq_64_29
private abbrev pB_g7_3_11 := baseRank_81_40
private abbrev pT_g7_3_11 := tailRank_81_40
private theorem hpT_g7_3_11 : buildWUTables 81 40 = (pB_g7_3_11, pT_g7_3_11) := rank_eq_81_40
private abbrev pB_g7_3_16 := baseRank_77_35
private abbrev pT_g7_3_16 := tailRank_77_35
private theorem hpT_g7_3_16 : buildWUTables 77 35 = (pB_g7_3_16, pT_g7_3_16) := rank_eq_77_35
private abbrev pB_g7_3_21 := baseRank_84_39
private abbrev pT_g7_3_21 := tailRank_84_39
private theorem hpT_g7_3_21 : buildWUTables 84 39 = (pB_g7_3_21, pT_g7_3_21) := rank_eq_84_39
private def pTbl_g7_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_3_0, pT_g7_3_0)
  | 1 => (pB_g7_3_1, pT_g7_3_1)
  | 2 => (pB_g7_3_2, pT_g7_3_2)
  | 9 => (pB_g7_3_9, pT_g7_3_9)
  | 11 => (pB_g7_3_11, pT_g7_3_11)
  | 16 => (pB_g7_3_16, pT_g7_3_16)
  | 21 => (pB_g7_3_21, pT_g7_3_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_3_4_2 : statsWU 296 86 40 = (489458, 82650957, 27295586, 16667164487) := groupStats_296_86_40
private def ivs_g7_3_4 : List AQInterval := [⟨2, 254, 6, 510881, 1430353, 0, 0, 0⟩, ⟨2, 233, 3, 1430354, 2648130, 376111085994, 375087976983, 0⟩, ⟨2, 280, 3, 2648131, 6560000, 0, 0, 0⟩]
private def mask_g7_3_4 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (489458, 82650957, 27295586, 16667164487)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_4 : checkProfileCanon true 4 7 3 ivs_g7_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_4) (mask := mask_g7_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_4_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_5_2 : statsWU 295 86 40 = (487531, 82080565, 27185665, 16498328455) := groupStats_295_86_40
private def ivs_g7_3_5 : List AQInterval := [⟨2, 248, 6, 641952, 1120393, 0, 0, 0⟩, ⟨2, 253, 5, 1120394, 2073947, 37282923203, 36141910175, 0⟩, ⟨2, 229, 2, 2073948, 6560000, 0, 0, 0⟩]
private def mask_g7_3_5 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (487531, 82080565, 27185665, 16498328455)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_5 : checkProfileCanon true 5 7 3 ivs_g7_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_5) (mask := mask_g7_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_5_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_6_2 : statsWU 294 86 40 = (485604, 81512100, 27075744, 16330631280) := groupStats_294_86_40
private def ivs_g7_3_6 : List AQInterval := [⟨2, 252, 6, 773023, 998459, 0, 0, 0⟩, ⟨2, 250, 5, 998460, 1835019, 102182412470, 99304288712, 0⟩, ⟨2, 227, 2, 1835020, 3995057, 508926438212, 508208653142, 0⟩, ⟨2, 284, 3, 3995058, 6560000, 0, 0, 0⟩]
private def mask_g7_3_6 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (485604, 81512100, 27075744, 16330631280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_6 : checkProfileCanon true 6 7 3 ivs_g7_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_6) (mask := mask_g7_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_6_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_7_2 : statsWU 293 86 40 = (483677, 80945562, 26965823, 16164069108) := groupStats_293_86_40
private def ivs_g7_3_7 : List AQInterval := [⟨2, 251, 5, 904094, 1764097, 121867637966, 119943376595, 0⟩, ⟨2, 257, 4, 1764098, 2964179, 94556428008, 93412251381, 0⟩, ⟨2, 285, 3, 2964180, 6560000, 0, 0, 0⟩]
private def mask_g7_3_7 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (483677, 80945562, 26965823, 16164069108)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_7 : checkProfileCanon true 7 7 3 ivs_g7_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_7) (mask := mask_g7_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_7_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_8_2 : statsWU 292 86 40 = (481750, 80380951, 26855902, 15998638085) := groupStats_292_86_40
private def ivs_g7_3_8 : List AQInterval := [⟨2, 259, 5, 1035165, 2022577, 88962868322, 87211303125, 0⟩, ⟨2, 245, 3, 2022578, 3402296, 269928299176, 269038757895, 0⟩, ⟨2, 287, 3, 3402297, 6560000, 0, 0, 0⟩]
private def mask_g7_3_8 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (481750, 80380951, 26855902, 15998638085)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_8 : checkProfileCanon true 8 7 3 ivs_g7_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_8) (mask := mask_g7_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_8_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_9_2 : statsWU 291 86 40 = (479823, 79818267, 26745981, 15834334357) := groupStats_291_86_40
private def ivs_g7_3_9 : List AQInterval := [⟨2, 264, 5, 1166236, 2189500, 53820181323, 52381794006, 0⟩, ⟨2, 249, 3, 2189501, 3657282, 242681441701, 241790793532, 0⟩, ⟨2, 289, 3, 3657283, 6560000, 0, 0, 0⟩]
private def mask_g7_3_9 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (479823, 79818267, 26745981, 15834334357)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_9 : checkProfileCanon true 9 7 3 ivs_g7_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_9) (mask := mask_g7_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_9_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_10_2 : statsWU 290 86 40 = (477896, 79257510, 26636060, 15671154070) := groupStats_290_86_40
private def ivs_g7_3_10 : List AQInterval := [⟨2, 267, 5, 1297307, 2324996, 10157418969, 9003836801, 0⟩, ⟨2, 252, 3, 2324997, 3812226, 231109599179, 230242159562, 0⟩, ⟨2, 290, 3, 3812227, 6560000, 0, 0, 0⟩]
private def mask_g7_3_10 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (477896, 79257510, 26636060, 15671154070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_10 : checkProfileCanon true 10 7 3 ivs_g7_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_10) (mask := mask_g7_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_10_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_11_2 : statsWU 289 86 40 = (475969, 78698680, 26526139, 15509093370) := groupStats_289_86_40
private def ivs_g7_3_11 : List AQInterval := [⟨2, 272, 5, 1428378, 2348615, 0, 0, 0⟩, ⟨2, 274, 4, 2348616, 3663131, 11018405111, 10103195974, 0⟩, ⟨2, 292, 3, 3663132, 6560000, 0, 0, 0⟩]
private def mask_g7_3_11 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (475969, 78698680, 26526139, 15509093370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_11 : checkProfileCanon true 11 7 3 ivs_g7_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_11) (mask := mask_g7_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_11_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_12_2 : statsWU 288 86 40 = (474042, 78141777, 26416218, 15348148403) := groupStats_288_86_40
private def ivs_g7_3_12 : List AQInterval := [⟨2, 267, 5, 1559449, 1911888, 0, 0, 0⟩, ⟨2, 257, 4, 1911889, 2747721, 111351676136, 107940853369, 0⟩, ⟨2, 239, 2, 2747722, 5062230, 393138875972, 392644437864, 0⟩, ⟨2, 294, 3, 5062231, 6560000, 0, 0, 0⟩]
private def mask_g7_3_12 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (474042, 78141777, 26416218, 15348148403)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_12 : checkProfileCanon true 12 7 3 ivs_g7_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_12) (mask := mask_g7_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_12_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_13_0 : statsWU 292 93 44 = (554625, 93446250, 33401880, 18656843250) := groupStats_292_93_44
private def ivs_g7_3_13 : List AQInterval := [⟨0, 279, 5, 1690520, 2581556, 13533215897, 11393522970, 0⟩, ⟨0, 282, 4, 2581557, 3894871, 13828250113, 12559613933, 0⟩, ⟨0, 295, 3, 3894872, 6560000, 0, 0, 0⟩]
private def mask_g7_3_13 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (554625, 93446250, 33401880, 18656843250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_13 : checkProfileCanon true 13 7 3 ivs_g7_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_13) (mask := mask_g7_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_13_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_14_0 : statsWU 291 93 44 = (552375, 92789250, 33262935, 18464999250) := groupStats_291_93_44
private def ivs_g7_3_14 : List AQInterval := [⟨0, 278, 5, 1821591, 2396014, 0, 0, 0⟩, ⟨0, 276, 4, 2396015, 3529836, 78421186567, 77165446515, 0⟩, ⟨0, 243, 2, 3529837, 6560000, 0, 0, 0⟩]
private def mask_g7_3_14 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552375, 92789250, 33262935, 18464999250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_14 : checkProfileCanon true 14 7 3 ivs_g7_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_14) (mask := mask_g7_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_14_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_15_11 : statsWU 269 81 40 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_40
private def ivs_g7_3_15 : List AQInterval := [⟨11, 256, 4, 1952662, 2998229, 33609346580, 32584175979, 0⟩, ⟨11, 256, 3, 2998230, 4799713, 30014399545, 29394610030, 0⟩, ⟨11, 291, 3, 4799714, 6560000, 0, 0, 0⟩]
private def mask_g7_3_15 (i : Nat) : Bool := (i == 11)
private def pSt_g7_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_15 : checkProfileCanon true 15 7 3 ivs_g7_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_15) (mask := mask_g7_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_15_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_16_11 : statsWU 268 81 40 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_40
private def ivs_g7_3_16 : List AQInterval := [⟨11, 260, 4, 2083733, 3180684, 15308174976, 14512365214, 0⟩, ⟨11, 231, 2, 3180685, 5258806, 165593568654, 165094970287, 0⟩, ⟨11, 292, 3, 5258807, 6560000, 0, 0, 0⟩]
private def mask_g7_3_16 (i : Nat) : Bool := (i == 11)
private def pSt_g7_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_16 : checkProfileCanon true 16 7 3 ivs_g7_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_16) (mask := mask_g7_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_16_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_17_11 : statsWU 267 81 40 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_40
private def ivs_g7_3_17 : List AQInterval := [⟨11, 264, 4, 2214804, 3320273, 2172578688, 1371579476, 0⟩, ⟨11, 233, 2, 3320274, 5444040, 155439281866, 154949736695, 0⟩, ⟨11, 294, 3, 5444041, 6560000, 0, 0, 0⟩]
private def mask_g7_3_17 (i : Nat) : Bool := (i == 11)
private def pSt_g7_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_17 : checkProfileCanon true 17 7 3 ivs_g7_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_17) (mask := mask_g7_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_17_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_18_2 : statsWU 282 86 40 = (462480, 74840826, 25756692, 14405693170) := groupStats_282_86_40
private def ivs_g7_3_18 : List AQInterval := [⟨2, 277, 4, 2345875, 3348711, 63300080083, 62028505427, 0⟩, ⟨2, 274, 3, 3348712, 5053807, 88294273342, 87435159054, 0⟩, ⟨2, 301, 3, 5053808, 6560000, 0, 0, 0⟩]
private def mask_g7_3_18 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462480, 74840826, 25756692, 14405693170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_18 : checkProfileCanon true 18 7 3 ivs_g7_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_18) (mask := mask_g7_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_18_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_19_2 : statsWU 281 86 40 = (460553, 74297412, 25646771, 14252450422) := groupStats_281_86_40
private def ivs_g7_3_19 : List AQInterval := [⟨2, 281, 4, 2476946, 3532361, 30437392924, 29496883435, 0⟩, ⟨2, 278, 3, 3532362, 5302279, 56726591366, 55863621805, 0⟩, ⟨2, 302, 3, 5302280, 6560000, 0, 0, 0⟩]
private def mask_g7_3_19 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460553, 74297412, 25646771, 14252450422)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_19 : checkProfileCanon true 19 7 3 ivs_g7_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_19) (mask := mask_g7_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_19_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_20_2 : statsWU 280 86 40 = (458626, 73755925, 25536850, 14100292575) := groupStats_280_86_40
private def ivs_g7_3_20 : List AQInterval := [⟨2, 284, 4, 2608017, 3663700, 0, 0, 0⟩, ⟨2, 280, 3, 3663701, 5452621, 20562947349, 19806556435, 0⟩, ⟨2, 303, 3, 5452622, 6560000, 0, 0, 0⟩]
private def mask_g7_3_20 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458626, 73755925, 25536850, 14100292575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_20 : checkProfileCanon true 20 7 3 ivs_g7_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_20) (mask := mask_g7_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_20_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_21_2 : statsWU 279 86 40 = (456699, 73216365, 25426929, 13949215775) := groupStats_279_86_40
private def ivs_g7_3_21 : List AQInterval := [⟨2, 286, 4, 2739088, 3588966, 0, 0, 0⟩, ⟨2, 278, 3, 3588967, 5259451, 46171707572, 45281654933, 0⟩, ⟨2, 304, 3, 5259452, 6560000, 0, 0, 0⟩]
private def mask_g7_3_21 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456699, 73216365, 25426929, 13949215775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_21 : checkProfileCanon true 21 7 3 ivs_g7_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_21) (mask := mask_g7_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_21_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_22_0 : statsWU 283 93 44 = (534375, 87614250, 32151375, 16977092250) := groupStats_283_93_44
private def ivs_g7_3_22 : List AQInterval := [⟨0, 294, 4, 2870159, 3992583, 10291070022, 9184919374, 0⟩, ⟨0, 255, 2, 3992584, 5996397, 334975877234, 334084005187, 0⟩, ⟨0, 304, 3, 5996398, 6560000, 0, 0, 0⟩]
private def mask_g7_3_22 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534375, 87614250, 32151375, 16977092250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_22 : checkProfileCanon true 22 7 3 ivs_g7_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_22) (mask := mask_g7_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_22_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_23_0 : statsWU 282 93 44 = (532125, 86977500, 32012430, 16796892000) := groupStats_282_93_44
private def ivs_g7_3_23 : List AQInterval := [⟨0, 299, 4, 3001230, 4105536, 0, 0, 0⟩, ⟨0, 257, 2, 4105537, 6114665, 336370009292, 335535606735, 0⟩, ⟨0, 304, 3, 6114666, 6560000, 0, 0, 0⟩]
private def mask_g7_3_23 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532125, 86977500, 32012430, 16796892000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_23 : checkProfileCanon true 23 7 3 ivs_g7_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_23) (mask := mask_g7_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_23_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_24_0 : statsWU 281 93 44 = (529875, 86343000, 31873485, 16617963000) := groupStats_281_93_44
private def ivs_g7_3_24 : List AQInterval := [⟨0, 296, 4, 3132301, 3851845, 0, 0, 0⟩, ⟨0, 287, 3, 3851846, 5550047, 74185571303, 73298227026, 0⟩, ⟨0, 305, 3, 5550048, 6560000, 0, 0, 0⟩]
private def mask_g7_3_24 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529875, 86343000, 31873485, 16617963000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_24 : checkProfileCanon true 24 7 3 ivs_g7_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_24) (mask := mask_g7_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_24_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_25_0 : statsWU 280 93 44 = (527625, 85710750, 31734540, 16440300750) := groupStats_280_93_44
private theorem hst_g7_3_25_11 : statsWU 259 81 40 = (377979, 56355320, 19853799, 9974001940) := groupStats_259_81_40
private def ivs_g7_3_25 : List AQInterval := [⟨0, 299, 4, 3263372, 3453937, 0, 0, 0⟩, ⟨11, 263, 3, 3453938, 4718557, 35324437131, 34231086231, 0⟩, ⟨11, 242, 2, 4718558, 6560000, 0, 0, 0⟩]
private def mask_g7_3_25 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527625, 85710750, 31734540, 16440300750)
  | 11 => (377979, 56355320, 19853799, 9974001940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_25 : checkProfileCanon true 25 7 3 ivs_g7_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_25) (mask := mask_g7_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_25_0.symm | inr hi => subst hi; exact hst_g7_3_25_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_26_16 : statsWU 241 77 35 = (315018, 43821042, 15654366, 7224021672) := groupStats_241_77_35
private def ivs_g7_3_26 : List AQInterval := [⟨16, 254, 3, 3394443, 5270745, 21395862893, 20884985557, 0⟩, ⟨16, 231, 2, 5270746, 6560000, 0, 0, 0⟩]
private def mask_g7_3_26 (i : Nat) : Bool := (i == 16)
private def pSt_g7_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (315018, 43821042, 15654366, 7224021672)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_26 : checkProfileCanon true 26 7 3 ivs_g7_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_26) (mask := mask_g7_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_16.symm)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_26_16.symm)
    (by decide +kernel)

private theorem hst_g7_3_27_16 : statsWU 240 77 35 = (313470, 43447974, 15575448, 7134112284) := groupStats_240_77_35
private def ivs_g7_3_27 : List AQInterval := [⟨16, 257, 3, 3525514, 5440764, 1843802790, 1338387882, 0⟩, ⟨16, 233, 2, 5440765, 6560000, 0, 0, 0⟩]
private def mask_g7_3_27 (i : Nat) : Bool := (i == 16)
private def pSt_g7_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (313470, 43447974, 15575448, 7134112284)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_27 : checkProfileCanon true 27 7 3 ivs_g7_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_27) (mask := mask_g7_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_16.symm)
    (by intro i hi; unfold mask_g7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_27_16.symm)
    (by decide +kernel)

private theorem hst_g7_3_28_11 : statsWU 256 81 40 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_40
private def ivs_g7_3_28 : List AQInterval := [⟨11, 270, 3, 3656585, 4868041, 34537036916, 33595043270, 0⟩, ⟨11, 243, 2, 4868042, 6560000, 0, 0, 0⟩]
private def mask_g7_3_28 (i : Nat) : Bool := (i == 11)
private def pSt_g7_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_28 : checkProfileCanon true 28 7 3 ivs_g7_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_28) (mask := mask_g7_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_28_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_29_11 : statsWU 255 81 40 = (371091, 54581660, 19482995, 9517275880) := groupStats_255_81_40
private def ivs_g7_3_29 : List AQInterval := [⟨11, 273, 3, 3787656, 5093031, 15277111943, 14451017175, 0⟩, ⟨11, 244, 2, 5093032, 6560000, 0, 0, 0⟩]
private def mask_g7_3_29 (i : Nat) : Bool := (i == 11)
private def pSt_g7_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371091, 54581660, 19482995, 9517275880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_29 : checkProfileCanon true 29 7 3 ivs_g7_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_29) (mask := mask_g7_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_29_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_30_1 : statsWU 180 64 28 = (159877, 16848246, 6551970, 2085931314) := groupStats_180_64_28
private def ivs_g7_3_30 : List AQInterval := [⟨1, 196, 2, 3918727, 4945292, 26229711231, 25108451865, 0⟩, ⟨1, 213, 2, 4945293, 6247020, 0, 0, 0⟩, ⟨1, 223, 2, 6247021, 6560000, 0, 0, 0⟩]
private def mask_g7_3_30 (i : Nat) : Bool := (i == 1)
private def pSt_g7_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159877, 16848246, 6551970, 2085931314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_30 : checkProfileCanon true 30 7 3 ivs_g7_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_30) (mask := mask_g7_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_1.symm)
    (by intro i hi; unfold mask_g7_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_30_1.symm)
    (by decide +kernel)

private theorem hst_g7_3_31_2 : statsWU 269 86 40 = (437429, 67926750, 24327719, 12497057480) := groupStats_269_86_40
private def ivs_g7_3_31 : List AQInterval := [⟨2, 287, 3, 4049798, 5312089, 37550656151, 36701185343, 0⟩, ⟨2, 257, 2, 5312090, 6560000, 0, 0, 0⟩]
private def mask_g7_3_31 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437429, 67926750, 24327719, 12497057480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_31 : checkProfileCanon true 31 7 3 ivs_g7_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_31) (mask := mask_g7_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_31_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_32_2 : statsWU 268 86 40 = (435502, 67408387, 24217798, 12357617833) := groupStats_268_86_40
private def ivs_g7_3_32 : List AQInterval := [⟨2, 291, 3, 4180869, 5510923, 20562097783, 19499012851, 0⟩, ⟨2, 258, 2, 5510924, 6560000, 0, 0, 0⟩]
private def mask_g7_3_32 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435502, 67408387, 24217798, 12357617833)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_32 : checkProfileCanon true 32 7 3 ivs_g7_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_32) (mask := mask_g7_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_32_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_33_2 : statsWU 267 86 40 = (433575, 66891951, 24107877, 12219212985) := groupStats_267_86_40
private def ivs_g7_3_33 : List AQInterval := [⟨2, 295, 3, 4311940, 5666856, 11859561122, 11139260993, 0⟩, ⟨2, 260, 2, 5666857, 6560000, 0, 0, 0⟩]
private def mask_g7_3_33 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433575, 66891951, 24107877, 12219212985)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_33 : checkProfileCanon true 33 7 3 ivs_g7_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_33) (mask := mask_g7_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_33_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_34_2 : statsWU 266 86 40 = (431648, 66377442, 23997956, 12081839082) := groupStats_266_86_40
private def ivs_g7_3_34 : List AQInterval := [⟨2, 298, 3, 4443011, 5776736, 0, 0, 0⟩, ⟨2, 261, 2, 5776737, 6560000, 0, 0, 0⟩]
private def mask_g7_3_34 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431648, 66377442, 23997956, 12081839082)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_34 : checkProfileCanon true 34 7 3 ivs_g7_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_34) (mask := mask_g7_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_34_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_35_2 : statsWU 265 86 40 = (429721, 65864860, 23888035, 11945492270) := groupStats_265_86_40
private def ivs_g7_3_35 : List AQInterval := [⟨2, 301, 3, 4574082, 5798402, 0, 0, 0⟩, ⟨2, 261, 2, 5798403, 6560000, 0, 0, 0⟩]
private def mask_g7_3_35 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429721, 65864860, 23888035, 11945492270)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_35 : checkProfileCanon true 35 7 3 ivs_g7_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_35) (mask := mask_g7_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_35_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_36_2 : statsWU 264 86 40 = (427794, 65354205, 23778114, 11810168695) := groupStats_264_86_40
private def ivs_g7_3_36 : List AQInterval := [⟨2, 300, 3, 4705153, 5576717, 0, 0, 0⟩, ⟨2, 259, 2, 5576718, 6560000, 0, 0, 0⟩]
private def mask_g7_3_36 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427794, 65354205, 23778114, 11810168695)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_36 : checkProfileCanon true 36 7 3 ivs_g7_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_36) (mask := mask_g7_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_36_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_37_0 : statsWU 268 93 44 = (500625, 78299250, 30067200, 14405522250) := groupStats_268_93_44
private def ivs_g7_3_37 : List AQInterval := [⟨0, 314, 3, 4836224, 6409080, 0, 0, 0⟩, ⟨0, 320, 3, 6409081, 6560000, 0, 0, 0⟩]
private def mask_g7_3_37 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500625, 78299250, 30067200, 14405522250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_37 : checkProfileCanon true 37 7 3 ivs_g7_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_37) (mask := mask_g7_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_37_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_38_0 : statsWU 267 93 44 = (498375, 77696250, 29928255, 14243918250) := groupStats_267_93_44
private def ivs_g7_3_38 : List AQInterval := [⟨0, 317, 3, 4967295, 6386230, 0, 0, 0⟩, ⟨0, 272, 2, 6386231, 6560000, 0, 0, 0⟩]
private def mask_g7_3_38 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498375, 77696250, 29928255, 14243918250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_38 : checkProfileCanon true 38 7 3 ivs_g7_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_38) (mask := mask_g7_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_38_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_39_0 : statsWU 266 93 44 = (496125, 77095500, 29789310, 14083518000) := groupStats_266_93_44
private def ivs_g7_3_39 : List AQInterval := [⟨0, 313, 3, 5098366, 6136926, 0, 0, 0⟩, ⟨0, 269, 2, 6136927, 6560000, 0, 0, 0⟩]
private def mask_g7_3_39 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496125, 77095500, 29789310, 14083518000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_39 : checkProfileCanon true 39 7 3 ivs_g7_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_39) (mask := mask_g7_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_39_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_40_0 : statsWU 265 93 44 = (493875, 76497000, 29650365, 13924317000) := groupStats_265_93_44
private def ivs_g7_3_40 : List AQInterval := [⟨0, 312, 3, 5229437, 5702107, 0, 0, 0⟩, ⟨0, 265, 2, 5702108, 6560000, 26869031737, 26472468279, 0⟩]
private def mask_g7_3_40 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (493875, 76497000, 29650365, 13924317000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_40 : checkProfileCanon true 40 7 3 ivs_g7_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_40) (mask := mask_g7_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_40_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_41_0 : statsWU 264 93 44 = (491625, 75900750, 29511420, 13766310750) := groupStats_264_93_44
private def ivs_g7_3_41 : List AQInterval := [⟨0, 313, 3, 5360508, 5535723, 0, 0, 0⟩, ⟨0, 267, 2, 5535724, 6560000, 146596670187, 145669114361, 0⟩]
private def mask_g7_3_41 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (491625, 75900750, 29511420, 13766310750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_41 : checkProfileCanon true 41 7 3 ivs_g7_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_41) (mask := mask_g7_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_41_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_42_21 : statsWU 232 84 39 = (351440, 47862540, 19008020, 7640921540) := groupStats_232_84_39
private def ivs_g7_3_42 : List AQInterval := [⟨21, 253, 2, 5491579, 6560000, 10678311647, 10329708690, 0⟩]
private def mask_g7_3_42 (i : Nat) : Bool := (i == 21)
private def pSt_g7_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (351440, 47862540, 19008020, 7640921540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_42 : checkProfileCanon true 42 7 3 ivs_g7_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_42) (mask := mask_g7_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_21.symm)
    (by intro i hi; unfold mask_g7_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_42_21.symm)
    (by decide +kernel)

private theorem hst_g7_3_43_9 : statsWU 148 64 29 = (126360, 11273670, 5152365, 1161430650) := groupStats_148_64_29
private def ivs_g7_3_43 : List AQInterval := [⟨9, 158, 1, 5622650, 6560000, 42637985947, 42573783288, 0⟩]
private def mask_g7_3_43 (i : Nat) : Bool := (i == 9)
private def pSt_g7_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (126360, 11273670, 5152365, 1161430650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_43 : checkProfileCanon true 43 7 3 ivs_g7_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_43) (mask := mask_g7_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_9.symm)
    (by intro i hi; unfold mask_g7_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_43_9.symm)
    (by decide +kernel)

private theorem hst_g7_3_44_11 : statsWU 240 81 40 = (345261, 48175820, 18092480, 7928145400) := groupStats_240_81_40
private def ivs_g7_3_44 : List AQInterval := [⟨11, 258, 2, 5753721, 6560000, 31359044179, 30861626252, 0⟩]
private def mask_g7_3_44 (i : Nat) : Bool := (i == 11)
private def pSt_g7_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345261, 48175820, 18092480, 7928145400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_44 : checkProfileCanon true 44 7 3 ivs_g7_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_44) (mask := mask_g7_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_44_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_45_0 : statsWU 260 93 44 = (482625, 73538250, 28955640, 13146143250) := groupStats_260_93_44
private def ivs_g7_3_45 : List AQInterval := [⟨0, 270, 2, 5884792, 6560000, 119846274005, 119215441479, 0⟩]
private def mask_g7_3_45 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (482625, 73538250, 28955640, 13146143250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_45 : checkProfileCanon true 45 7 3 ivs_g7_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_45) (mask := mask_g7_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_45_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_46_2 : statsWU 254 86 40 = (408524, 60353640, 22678904, 10512363100) := groupStats_254_86_40
private def ivs_g7_3_46 : List AQInterval := [⟨2, 272, 2, 6015863, 6560000, 91597480271, 90497593014, 0⟩]
private def mask_g7_3_46 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (408524, 60353640, 22678904, 10512363100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_46 : checkProfileCanon true 46 7 3 ivs_g7_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_46) (mask := mask_g7_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_46_2.symm)
    (by decide +kernel)

theorem groupHi_7_3_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 7 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g7_3_4, hpr_g7_3_4⟩
  | 5 => exact ⟨ivs_g7_3_5, hpr_g7_3_5⟩
  | 6 => exact ⟨ivs_g7_3_6, hpr_g7_3_6⟩
  | 7 => exact ⟨ivs_g7_3_7, hpr_g7_3_7⟩
  | 8 => exact ⟨ivs_g7_3_8, hpr_g7_3_8⟩
  | 9 => exact ⟨ivs_g7_3_9, hpr_g7_3_9⟩
  | 10 => exact ⟨ivs_g7_3_10, hpr_g7_3_10⟩
  | 11 => exact ⟨ivs_g7_3_11, hpr_g7_3_11⟩
  | 12 => exact ⟨ivs_g7_3_12, hpr_g7_3_12⟩
  | 13 => exact ⟨ivs_g7_3_13, hpr_g7_3_13⟩
  | 14 => exact ⟨ivs_g7_3_14, hpr_g7_3_14⟩
  | 15 => exact ⟨ivs_g7_3_15, hpr_g7_3_15⟩
  | 16 => exact ⟨ivs_g7_3_16, hpr_g7_3_16⟩
  | 17 => exact ⟨ivs_g7_3_17, hpr_g7_3_17⟩
  | 18 => exact ⟨ivs_g7_3_18, hpr_g7_3_18⟩
  | 19 => exact ⟨ivs_g7_3_19, hpr_g7_3_19⟩
  | 20 => exact ⟨ivs_g7_3_20, hpr_g7_3_20⟩
  | 21 => exact ⟨ivs_g7_3_21, hpr_g7_3_21⟩
  | 22 => exact ⟨ivs_g7_3_22, hpr_g7_3_22⟩
  | 23 => exact ⟨ivs_g7_3_23, hpr_g7_3_23⟩
  | 24 => exact ⟨ivs_g7_3_24, hpr_g7_3_24⟩
  | 25 => exact ⟨ivs_g7_3_25, hpr_g7_3_25⟩
  | 26 => exact ⟨ivs_g7_3_26, hpr_g7_3_26⟩
  | 27 => exact ⟨ivs_g7_3_27, hpr_g7_3_27⟩
  | 28 => exact ⟨ivs_g7_3_28, hpr_g7_3_28⟩
  | 29 => exact ⟨ivs_g7_3_29, hpr_g7_3_29⟩
  | 30 => exact ⟨ivs_g7_3_30, hpr_g7_3_30⟩
  | 31 => exact ⟨ivs_g7_3_31, hpr_g7_3_31⟩
  | 32 => exact ⟨ivs_g7_3_32, hpr_g7_3_32⟩
  | 33 => exact ⟨ivs_g7_3_33, hpr_g7_3_33⟩
  | 34 => exact ⟨ivs_g7_3_34, hpr_g7_3_34⟩
  | 35 => exact ⟨ivs_g7_3_35, hpr_g7_3_35⟩
  | 36 => exact ⟨ivs_g7_3_36, hpr_g7_3_36⟩
  | 37 => exact ⟨ivs_g7_3_37, hpr_g7_3_37⟩
  | 38 => exact ⟨ivs_g7_3_38, hpr_g7_3_38⟩
  | 39 => exact ⟨ivs_g7_3_39, hpr_g7_3_39⟩
  | 40 => exact ⟨ivs_g7_3_40, hpr_g7_3_40⟩
  | 41 => exact ⟨ivs_g7_3_41, hpr_g7_3_41⟩
  | 42 => exact ⟨ivs_g7_3_42, hpr_g7_3_42⟩
  | 43 => exact ⟨ivs_g7_3_43, hpr_g7_3_43⟩
  | 44 => exact ⟨ivs_g7_3_44, hpr_g7_3_44⟩
  | 45 => exact ⟨ivs_g7_3_45, hpr_g7_3_45⟩
  | 46 => exact ⟨ivs_g7_3_46, hpr_g7_3_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
