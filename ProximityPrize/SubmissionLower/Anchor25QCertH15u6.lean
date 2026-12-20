import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup6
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

private abbrev pB_g15_6_5 := baseRank_73_37
private abbrev pT_g15_6_5 := tailRank_73_37
private theorem hpT_g15_6_5 : buildWUTables 73 37 = (pB_g15_6_5, pT_g15_6_5) := rank_eq_73_37
private abbrev pB_g15_6_13 := baseRank_65_30
private abbrev pT_g15_6_13 := tailRank_65_30
private theorem hpT_g15_6_13 : buildWUTables 65 30 = (pB_g15_6_13, pT_g15_6_13) := rank_eq_65_30
private abbrev pB_g15_6_14 := baseRank_64_30
private abbrev pT_g15_6_14 := tailRank_64_30
private theorem hpT_g15_6_14 : buildWUTables 64 30 = (pB_g15_6_14, pT_g15_6_14) := rank_eq_64_30
private abbrev pB_g15_6_36 := baseRank_85_41
private abbrev pT_g15_6_36 := tailRank_85_41
private theorem hpT_g15_6_36 : buildWUTables 85 41 = (pB_g15_6_36, pT_g15_6_36) := rank_eq_85_41
private abbrev pB_g15_6_39 := baseRank_48_22
private abbrev pT_g15_6_39 := tailRank_48_22
private theorem hpT_g15_6_39 : buildWUTables 48 22 = (pB_g15_6_39, pT_g15_6_39) := rank_eq_48_22
private abbrev pB_g15_6_40 := baseRank_59_28
private abbrev pT_g15_6_40 := tailRank_59_28
private theorem hpT_g15_6_40 : buildWUTables 59 28 = (pB_g15_6_40, pT_g15_6_40) := rank_eq_59_28
private abbrev pB_g15_6_42 := baseRank_88_41
private abbrev pT_g15_6_42 := tailRank_88_41
private theorem hpT_g15_6_42 : buildWUTables 88 41 = (pB_g15_6_42, pT_g15_6_42) := rank_eq_88_41
private abbrev pB_g15_6_44 := baseRank_97_45
private abbrev pT_g15_6_44 := tailRank_97_45
private theorem hpT_g15_6_44 : buildWUTables 97 45 = (pB_g15_6_44, pT_g15_6_44) := rank_eq_97_45
private abbrev pB_g15_6_49 := baseRank_103_48
private abbrev pT_g15_6_49 := tailRank_103_48
private theorem hpT_g15_6_49 : buildWUTables 103 48 = (pB_g15_6_49, pT_g15_6_49) := rank_eq_103_48
private abbrev pB_g15_6_51 := baseRank_78_37
private abbrev pT_g15_6_51 := tailRank_78_37
private theorem hpT_g15_6_51 : buildWUTables 78 37 = (pB_g15_6_51, pT_g15_6_51) := rank_eq_78_37
private abbrev pB_g15_6_55 := baseRank_56_25
private abbrev pT_g15_6_55 := tailRank_56_25
private theorem hpT_g15_6_55 : buildWUTables 56 25 = (pB_g15_6_55, pT_g15_6_55) := rank_eq_56_25
private abbrev pB_g15_6_61 := baseRank_107_49
private abbrev pT_g15_6_61 := tailRank_107_49
private theorem hpT_g15_6_61 : buildWUTables 107 49 = (pB_g15_6_61, pT_g15_6_61) := rank_eq_107_49
private abbrev pB_g15_6_86 := baseRank_60_28
private abbrev pT_g15_6_86 := tailRank_60_28
private theorem hpT_g15_6_86 : buildWUTables 60 28 = (pB_g15_6_86, pT_g15_6_86) := rank_eq_60_28
private def pTbl_g15_6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g15_6_5, pT_g15_6_5)
  | 13 => (pB_g15_6_13, pT_g15_6_13)
  | 14 => (pB_g15_6_14, pT_g15_6_14)
  | 36 => (pB_g15_6_36, pT_g15_6_36)
  | 39 => (pB_g15_6_39, pT_g15_6_39)
  | 40 => (pB_g15_6_40, pT_g15_6_40)
  | 42 => (pB_g15_6_42, pT_g15_6_42)
  | 44 => (pB_g15_6_44, pT_g15_6_44)
  | 49 => (pB_g15_6_49, pT_g15_6_49)
  | 51 => (pB_g15_6_51, pT_g15_6_51)
  | 55 => (pB_g15_6_55, pT_g15_6_55)
  | 61 => (pB_g15_6_61, pT_g15_6_61)
  | 86 => (pB_g15_6_86, pT_g15_6_86)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g15_6_9_14 : statsWU 265 64 30 = (253890, 37603930, 10574720, 6751104360) := groupStats_265_64_30
private def ivs_g15_6_9 : List AQInterval := [⟨14, 223, 2, 1138476, 3678198, 0, 0, 0⟩, ⟨14, 198, 1, 3678199, 6950000, 0, 0, 0⟩]
private def mask_g15_6_9 (i : Nat) : Bool := (i == 14)
private def pSt_g15_6_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (253890, 37603930, 10574720, 6751104360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_9 : checkProfileCanon true 9 15 6 ivs_g15_6_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_9) (mask := mask_g15_6_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_14.symm)
    (by intro i hi; unfold mask_g15_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_9_14.symm)
    (by decide +kernel)

private theorem hst_g15_6_10_14 : statsWU 264 64 30 = (252805, 37316405, 10528685, 6674910235) := groupStats_264_64_30
private def ivs_g15_6_10 : List AQInterval := [⟨14, 218, 2, 1269547, 3250432, 0, 0, 0⟩, ⟨14, 196, 1, 3250433, 6950000, 59527761383, 59399644913, 0⟩]
private def mask_g15_6_10 (i : Nat) : Bool := (i == 14)
private def pSt_g15_6_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (252805, 37316405, 10528685, 6674910235)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_10 : checkProfileCanon true 10 15 6 ivs_g15_6_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_10) (mask := mask_g15_6_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_14.symm)
    (by intro i hi; unfold mask_g15_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_10_14.symm)
    (by decide +kernel)

private theorem hst_g15_6_11_5 : statsWU 273 73 37 = (333925, 51510216, 15866007, 9554426602) := groupStats_273_73_37
private def ivs_g15_6_11 : List AQInterval := [⟨5, 235, 2, 1400618, 4091246, 27010272363, 26452117463, 0⟩, ⟨5, 208, 1, 4091247, 6950000, 16564563799, 16473945741, 0⟩]
private def mask_g15_6_11 (i : Nat) : Bool := (i == 5)
private def pSt_g15_6_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333925, 51510216, 15866007, 9554426602)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_11 : checkProfileCanon true 11 15 6 ivs_g15_6_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_11) (mask := mask_g15_6_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_5.symm)
    (by intro i hi; unfold mask_g15_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_11_5.symm)
    (by decide +kernel)

private theorem hst_g15_6_12_51 : statsWU 288 78 37 = (399000, 65023301, 20231352, 12727843177) := groupStats_288_78_37
private def ivs_g15_6_12 : List AQInterval := [⟨51, 243, 2, 1531689, 3617172, 99565392439, 98018586578, 0⟩, ⟨51, 224, 1, 3617173, 6950000, 225191592987, 224845909580, 0⟩]
private def mask_g15_6_12 (i : Nat) : Bool := (i == 51)
private def pSt_g15_6_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (399000, 65023301, 20231352, 12727843177)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_12 : checkProfileCanon true 12 15 6 ivs_g15_6_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_12) (mask := mask_g15_6_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_51.symm)
    (by intro i hi; unfold mask_g15_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_12_51.symm)
    (by decide +kernel)

private theorem hst_g15_6_13_51 : statsWU 287 78 37 = (397404, 64563653, 20148721, 12595464553) := groupStats_287_78_37
private def ivs_g15_6_13 : List AQInterval := [⟨51, 246, 2, 1662760, 3920426, 83917930710, 82621485337, 0⟩, ⟨51, 222, 1, 3920427, 6950000, 196142794019, 195890146749, 0⟩]
private def mask_g15_6_13 (i : Nat) : Bool := (i == 51)
private def pSt_g15_6_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (397404, 64563653, 20148721, 12595464553)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_13 : checkProfileCanon true 13 15 6 ivs_g15_6_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_13) (mask := mask_g15_6_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_51.symm)
    (by intro i hi; unfold mask_g15_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_13_51.symm)
    (by decide +kernel)

private theorem hst_g15_6_14_51 : statsWU 286 78 37 = (395808, 64105601, 20066090, 12464003629) := groupStats_286_78_37
private def ivs_g15_6_14 : List AQInterval := [⟨51, 248, 2, 1793831, 4146670, 68535759898, 67662736749, 0⟩, ⟨51, 222, 1, 4146671, 6950000, 178597227468, 178370302970, 0⟩]
private def mask_g15_6_14 (i : Nat) : Bool := (i == 51)
private def pSt_g15_6_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (395808, 64105601, 20066090, 12464003629)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_14 : checkProfileCanon true 14 15 6 ivs_g15_6_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_14) (mask := mask_g15_6_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_51.symm)
    (by intro i hi; unfold mask_g15_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_14_51.symm)
    (by decide +kernel)

private theorem hst_g15_6_15_51 : statsWU 285 78 37 = (394212, 63649145, 19983459, 12333457213) := groupStats_285_78_37
private def ivs_g15_6_15 : List AQInterval := [⟨51, 251, 2, 1924902, 4343433, 60548543141, 59580288297, 0⟩, ⟨51, 222, 1, 4343434, 6950000, 169823317463, 169609120798, 0⟩]
private def mask_g15_6_15 (i : Nat) : Bool := (i == 51)
private def pSt_g15_6_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (394212, 63649145, 19983459, 12333457213)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_15 : checkProfileCanon true 15 15 6 ivs_g15_6_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_15) (mask := mask_g15_6_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_51.symm)
    (by intro i hi; unfold mask_g15_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_15_51.symm)
    (by decide +kernel)

private theorem hst_g15_6_16_51 : statsWU 284 78 37 = (392616, 63194285, 19900828, 12203822113) := groupStats_284_78_37
private def ivs_g15_6_16 : List AQInterval := [⟨51, 253, 2, 2055973, 4514979, 49163058293, 48308349227, 0⟩, ⟨51, 222, 1, 4514980, 6950000, 168683758941, 168475643302, 0⟩]
private def mask_g15_6_16 (i : Nat) : Bool := (i == 51)
private def pSt_g15_6_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (392616, 63194285, 19900828, 12203822113)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_16 : checkProfileCanon true 16 15 6 ivs_g15_6_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_16) (mask := mask_g15_6_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_51.symm)
    (by intro i hi; unfold mask_g15_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_16_51.symm)
    (by decide +kernel)

private theorem hst_g15_6_17_51 : statsWU 283 78 37 = (391020, 62741021, 19818197, 12075095137) := groupStats_283_78_37
private def ivs_g15_6_17 : List AQInterval := [⟨51, 255, 2, 2187044, 4666363, 39146302770, 38384180368, 0⟩, ⟨51, 223, 1, 4666364, 6950000, 154303549607, 154094257614, 0⟩]
private def mask_g15_6_17 (i : Nat) : Bool := (i == 51)
private def pSt_g15_6_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391020, 62741021, 19818197, 12075095137)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_17 : checkProfileCanon true 17 15 6 ivs_g15_6_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_17) (mask := mask_g15_6_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_51.symm)
    (by intro i hi; unfold mask_g15_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_17_51.symm)
    (by decide +kernel)

private theorem hst_g15_6_18_51 : statsWU 282 78 37 = (389424, 62289353, 19735566, 11947273093) := groupStats_282_78_37
private def ivs_g15_6_18 : List AQInterval := [⟨51, 256, 2, 2318115, 4811922, 24536990403, 23923601632, 0⟩, ⟨51, 223, 1, 4811923, 6950000, 159589226161, 159381839661, 0⟩]
private def mask_g15_6_18 (i : Nat) : Bool := (i == 51)
private def pSt_g15_6_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389424, 62289353, 19735566, 11947273093)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_18 : checkProfileCanon true 18 15 6 ivs_g15_6_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_18) (mask := mask_g15_6_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_51.symm)
    (by intro i hi; unfold mask_g15_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_18_51.symm)
    (by decide +kernel)

private theorem hst_g15_6_19_51 : statsWU 281 78 37 = (387828, 61839281, 19652935, 11820352789) := groupStats_281_78_37
private def ivs_g15_6_19 : List AQInterval := [⟨51, 258, 2, 2449186, 4938831, 16286893565, 15612900966, 0⟩, ⟨51, 224, 1, 4938832, 6950000, 147955409286, 147741476484, 0⟩]
private def mask_g15_6_19 (i : Nat) : Bool := (i == 51)
private def pSt_g15_6_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387828, 61839281, 19652935, 11820352789)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_19 : checkProfileCanon true 19 15 6 ivs_g15_6_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_19) (mask := mask_g15_6_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_51.symm)
    (by intro i hi; unfold mask_g15_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_19_51.symm)
    (by decide +kernel)

private theorem hst_g15_6_20_51 : statsWU 280 78 37 = (386232, 61390805, 19570304, 11694331033) := groupStats_280_78_37
private def ivs_g15_6_20 : List AQInterval := [⟨51, 259, 2, 2580257, 5055448, 3732014441, 3117396079, 0⟩, ⟨51, 225, 1, 5055449, 6950000, 138956076838, 138735105138, 0⟩]
private def mask_g15_6_20 (i : Nat) : Bool := (i == 51)
private def pSt_g15_6_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386232, 61390805, 19570304, 11694331033)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_20 : checkProfileCanon true 20 15 6 ivs_g15_6_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_20) (mask := mask_g15_6_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_51.symm)
    (by intro i hi; unfold mask_g15_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_20_51.symm)
    (by decide +kernel)

private theorem hst_g15_6_21_51 : statsWU 279 78 37 = (384636, 60943925, 19487673, 11569204633) := groupStats_279_78_37
private def ivs_g15_6_21 : List AQInterval := [⟨51, 262, 2, 2711328, 5153858, 1853287507, 1290907341, 0⟩, ⟨51, 225, 1, 5153859, 6950000, 154822271239, 154572929832, 0⟩]
private def mask_g15_6_21 (i : Nat) : Bool := (i == 51)
private def pSt_g15_6_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384636, 60943925, 19487673, 11569204633)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_21 : checkProfileCanon true 21 15 6 ivs_g15_6_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_21) (mask := mask_g15_6_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_51.symm)
    (by intro i hi; unfold mask_g15_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_21_51.symm)
    (by decide +kernel)

private theorem hst_g15_6_22_51 : statsWU 278 78 37 = (383040, 60498641, 19405042, 11444970397) := groupStats_278_78_37
private def ivs_g15_6_22 : List AQInterval := [⟨51, 264, 2, 2842399, 5169632, 0, 0, 0⟩, ⟨51, 227, 1, 5169633, 6950000, 144058856715, 143779763495, 0⟩]
private def mask_g15_6_22 (i : Nat) : Bool := (i == 51)
private def pSt_g15_6_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (383040, 60498641, 19405042, 11444970397)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_22 : checkProfileCanon true 22 15 6 ivs_g15_6_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_22) (mask := mask_g15_6_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_51.symm)
    (by intro i hi; unfold mask_g15_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_22_51.symm)
    (by decide +kernel)

private theorem hst_g15_6_23_51 : statsWU 277 78 37 = (381444, 60054953, 19322411, 11321625133) := groupStats_277_78_37
private def ivs_g15_6_23 : List AQInterval := [⟨51, 267, 2, 2973470, 5122812, 0, 0, 0⟩, ⟨51, 229, 1, 5122813, 6950000, 160706883213, 160320889353, 0⟩]
private def mask_g15_6_23 (i : Nat) : Bool := (i == 51)
private def pSt_g15_6_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381444, 60054953, 19322411, 11321625133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_23 : checkProfileCanon true 23 15 6 ivs_g15_6_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_23) (mask := mask_g15_6_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_51.symm)
    (by intro i hi; unfold mask_g15_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_23_51.symm)
    (by decide +kernel)

private theorem hst_g15_6_24_36 : statsWU 281 85 41 = (452655, 72918720, 24965143, 13981452660) := groupStats_281_85_41
private def ivs_g15_6_24 : List AQInterval := [⟨36, 266, 2, 3104541, 5198482, 46644472218, 45592973933, 0⟩, ⟨36, 237, 1, 5198483, 6950000, 234109082924, 233454587764, 0⟩]
private def mask_g15_6_24 (i : Nat) : Bool := (i == 36)
private def pSt_g15_6_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (452655, 72918720, 24965143, 13981452660)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_24 : checkProfileCanon true 24 15 6 ivs_g15_6_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_24) (mask := mask_g15_6_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_36.symm)
    (by intro i hi; unfold mask_g15_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_24_36.symm)
    (by decide +kernel)

private theorem hst_g15_6_25_36 : statsWU 280 85 41 = (450765, 72387630, 24858414, 13832216370) := groupStats_280_85_41
private def ivs_g15_6_25 : List AQInterval := [⟨36, 268, 2, 3235612, 5384813, 31962961726, 31210283051, 0⟩, ⟨36, 235, 1, 5384814, 6950000, 227642845186, 226778507496, 0⟩]
private def mask_g15_6_25 (i : Nat) : Bool := (i == 36)
private def pSt_g15_6_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (450765, 72387630, 24858414, 13832216370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_25 : checkProfileCanon true 25 15 6 ivs_g15_6_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_25) (mask := mask_g15_6_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_36.symm)
    (by intro i hi; unfold mask_g15_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_25_36.symm)
    (by decide +kernel)

private theorem hst_g15_6_26_36 : statsWU 279 85 41 = (448875, 71858430, 24751685, 13684040370) := groupStats_279_85_41
private def ivs_g15_6_26 : List AQInterval := [⟨36, 270, 2, 3366683, 5535245, 19965431509, 19108499496, 0⟩, ⟨36, 235, 1, 5535246, 6950000, 210756233868, 210009028595, 0⟩]
private def mask_g15_6_26 (i : Nat) : Bool := (i == 36)
private def pSt_g15_6_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (448875, 71858430, 24751685, 13684040370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_26 : checkProfileCanon true 26 15 6 ivs_g15_6_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_26) (mask := mask_g15_6_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_36.symm)
    (by intro i hi; unfold mask_g15_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_26_36.symm)
    (by decide +kernel)

private theorem hst_g15_6_27_36 : statsWU 278 85 41 = (446985, 71331120, 24644956, 13536920880) := groupStats_278_85_41
private def ivs_g15_6_27 : List AQInterval := [⟨36, 271, 2, 3497754, 5672690, 3786862799, 3124789153, 0⟩, ⟨36, 235, 1, 5672691, 6950000, 213845407811, 211889414946, 0⟩]
private def mask_g15_6_27 (i : Nat) : Bool := (i == 36)
private def pSt_g15_6_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (446985, 71331120, 24644956, 13536920880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_27 : checkProfileCanon true 27 15 6 ivs_g15_6_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_27) (mask := mask_g15_6_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_36.symm)
    (by intro i hi; unfold mask_g15_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_27_36.symm)
    (by decide +kernel)

private theorem hst_g15_6_28_36 : statsWU 277 85 41 = (445095, 70805700, 24538227, 13390854120) := groupStats_277_85_41
private def ivs_g15_6_28 : List AQInterval := [⟨36, 274, 2, 3628825, 5766827, 0, 0, 0⟩, ⟨36, 236, 1, 5766828, 6950000, 193419853628, 192851828056, 0⟩]
private def mask_g15_6_28 (i : Nat) : Bool := (i == 36)
private def pSt_g15_6_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445095, 70805700, 24538227, 13390854120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_28 : checkProfileCanon true 28 15 6 ivs_g15_6_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_28) (mask := mask_g15_6_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_36.symm)
    (by intro i hi; unfold mask_g15_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_28_36.symm)
    (by decide +kernel)

private theorem hst_g15_6_29_36 : statsWU 276 85 41 = (443205, 70282170, 24431498, 13245836310) := groupStats_276_85_41
private def ivs_g15_6_29 : List AQInterval := [⟨36, 277, 2, 3759896, 5748046, 0, 0, 0⟩, ⟨36, 240, 1, 5748047, 6950000, 204205615853, 203509834249, 0⟩]
private def mask_g15_6_29 (i : Nat) : Bool := (i == 36)
private def pSt_g15_6_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443205, 70282170, 24431498, 13245836310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_29 : checkProfileCanon true 29 15 6 ivs_g15_6_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_29) (mask := mask_g15_6_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_36.symm)
    (by intro i hi; unfold mask_g15_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_29_36.symm)
    (by decide +kernel)

private theorem hst_g15_6_30_5 : statsWU 254 73 37 = (307211, 44457720, 14570378, 7691766238) := groupStats_254_73_37
private theorem hst_g15_6_30_36 : statsWU 275 85 41 = (441315, 69760530, 24324769, 13101863670) := groupStats_275_85_41
private def ivs_g15_6_30 : List AQInterval := [⟨36, 275, 2, 3890967, 5472494, 0, 0, 0⟩, ⟨5, 221, 1, 5472495, 6950000, 101227775249, 100767126831, 0⟩]
private def mask_g15_6_30 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g15_6_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (307211, 44457720, 14570378, 7691766238)
  | 36 => (441315, 69760530, 24324769, 13101863670)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_30 : checkProfileCanon true 30 15 6 ivs_g15_6_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_30) (mask := mask_g15_6_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_6_5.symm | inr hi => subst hi; exact hpT_g15_6_36.symm)
    (by intro i hi; unfold mask_g15_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_6_30_5.symm | inr hi => subst hi; exact hst_g15_6_30_36.symm)
    (by decide +kernel)

private theorem hst_g15_6_31_5 : statsWU 253 73 37 = (305805, 44100596, 14502187, 7601056742) := groupStats_253_73_37
private theorem hst_g15_6_31_36 : statsWU 274 85 41 = (439425, 69240780, 24218040, 12958932420) := groupStats_274_85_41
private theorem hst_g15_6_31_55 : statsWU 179 56 25 = (126464, 13030160, 4559464, 1594951280) := groupStats_179_56_25
private def ivs_g15_6_31 : List AQInterval := [⟨36, 272, 2, 4022038, 4895731, 0, 0, 0⟩, ⟨55, 180, 1, 4895732, 6867805, 12009638620, 11840072091, 0⟩, ⟨5, 224, 1, 6867806, 6950000, 0, 0, 0⟩]
private def mask_g15_6_31 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g15_6_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (305805, 44100596, 14502187, 7601056742)
  | 36 => (439425, 69240780, 24218040, 12958932420)
  | 55 => (126464, 13030160, 4559464, 1594951280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_31 : checkProfileCanon true 31 15 6 ivs_g15_6_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_31) (mask := mask_g15_6_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g15_6_36.symm | inr hi => subst hi; exact hpT_g15_6_55.symm)
    (by intro i hi; unfold mask_g15_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_6_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g15_6_31_36.symm | inr hi => subst hi; exact hst_g15_6_31_55.symm)
    (by decide +kernel)

private theorem hst_g15_6_32_36 : statsWU 273 85 41 = (437535, 68722920, 24111311, 12817038780) := groupStats_273_85_41
private theorem hst_g15_6_32_39 : statsWU 185 48 22 = (100602, 10480410, 3128184, 1317079728) := groupStats_185_48_22
private def ivs_g15_6_32 : List AQInterval := [⟨36, 274, 2, 4153109, 4679254, 0, 0, 0⟩, ⟨39, 177, 1, 4679255, 6950000, 0, 0, 0⟩]
private def mask_g15_6_32 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g15_6_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (437535, 68722920, 24111311, 12817038780)
  | 39 => (100602, 10480410, 3128184, 1317079728)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_32 : checkProfileCanon true 32 15 6 ivs_g15_6_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_32) (mask := mask_g15_6_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_6_36.symm | inr hi => subst hi; exact hpT_g15_6_39.symm)
    (by intro i hi; unfold mask_g15_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_6_32_36.symm | inr hi => subst hi; exact hst_g15_6_32_39.symm)
    (by decide +kernel)

private theorem hst_g15_6_33_36 : statsWU 272 85 41 = (435645, 68206950, 24004582, 12676178970) := groupStats_272_85_41
private theorem hst_g15_6_33_39 : statsWU 184 48 22 = (99981, 10365525, 3108473, 1295826003) := groupStats_184_48_22
private def ivs_g15_6_33 : List AQInterval := [⟨36, 276, 2, 4284180, 4623660, 0, 0, 0⟩, ⟨39, 180, 1, 4623661, 6950000, 48424620, 0, 0⟩]
private def mask_g15_6_33 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g15_6_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (435645, 68206950, 24004582, 12676178970)
  | 39 => (99981, 10365525, 3108473, 1295826003)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_33 : checkProfileCanon true 33 15 6 ivs_g15_6_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_33) (mask := mask_g15_6_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_6_36.symm | inr hi => subst hi; exact hpT_g15_6_39.symm)
    (by intro i hi; unfold mask_g15_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_6_33_36.symm | inr hi => subst hi; exact hst_g15_6_33_39.symm)
    (by decide +kernel)

private theorem hst_g15_6_34_39 : statsWU 183 48 22 = (99360, 10251261, 3088762, 1274801427) := groupStats_183_48_22
private def ivs_g15_6_34 : List AQInterval := [⟨39, 183, 1, 4415251, 6950000, 9396161889, 9148807477, 0⟩]
private def mask_g15_6_34 (i : Nat) : Bool := (i == 39)
private def pSt_g15_6_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (99360, 10251261, 3088762, 1274801427)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_34 : checkProfileCanon true 34 15 6 ivs_g15_6_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_34) (mask := mask_g15_6_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_39.symm)
    (by intro i hi; unfold mask_g15_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_34_39.symm)
    (by decide +kernel)

private theorem hst_g15_6_35_39 : statsWU 182 48 22 = (98739, 10137618, 3069051, 1254004758) := groupStats_182_48_22
private def ivs_g15_6_35 : List AQInterval := [⟨39, 184, 1, 4546322, 6950000, 5773355546, 5621171245, 0⟩]
private def mask_g15_6_35 (i : Nat) : Bool := (i == 39)
private def pSt_g15_6_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (98739, 10137618, 3069051, 1254004758)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_35 : checkProfileCanon true 35 15 6 ivs_g15_6_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_35) (mask := mask_g15_6_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_39.symm)
    (by intro i hi; unfold mask_g15_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_35_39.symm)
    (by decide +kernel)

private theorem hst_g15_6_36_42 : statsWU 319 88 41 = (556416, 100647960, 31799628, 21831963048) := groupStats_319_88_41
private def ivs_g15_6_36 : List AQInterval := [⟨42, 312, 2, 4677393, 6950000, 0, 0, 0⟩]
private def mask_g15_6_36 (i : Nat) : Bool := (i == 42)
private def pSt_g15_6_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (556416, 100647960, 31799628, 21831963048)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_36 : checkProfileCanon true 36 15 6 ivs_g15_6_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_36) (mask := mask_g15_6_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_42.symm)
    (by intro i hi; unfold mask_g15_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_36_42.symm)
    (by decide +kernel)

private theorem hst_g15_6_37_42 : statsWU 318 88 41 = (554400, 100004856, 31681937, 21626812872) := groupStats_318_88_41
private def ivs_g15_6_37 : List AQInterval := [⟨42, 315, 2, 4808464, 6950000, 0, 0, 0⟩]
private def mask_g15_6_37 (i : Nat) : Bool := (i == 42)
private def pSt_g15_6_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (554400, 100004856, 31681937, 21626812872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_37 : checkProfileCanon true 37 15 6 ivs_g15_6_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_37) (mask := mask_g15_6_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_42.symm)
    (by intro i hi; unfold mask_g15_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_37_42.symm)
    (by decide +kernel)

private theorem hst_g15_6_38_5 : statsWU 246 73 37 = (295963, 41640096, 14024850, 6985892374) := groupStats_246_73_37
private theorem hst_g15_6_38_42 : statsWU 317 88 41 = (552384, 99363768, 31564246, 21422946888) := groupStats_317_88_41
private def ivs_g15_6_38 : List AQInterval := [⟨42, 316, 2, 4939535, 6249371, 0, 0, 0⟩, ⟨5, 224, 1, 6249372, 6950000, 63567210613, 63279649648, 0⟩]
private def mask_g15_6_38 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g15_6_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (295963, 41640096, 14024850, 6985892374)
  | 42 => (552384, 99363768, 31564246, 21422946888)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_38 : checkProfileCanon true 38 15 6 ivs_g15_6_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_38) (mask := mask_g15_6_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_6_5.symm | inr hi => subst hi; exact hpT_g15_6_42.symm)
    (by intro i hi; unfold mask_g15_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_6_38_5.symm | inr hi => subst hi; exact hst_g15_6_38_42.symm)
    (by decide +kernel)

private theorem hst_g15_6_39_44 : statsWU 316 97 45 = (654603, 118801302, 41122896, 25627266172) := groupStats_316_97_45
private def ivs_g15_6_39 : List AQInterval := [⟨44, 308, 2, 5070606, 6950000, 24316239336, 22992012879, 0⟩]
private def mask_g15_6_39 (i : Nat) : Bool := (i == 44)
private def pSt_g15_6_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 44 => (654603, 118801302, 41122896, 25627266172)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_39 : checkProfileCanon true 39 15 6 ivs_g15_6_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_39) (mask := mask_g15_6_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_44.symm)
    (by intro i hi; unfold mask_g15_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_39_44.symm)
    (by decide +kernel)

private theorem hst_g15_6_40_44 : statsWU 315 97 45 = (652165, 118030894, 40966013, 25383817244) := groupStats_315_97_45
private def ivs_g15_6_40 : List AQInterval := [⟨44, 309, 2, 5201677, 6950000, 12887329949, 11998959708, 0⟩]
private def mask_g15_6_40 (i : Nat) : Bool := (i == 44)
private def pSt_g15_6_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 44 => (652165, 118030894, 40966013, 25383817244)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_40 : checkProfileCanon true 40 15 6 ivs_g15_6_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_40) (mask := mask_g15_6_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_44.symm)
    (by intro i hi; unfold mask_g15_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_40_44.symm)
    (by decide +kernel)

private theorem hst_g15_6_41_49 : statsWU 279 103 48 = (627004, 102979576, 41594532, 19785456964) := groupStats_279_103_48
private def ivs_g15_6_41 : List AQInterval := [⟨49, 297, 2, 5332748, 6950000, 2947875665, 2032277042, 0⟩]
private def mask_g15_6_41 (i : Nat) : Bool := (i == 49)
private def pSt_g15_6_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (627004, 102979576, 41594532, 19785456964)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_41 : checkProfileCanon true 41 15 6 ivs_g15_6_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_41) (mask := mask_g15_6_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_49.symm)
    (by intro i hi; unfold mask_g15_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_41_49.symm)
    (by decide +kernel)

private theorem hst_g15_6_42_61 : statsWU 294 107 49 = (712425, 123048925, 49070075, 24892001175) := groupStats_294_107_49
private def ivs_g15_6_42 : List AQInterval := [⟨61, 307, 2, 5463819, 6950000, 47541221197, 45158081295, 0⟩]
private def mask_g15_6_42 (i : Nat) : Bool := (i == 61)
private def pSt_g15_6_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (712425, 123048925, 49070075, 24892001175)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_42 : checkProfileCanon true 42 15 6 ivs_g15_6_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_42) (mask := mask_g15_6_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_61.symm)
    (by intro i hi; unfold mask_g15_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_42_61.symm)
    (by decide +kernel)

private theorem hst_g15_6_43_61 : statsWU 293 107 49 = (709475, 122181625, 48860800, 24637014975) := groupStats_293_107_49
private def ivs_g15_6_43 : List AQInterval := [⟨61, 307, 2, 5594890, 6950000, 16403820225, 14974771278, 0⟩]
private def mask_g15_6_43 (i : Nat) : Bool := (i == 61)
private def pSt_g15_6_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (709475, 122181625, 48860800, 24637014975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_43 : checkProfileCanon true 43 15 6 ivs_g15_6_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_43) (mask := mask_g15_6_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_61.symm)
    (by intro i hi; unfold mask_g15_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_43_61.symm)
    (by decide +kernel)

private theorem hst_g15_6_44_61 : statsWU 292 107 49 = (706525, 121317275, 48651525, 24383760425) := groupStats_292_107_49
private def ivs_g15_6_44 : List AQInterval := [⟨61, 307, 2, 5725961, 6950000, 268878252, 0, 0⟩]
private def mask_g15_6_44 (i : Nat) : Bool := (i == 61)
private def pSt_g15_6_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (706525, 121317275, 48651525, 24383760425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_44 : checkProfileCanon true 44 15 6 ivs_g15_6_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_44) (mask := mask_g15_6_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_61.symm)
    (by intro i hi; unfold mask_g15_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_44_61.symm)
    (by decide +kernel)

private theorem hst_g15_6_45_61 : statsWU 291 107 49 = (703575, 120455875, 48442250, 24132231625) := groupStats_291_107_49
private def ivs_g15_6_45 : List AQInterval := [⟨61, 308, 2, 5857032, 6950000, 0, 0, 0⟩]
private def mask_g15_6_45 (i : Nat) : Bool := (i == 61)
private def pSt_g15_6_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (703575, 120455875, 48442250, 24132231625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_45 : checkProfileCanon true 45 15 6 ivs_g15_6_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_45) (mask := mask_g15_6_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_61.symm)
    (by intro i hi; unfold mask_g15_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_45_61.symm)
    (by decide +kernel)

private theorem hst_g15_6_46_61 : statsWU 290 107 49 = (700625, 119597425, 48232975, 23882422675) := groupStats_290_107_49
private def ivs_g15_6_46 : List AQInterval := [⟨61, 309, 2, 5988103, 6950000, 0, 0, 0⟩]
private def mask_g15_6_46 (i : Nat) : Bool := (i == 61)
private def pSt_g15_6_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (700625, 119597425, 48232975, 23882422675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_46 : checkProfileCanon true 46 15 6 ivs_g15_6_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_46) (mask := mask_g15_6_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_61.symm)
    (by intro i hi; unfold mask_g15_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_46_61.symm)
    (by decide +kernel)

private theorem hst_g15_6_47_61 : statsWU 289 107 49 = (697675, 118741925, 48023700, 23634327675) := groupStats_289_107_49
private def ivs_g15_6_47 : List AQInterval := [⟨61, 315, 2, 6119174, 6950000, 0, 0, 0⟩]
private def mask_g15_6_47 (i : Nat) : Bool := (i == 61)
private def pSt_g15_6_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (697675, 118741925, 48023700, 23634327675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_47 : checkProfileCanon true 47 15 6 ivs_g15_6_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_47) (mask := mask_g15_6_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_61.symm)
    (by intro i hi; unfold mask_g15_6_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_47_61.symm)
    (by decide +kernel)

private theorem hst_g15_6_48_40 : statsWU 207 59 28 = (165648, 19515840, 6336906, 2751900944) := groupStats_207_59_28
private theorem hst_g15_6_48_61 : statsWU 288 107 49 = (694725, 117889375, 47814425, 23387940725) := groupStats_288_107_49
private def ivs_g15_6_48 : List AQInterval := [⟨61, 321, 2, 6250245, 6858810, 0, 0, 0⟩, ⟨40, 213, 1, 6858811, 6950000, 0, 0, 0⟩]
private def mask_g15_6_48 (i : Nat) : Bool := (i == 40) || ((i == 61))
private def pSt_g15_6_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 40 => (165648, 19515840, 6336906, 2751900944)
  | 61 => (694725, 117889375, 47814425, 23387940725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_48 : checkProfileCanon true 48 15 6 ivs_g15_6_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_48) (mask := mask_g15_6_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_6_40.symm | inr hi => subst hi; exact hpT_g15_6_61.symm)
    (by intro i hi; unfold mask_g15_6_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_6_48_40.symm | inr hi => subst hi; exact hst_g15_6_48_61.symm)
    (by decide +kernel)

private theorem hst_g15_6_49_86 : statsWU 168 60 28 = (133023, 13092398, 5134914, 1513389592) := groupStats_168_60_28
private def ivs_g15_6_49 : List AQInterval := [⟨86, 195, 1, 6381316, 6950000, 0, 0, 0⟩]
private def mask_g15_6_49 (i : Nat) : Bool := (i == 86)
private def pSt_g15_6_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 86 => (133023, 13092398, 5134914, 1513389592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_49 : checkProfileCanon true 49 15 6 ivs_g15_6_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_49) (mask := mask_g15_6_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_6_86.symm)
    (by intro i hi; unfold mask_g15_6_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_6_49_86.symm)
    (by decide +kernel)

private theorem hst_g15_6_50_13 : statsWU 167 65 30 = (151218, 14979138, 6301060, 1729271760) := groupStats_167_65_30
private theorem hst_g15_6_50_86 : statsWU 167 60 28 = (132066, 12931622, 5096866, 1486379224) := groupStats_167_60_28
private def ivs_g15_6_50 : List AQInterval := [⟨86, 197, 1, 6512387, 6734821, 0, 0, 0⟩, ⟨13, 195, 1, 6734822, 6950000, 0, 0, 0⟩]
private def mask_g15_6_50 (i : Nat) : Bool := (i == 13) || ((i == 86))
private def pSt_g15_6_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (151218, 14979138, 6301060, 1729271760)
  | 86 => (132066, 12931622, 5096866, 1486379224)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_6_50 : checkProfileCanon true 50 15 6 ivs_g15_6_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_6) (ySt := yStLit) (pSt := pSt_g15_6_50) (mask := mask_g15_6_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_6_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_6_13.symm | inr hi => subst hi; exact hpT_g15_6_86.symm)
    (by intro i hi; unfold mask_g15_6_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_6_50_13.symm | inr hi => subst hi; exact hst_g15_6_50_86.symm)
    (by decide +kernel)

theorem groupHi_15_6_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 15 6 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => exact ⟨ivs_g15_6_9, hpr_g15_6_9⟩
  | 10 => exact ⟨ivs_g15_6_10, hpr_g15_6_10⟩
  | 11 => exact ⟨ivs_g15_6_11, hpr_g15_6_11⟩
  | 12 => exact ⟨ivs_g15_6_12, hpr_g15_6_12⟩
  | 13 => exact ⟨ivs_g15_6_13, hpr_g15_6_13⟩
  | 14 => exact ⟨ivs_g15_6_14, hpr_g15_6_14⟩
  | 15 => exact ⟨ivs_g15_6_15, hpr_g15_6_15⟩
  | 16 => exact ⟨ivs_g15_6_16, hpr_g15_6_16⟩
  | 17 => exact ⟨ivs_g15_6_17, hpr_g15_6_17⟩
  | 18 => exact ⟨ivs_g15_6_18, hpr_g15_6_18⟩
  | 19 => exact ⟨ivs_g15_6_19, hpr_g15_6_19⟩
  | 20 => exact ⟨ivs_g15_6_20, hpr_g15_6_20⟩
  | 21 => exact ⟨ivs_g15_6_21, hpr_g15_6_21⟩
  | 22 => exact ⟨ivs_g15_6_22, hpr_g15_6_22⟩
  | 23 => exact ⟨ivs_g15_6_23, hpr_g15_6_23⟩
  | 24 => exact ⟨ivs_g15_6_24, hpr_g15_6_24⟩
  | 25 => exact ⟨ivs_g15_6_25, hpr_g15_6_25⟩
  | 26 => exact ⟨ivs_g15_6_26, hpr_g15_6_26⟩
  | 27 => exact ⟨ivs_g15_6_27, hpr_g15_6_27⟩
  | 28 => exact ⟨ivs_g15_6_28, hpr_g15_6_28⟩
  | 29 => exact ⟨ivs_g15_6_29, hpr_g15_6_29⟩
  | 30 => exact ⟨ivs_g15_6_30, hpr_g15_6_30⟩
  | 31 => exact ⟨ivs_g15_6_31, hpr_g15_6_31⟩
  | 32 => exact ⟨ivs_g15_6_32, hpr_g15_6_32⟩
  | 33 => exact ⟨ivs_g15_6_33, hpr_g15_6_33⟩
  | 34 => exact ⟨ivs_g15_6_34, hpr_g15_6_34⟩
  | 35 => exact ⟨ivs_g15_6_35, hpr_g15_6_35⟩
  | 36 => exact ⟨ivs_g15_6_36, hpr_g15_6_36⟩
  | 37 => exact ⟨ivs_g15_6_37, hpr_g15_6_37⟩
  | 38 => exact ⟨ivs_g15_6_38, hpr_g15_6_38⟩
  | 39 => exact ⟨ivs_g15_6_39, hpr_g15_6_39⟩
  | 40 => exact ⟨ivs_g15_6_40, hpr_g15_6_40⟩
  | 41 => exact ⟨ivs_g15_6_41, hpr_g15_6_41⟩
  | 42 => exact ⟨ivs_g15_6_42, hpr_g15_6_42⟩
  | 43 => exact ⟨ivs_g15_6_43, hpr_g15_6_43⟩
  | 44 => exact ⟨ivs_g15_6_44, hpr_g15_6_44⟩
  | 45 => exact ⟨ivs_g15_6_45, hpr_g15_6_45⟩
  | 46 => exact ⟨ivs_g15_6_46, hpr_g15_6_46⟩
  | 47 => exact ⟨ivs_g15_6_47, hpr_g15_6_47⟩
  | 48 => exact ⟨ivs_g15_6_48, hpr_g15_6_48⟩
  | 49 => exact ⟨ivs_g15_6_49, hpr_g15_6_49⟩
  | 50 => exact ⟨ivs_g15_6_50, hpr_g15_6_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
